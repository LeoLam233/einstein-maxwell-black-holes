#!/usr/bin/env bash
# Fresh checkout with inputs.sh already run. Use checkpoints of this run only.
set -euo pipefail
stage=$1
scripts="$PWD/.github/scripts"
root="$PWD"
base="$root/_ci"
work="$base/run"
rec="$work/records"
tables="$work/tables"
project_dir=02-exterior-classification/lean
project="$root/$project_dir"
target=C30RPublishedAndActualSectionEndAcceptance
export PATH="$base/lean-4.34.1-linux/bin:$PATH"
export LEAN_PATH='' LEAN_SRC_PATH='' LAKE_ARTIFACT_CACHE='' LEAN_NUM_THREADS=4
export LAKE_CACHE_DIR="$project/.lake/c30r-verification-cache"
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
unset LEAN_SYSROOT LEAN_INSTALL_DIR LEAN_OVERRIDE_LEAN_GITHASH
mkdir -p "$base/out" "$rec/controls" "$rec/independent" "$tables"
cd "$project"

# Only the dependency and build checkpoints span both the checkout and _ci/.
# Verification evidence keeps its original run/records layout.
checkpoint_root() {
    case "$1" in
        deps|build-[1-4]) printf '%s\n' "$root" ;;
        *) printf '%s\n' "$base" ;;
    esac
}

pack() {
    local label=$1
    shift
    tar -I 'zstd -3 -T2' -cf "$base/out/$label.tar.zst" -C "$(checkpoint_root "$label")" "$@"
    (cd "$base/out" && sha256sum "$label.tar.zst" | tee "$label.sha256")
}

restore() {
    local label=$1
    (
        cd "$base/in"
        sha256sum --strict -c "$label.sha256"
        tar --zstd -xf "$label.tar.zst" -C "$(checkpoint_root "$label")"
        unlink "$label.tar.zst"
    )
}

check_control_imports() {
    # KernelControls runs in the paper's Lake environment. Lean4Lean.Replay
    # imports these Batteries modules even when the paper never imports them.
    local probe="$base/control-imports"
    lake --no-cache --no-ansi build +Batteries.Data.List.Basic:olean \
        +Batteries.Data.UnionFind.Basic:olean +Batteries.Tactic.OpenPrivate:olean
    bash verification/restore-checker.sh "$probe"
    bash verification/external-build.sh "$probe" "$rec/independent" || {
        tail -n 60 "$rec/independent/external-build.log" >&2
        return 1
    }
    # Elaborate the control driver before building the project. Its actual
    # acceptance and rejection tests still run on the full root in official().
    LEAN_PATH="$probe/.lake/build/lib/lean" \
        lake --no-cache env lean verification/KernelControls.lean
    echo 'PASS KernelControls imports in the project environment'
}

prepare() {
    local file=lean-4.34.1-linux.tar.zst
    local digest=47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4
    curl -fsSL --retry 5 --retry-all-errors --max-time 1200 \
        "https://github.com/leanprover/lean4/releases/download/v4.34.1/$file" -o "$base/$file"
    printf '%s  %s\n' "$digest" "$base/$file" | sha256sum -c -
    tar --zstd -xf "$base/$file" -C "$base"
    unlink "$base/$file"
    lean --version | grep -F '5045d0056413266e57c625dcd7c365b10e377c52'
    lake --version
    test ! -e .lake/packages
    for attempt in 1 2 3; do
        if python3 verification/fetch-locked.py; then break; fi
        if (( attempt == 3 )); then return 1; fi
        # Quarantine incomplete checkouts within this runner's scratch tree.
        mv .lake/packages "$base/incomplete-$attempt"
    done
    python3 "$scripts/build.py" external > "$base/mathlib.txt"
    mapfile -t modules < "$base/mathlib.txt"
    # Fetch only the upstream Mathlib closure. Lake builds any missing objects.
    lake --no-cache exe cache get "${modules[@]}" ||
        lake --no-cache exe cache get "${modules[@]}" ||
        echo 'Cache incomplete. Building the missing external objects from source.'
    local -a goals=()
    for module in "${modules[@]}"; do goals+=("+$module:olean"); done
    lake --no-cache --no-ansi build "${goals[@]}"
    check_control_imports
    python3 verification/inputs.py --externals
    test -z "$(find .lake/build -name '*.olean' -print -quit 2>/dev/null || true)"
    pack deps _ci/lean-4.34.1-linux "$project_dir/.lake/packages"
}

start_build() {
    test ! -e .lake/build
    test ! -e "$LAKE_CACHE_DIR"
    test -z "$(find proof -name '*.olean' -print -quit)"
    # The path variables must expand in the subshell created by Lake.
    # shellcheck disable=SC2016
    lake --no-cache env bash -c 'pwd -P; printf "%s\n" "$LEAN_PATH" "$LEAN_SRC_PATH" "$LAKE_CACHE_DIR" "$LAKE_ARTIFACT_CACHE"' > "$rec/paths.txt"
    test -z "$(find .lake/build -name '*.olean' -print -quit 2>/dev/null || true)"
    {
        date -u -Ins
        pwd -P
        printf 'Commit %s, run %s\n' "$GITHUB_SHA" "$GITHUB_RUN_ID"
        lean --version
        lake --version
        python3 --version
        echo 'Zero initial project objects. Locked dependencies only.'
    } | tee "$rec/run.log"
}

batch() {
    local n=$1
    if (( n == 1 )); then
        start_build
    else
        restore "build-$((n - 1))"
    fi
    python3 "$scripts/build.py" "$n" "$rec" | tee -a "$rec/run.log"
    if (( n == 4 )); then
        python3 "$scripts/build.py" receipts "$rec" | tee -a "$rec/run.log"
        python3 verification/inputs.py --objects
        echo 'build exit 0' >> "$rec/run.log"
    fi
    pack "build-$n" "$project_dir/.lake/build" _ci/run/records
}

kernel() {
    local checker
    checker="$(lean --print-prefix)/bin/leanchecker"
    sha256sum "$checker" | tee -a "$rec/run.log"
    echo "Stock kernel replay of $target"
    /usr/bin/time -v lake --no-cache env "$checker" --fresh --verbose "$target" > "$rec/kernel.log" 2>&1
    echo 'checker exit 0' >> "$rec/run.log"
    python3 verification/inputs.py --objects --externals | tee -a "$rec/run.log"
    echo 'status 0' >> "$rec/run.log"
    bash verification/project-audit.sh "$rec" "$tables" inventory terms copies collector prints cache analysis basis |
        tee "$rec/audit-stages.log"
    python3 verification/certificate.py "$rec" --record | tee "$rec/certificate.log"
    python3 verification/environment.py "$rec/toolchain-and-external.tsv.gz" --record | tee "$rec/external-inputs.log"
    python3 verification/origins.py "$rec" | tee "$rec/origins.log"
    bash verification/census.sh "$rec" "$tables" | tee "$rec/independent/census-stages.log"
    pack kernel run/records
}

official() {
    restore kernel
    bash verification/project-audit.sh "$rec" "$tables" whole endpoints | tee -a "$rec/audit-stages.log"
    bash verification/checks.sh "$rec/obligations" "$work/checks" | tee "$rec/extra-stages.log"
    bash verification/extended-audit.sh "$rec" "$tables" "$work/checks" | tee "$rec/obligations/expanded-stages.log"
    bash verification/duplicate-origins.sh "$rec" "$work/checks" | tee "$rec/duplicate-origins-stages.log"
    bash verification/duplicate-binders.sh "$rec"
    python3 -u verification/duplicate-origins.py "$rec" | tee "$rec/duplicate-origins/summary.log"
    bash verification/restore-checker.sh "$work/lean4lean" | tee "$rec/independent/offline-source.log"
    bash verification/external-build.sh "$work/lean4lean" "$rec/independent"
    bash verification/kernel-controls.sh "$rec" "$work/lean4lean" | tee "$rec/controls/check.log" || {
        tail -n 60 "$rec/controls/kernel-controls.log" >&2
        return 1
    }
    bash verification/external-strict-build.sh "$work/lean4lean" "$work/l4strict" "$rec/independent"
    pack evidence-official run/records run/checks run/lean4lean run/l4strict
}

independent() {
    local part=$1
    restore evidence-official
    python3 verification/environment.py "$rec/toolchain-and-external.tsv.gz"
    python3 verification/origins.py "$rec"
    if [[ $part == extended ]]; then
        bash verification/external-extra.sh "$rec" "$tables" "$work/lean4lean" "$work/l4checks" "$work/checks" |
            tee "$rec/independent/extra-stages.log"
        pack evidence-extended run/records/independent/{extended.txt,WholeExtended.lean,extended-build.log,extended.tsv.gz,extended-summary.log,extended-replay.log.gz,extra-stages.log}
    else
        bash verification/external-replay.sh "$rec" "$tables" "$work/lean4lean" "$work/l4strict" "$part" |
            tee "$rec/independent/$part-stages.log"
        local -a files=(run/records/independent/"$part"-{replay.log.gz,summary.log,stages.log})
        if [[ $part == strict ]]; then files+=(run/records/independent/independent.tsv.gz); fi
        pack "evidence-$part" "${files[@]}"
    fi
}

report() {
    for label in official full strict extended; do restore "evidence-$label"; done
    python3 verification/reconcile.py "$rec" | tee "$rec/reconciliation.log"
    python3 verification/census.py "$rec" | tee "$rec/independent/census-coverage.log"
    python3 verification/certificate.py "$rec"
    python3 verification/paper_index.py --records "$rec" | tee "$rec/paper-index.log"
    (
        cd "$rec"
        test ! -e SHA256SUMS
        find . -type f -print0 | sort -z | xargs -0 sha256sum > "$work/record-hashes"
        cp "$work/record-hashes" SHA256SUMS
        sha256sum -c --status SHA256SUMS
    )
    pack records run/records
    {
        echo '### Paper II verification'
        echo 'The two strict replay tables agree byte for byte.'
        echo 'The full records are attached to this run.'
        echo '```text'
        cat "$rec/reconciliation.log" "$rec/independent/census-coverage.log"
        echo '```'
    } >> "$GITHUB_STEP_SUMMARY"
}

case "$stage" in
    deps) prepare ;;
    report) report ;;
    *)
        restore deps
        python3 verification/inputs.py --externals
        case "$stage" in
            build-[1-4]) batch "${stage#build-}" ;;
            kernel) restore build-4; kernel ;;
            official) restore build-4; official ;;
            full|strict|extended) restore build-4; independent "$stage" ;;
            *) exit 2 ;;
        esac ;;
esac
sha256sum --strict -c --status SHA256SUMS
df -h .
echo "PASS $stage"
