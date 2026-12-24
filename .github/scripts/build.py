"""Partition the frozen import graph, run Lake, and check every build receipt."""
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys

ROOT = "C30RPublishedAndActualSectionEndAcceptance"
# Later modules are more expensive. Boundaries use the measured build profile.
CUT = (0, 4350, 7400, 10400, 12264)
MODS = set(Path("verification/modules.txt").read_text().splitlines())
LIB = Path(".lake/build/lib/lean")
IR = Path(".lake/build/ir")
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|all) +)*import\s+([\w.]+)")
HEADER = re.compile(r"^.*?\[\d+/\d+\]\s+(Built|Replayed) (\S+)")
BAD = re.compile(r"^error:|sorryAx|declaration uses .sorry.|kernel exception", re.I | re.M)


def imports(source):
    return set(IMPORT.findall(source.read_text()))


def plan():
    deps = {m: imports(Path("proof", m.replace(".", "/") + ".lean")) for m in sorted(MODS)}
    external = set().union(*deps.values()) - MODS
    assert len(external) == 394 and all(m.startswith("Mathlib.") for m in external)
    for p in Path("verification").rglob("*.lean"):
        external.update(m for m in imports(p) if m.startswith("Mathlib."))
    graph = {m: sorted(d & MODS) for m, d in deps.items()}
    order = list(TopologicalSorter(graph).static_order())
    assert len(order) == len(MODS) == CUT[-1] and order[-1] == ROOT
    assert MODS - set().union(*graph.values()) == {ROOT}
    return graph, order, sorted(external)


def objects():
    return {".".join(x.relative_to(LIB).with_suffix("").parts) for x in LIB.rglob("*.olean")}


def prune_setup():
    # A finished trace means Lake has closed this per-invocation compiler input.
    # Preserve the trace, all object files, their hashes and the C output.
    for path in IR.rglob("*.setup.json"):
        stem = str(path.relative_to(IR)).removesuffix(".setup.json")
        if (LIB / (stem + ".trace")).is_file():
            path.unlink()


def build(batch, records):
    graph, order, _ = plan()
    before, end = CUT[batch - 1], CUT[batch]
    assert objects() == set(order[:before]), "unexpected incoming project objects"
    new = set(order[before:end])
    targets = sorted(new - {dep for m in new for dep in graph[m]})
    if batch == 4:
        assert targets == [ROOT]
    print(f"Batch {batch}: {len(new)} new modules, {len(targets)} Lake targets", flush=True)
    (records / f"batch-{batch}.txt").write_text("".join(m + "\n" for m in order[before:end]))
    cmd = ["/usr/bin/time", "-v", "lake", "--no-cache", "--no-ansi", "build"]
    path = records / f"batch-{batch}.log"
    with path.open("xb") as log:
        with subprocess.Popen(cmd + [f"+{m}:olean" for m in targets],
                              stdout=log, stderr=subprocess.STDOUT) as proc:
            while True:
                try:
                    status = proc.wait(timeout=90)
                    break
                except subprocess.TimeoutExpired:
                    prune_setup()
                    print(f"Batch {batch}: {len(objects())} of {end} objects present", flush=True)
    if status:
        print("\n".join(path.read_text(errors="replace").splitlines()[-80:]))
        raise SystemExit(status)
    prune_setup()
    assert objects() == set(order[:end]), "batch produced an unexpected module set"
    log = path.read_text()
    built = Counter()
    for line in log.splitlines():
        header = HEADER.match(line)
        if header and header[1] == "Built" and header[2] in MODS:
            built[header[2]] += 1
    assert built == Counter(new) and not BAD.search(log), "unexpected Lake receipts or errors"
    print(f"PASS batch {batch} with {len(built)} fresh project builds")


def receipts(records):
    # Keep each original Lake log. The combined receipt stream excludes only
    # repeated diagnostic blocks from already verified earlier batches.
    seen = set()
    with (records / "build.log").open("x") as combined:
        for batch in range(1, 5):
            expected = set((records / f"batch-{batch}.txt").read_text().splitlines())
            raw = (records / f"batch-{batch}.log").read_text()
            assert "Exit status: 0" in raw and "Build completed successfully" in raw
            assert not BAD.search(raw)
            skip = False
            built = Counter()
            repeated = 0
            for line in raw.splitlines(keepends=True):
                header = HEADER.match(line)
                if header:
                    kind, name = header.groups()
                    skip = kind == "Replayed" and name in MODS
                    if skip:
                        assert name in seen, f"unaccounted cached module {name}"
                        repeated += 1
                    elif name in MODS:
                        built[name] += 1
                elif line.startswith("Build completed successfully"):
                    skip = False
                if not skip:
                    combined.write(line)
            assert not seen & expected and built == Counter(expected)
            seen.update(expected)
            print(f"Batch {batch}: {len(built)} fresh, {repeated} repeated diagnostic blocks")
    assert seen == MODS


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    op = sys.argv[1]
    if op == "external":
        print(*plan()[2], sep="\n")
    elif op == "receipts":
        receipts(Path(sys.argv[2]))
    elif op in ("1", "2", "3", "4"):
        build(int(op), Path(sys.argv[2]))
    else:
        raise ValueError(op)
