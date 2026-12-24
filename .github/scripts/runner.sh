#!/usr/bin/env bash
# Only for an ephemeral GitHub-hosted Linux runner. Never part of local replay.
set -euo pipefail
[[ ${GITHUB_ACTIONS:-} == true && ${RUNNER_OS:-} == Linux &&
   ${RUNNER_ENVIRONMENT:-} == github-hosted && "$PWD" == "$GITHUB_WORKSPACE" ]] || exit 1

# Reserve disk for the toolchain, imported objects, and kernel working sets.
if (( $(df -BG --output=avail . | tail -1 | tr -dc '0-9') < 48 )); then
    sudo rm -rf -- /usr/local/lib/android /usr/share/dotnet /opt/ghc \
        /usr/local/.ghcup /opt/hostedtoolcache/CodeQL /usr/share/swift
fi
available=$(awk '/^(MemTotal|SwapTotal):/ {s += $2} END {print int(s/1048576)}' /proc/meminfo)
if (( available < 30 )); then
    swap="$RUNNER_TEMP/c30r.swap"
    test ! -e "$swap"
    (umask 077; fallocate -l "$((30 - available))G" "$swap")
    sudo mkswap "$swap"
    sudo swapon "$swap"
fi
free -h
df -h .
