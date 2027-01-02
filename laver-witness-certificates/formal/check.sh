#!/usr/bin/env bash
# Pass absolute paths to the Hu clone and the fork containing PR 4.
set -euo pipefail
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
git -C "${1:?path to laver-reflection}" archive 90b46bfe40481994ea73a3d79de9dd3b9ff8423b LT | tar -x -C "$temp"
git -C "${2:?path to the contributor fork}" archive 1f0570b4a2d4704665455907ad4381223b838b2d \
    laver-dynamics/formal/{Atoms,Intervals}.lean | tar -x -C "$temp" --strip-components=2
export LEAN_PATH="$temp"
for mod in LT/Rows LT/Period LT/Algebra LT/Action LT/Orbit Atoms Intervals; do
    (cd "$temp" && lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o "$mod.olean" "$mod.lean")
done
for mod in Cutoffs Certificates Progressions Strategies; do
    lean -DwarningAsError=true -o "$temp/$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true Audit.lean | tee "$temp/audit"
diff -u axioms.txt "$temp/audit"
