#!/usr/bin/env bash
# Supply a local clone of https://github.com/Rogerhu12/laver-reflection.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
revision=90b46bfe40481994ea73a3d79de9dd3b9ff8423b
git -C "${1:?pass the absolute path to the laver-reflection clone}" archive "$revision" LT |
    tar -x -C "$work"
export LEAN_PATH="$work"
for module in Rows Period Algebra Action Orbit; do
    (cd "$work" && lean +leanprover/lean4:v4.36.0 -DwarningAsError=true \
        -o "LT/$module.olean" "LT/$module.lean")
done
for module in Height Cycle Classification Transfer Minimum Products Twist Width Survival Sixteen Times; do
    lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
done
lean -DwarningAsError=true Audit.lean | tee "$work/audit"
diff -u axioms.txt "$work/audit"

# The probability supplement also needs hzyhhzy/laver-table-results.
if [[ $# -ge 2 ]]; then
    python3 blocks.py "$2" "$work"
    for module in Words Reset Counts Stopping Jump; do
        lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
    done
    lean -DwarningAsError=true BlockAudit.lean | tee "$work/blockaudit"
    diff -u block-axioms.txt "$work/blockaudit"
fi
