#!/usr/bin/env bash
# Run from anywhere. The checkout passed as the argument is read only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rev=90b46bfe40481994ea73a3d79de9dd3b9ff8423b
checkout=${1:?Supply the local path of Rogerhu12/laver-reflection}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
git -C "$checkout" archive "$rev" | tar -x -C "$work"
cd "$work"
if [[ ${FULL_HU:-0} == 1 ]]; then
  cp "$here/GroundPeriod.lean" LTF/GROWTH/
else
  python3 "$here/focus.py"
fi
lake build LTF.GROWTH.Small.Complete LTF.GROWTH.GroundPeriod LTF.A.TruthPA LTF.SUPPLY.NumericTrial \
  LTF.GROWTH.Witness.Model LTF.TOP2.BranchMergeSeparation LTF.TOP2.BranchGrowInfinity \
  LTF.TOP2.LanguageCuts LTF.TOP3.Matrix LTF.TOP3.OffsetRank LTF.D.Bind LTF.A.HoldsComplete \
  LTF.A.HoldsSound LTF.DESCENT.ReadLayout LTF.HUGE.Natural LTF.GROWTH.Witness.ArBind \
  LTF.Transfer.Language.Emit LTF.Transfer.Language.Unique LTF.Transfer.Forward
bash "$here/replay.sh"
