#!/usr/bin/env bash
# Run from the prepared build directory. check.sh calls this automatically.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
obj=$(mktemp -d)
trap 'rm -rf -- "$obj"' EXIT
export LEAN_PATH="$obj:$PWD/.lake/build/lib/lean"
# Compile the same line construction as the standalone supplement under
# Hu's pinned toolchain, keeping its namespace and import paths.
mkdir -p "$obj/Consequences"
for name in Basic Rows Scaling; do
  lean -DwarningAsError=true --root="$here/../lean" "$here/../lean/Consequences/$name.lean" \
    -o "$obj/Consequences/$name.olean"
done
for name in Finite LocalTrial Exclusion LongTrial Obstruction Free Product Transfer Shorten Uniform \
  StandardNames ReadTrace TraceWorld TraceShift TraceGraph TraceSegments TraceAxioms \
  MoveWorld Inner InnerMotion TraceBase Capture Ambient SegmentZF TraceZF \
  Reading BoundedNames InnerNumbers Counter Fixed InternalSyntax Widths \
  SearchSyntax BoundedSearch PlotSpec Plots Iteration FiniteGraph Calculations ValueTransfer \
  ArithmeticFailure SegmentRanks CriticalOrbit TrialSentence EmbeddingFailure WitnessBlock TupleStandard \
  TargetSyntax TargetSemantics SourceSyntax SourceGraph TapeCodes TermConversion \
  MatrixConversion TargetFailure ProofConversion HugeStandard \
  ProofTrees ProofCheck ProofSearch TrialSearch Interval Range RangeCutoff RangeExclusion \
  ScaleIndex ScaleRows LongPrefix LongTrialRange Theorem14; do
  lean -DwarningAsError=true --root="$here" "$here/$name.lean" -o "$obj/$name.olean" | tee "$obj/$name.log"
  if grep -q 'sorryAx' "$obj/$name.log"; then exit 1; fi
done
