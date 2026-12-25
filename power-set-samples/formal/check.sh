#!/usr/bin/env bash
# Build every module in a temporary directory and compare the axiom reports.
# Set MATHLIB_PATH to a LEAN_PATH for a built Mathlib to include
# the modules that need it.
set -euo pipefail
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export LEAN_PATH="$temp"
build() { lean -DwarningAsError=true -o "$temp/$1.olean" "$1.lean"; }
chain() { for mod in "$@"; do build "$mod"; done; }
# The same with Mathlib available.
with_mathlib() { export LEAN_PATH="$temp:$MATHLIB_PATH"; chain "$@"; }
join() { for pid in "$@"; do wait "$pid"; done; }
# Independent branches of the import graph run together.
build SetTheory & sets=$!
chain Tables Sections TwoSteps Chains Definable
chain Rules FiniteLists & lists=$!
chain Classes Strong
chain Clauses Cycle Model & model=$!
chain Squares Codes & codes=$!
build Edges & edges=$!
chain Bounds Subsets
join "$sets"
if [ -n "${MATHLIB_PATH:-}" ]; then
    (with_mathlib Isometry) & isometry=$!
    (with_mathlib Arithmetic Omega Coding) & omega=$!
fi
chain Interpretation Axioms
join "$lists" "$model" "$edges" "$codes"
build Motion & motion=$!
chain Lists Levels
if [ -n "${MATHLIB_PATH:-}" ]; then
    (with_mathlib Ordinals) & ordinals=$!
    (with_mathlib Compactness) & compact=$!
    join "$omega"
    (with_mathlib Sums Projection Internal Stages Match) & match=$!
    (with_mathlib Universe Ords OmegaModel) & universe=$!
    join "$ordinals" "$compact"
    (with_mathlib Existence) & existence=$!
    (with_mathlib Simplex) & simplex=$!
fi
join "$motion"
chain Origin OneMotion
lean -DwarningAsError=true Audit.lean > "$temp/audit" || { cat "$temp/audit"; exit 1; }
diff -u axioms.txt "$temp/audit"
echo "Lean modules and axiom reports OK"
if [ -n "${MATHLIB_PATH:-}" ]; then
    export LEAN_PATH="$temp:$MATHLIB_PATH"
    join "$existence"
    build MotionExistence & motionlists=$!
    build Sizes & sizes=$!
    join "$universe"
    build Rows & rows=$!
    join "$simplex"
    build EdgeExistence & edgelists=$!
    join "$match"
    chain ArithmeticStrength & strength=$!
    join "$rows"
    chain Shadow FiniteSets Answers Samples & finite=$!
    join "$isometry" "$motionlists"
    chain Motions MotionLists
    join "$strength"
    build EdgeArithmetic & edge=$!
    build ArithmeticStandard & standard=$!
    build MotionArithmetic & motion=$!
    join "$finite"
    chain Countable InnerTypes InnerRows InnerSamples InnerChains & inner=$!
    chain UpperBound Reserve
    join "$edgelists" "$edge" "$standard" "$motion"
    chain EdgeThreshold MotionThreshold & threshold=$!
    build Standard & finite=$!
    build EdgeStandard
    join "$threshold" "$finite" "$sizes"
    build Domination
    build Growth & growth=$!
    chain Certificate BoundedFormulas Independence
    join "$growth" "$inner"
    build Strictness
    lean -DwarningAsError=true AuditMathlib.lean > "$temp/audit-mathlib" || { cat "$temp/audit-mathlib"; exit 1; }
    diff -u axioms-mathlib.txt "$temp/audit-mathlib"
    echo "Mathlib modules OK"
else
    echo "Ordinals, Compactness, Existence, Simplex, EdgeExistence, Isometry, MotionExistence, Motions, MotionLists, Sizes, Growth and the thirty-six modules on arithmetic SKIPPED (MATHLIB_PATH is not set)"
fi
