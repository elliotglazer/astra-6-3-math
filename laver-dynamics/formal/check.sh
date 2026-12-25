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
for module in Height Atoms Factors Intervals Fourth Cycle Classification Transfer Minimum Products Twist Width Survival Sixteen Times; do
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
    # The two extracted modules use some deprecated names in the pinned sources.
    for module in SquareInputs Carry FiniteStretches Square; do
        case "$module" in
            SquareInputs|FiniteStretches)
                (cd "$work" && lean +leanprover/lean4:v4.36.0 \
                    -o "$module.olean" "$module.lean") > "$work/$module.log" || {
                    cat "$work/$module.log"
                    exit 1
                } ;;
            *) lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean" ;;
        esac
    done
    for module in RowCert ByteRules Insertion Prefix; do
        lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
    done
    python3 prefix_cert.py "$work/TwentyData.lean"
    (cd "$work" && lean +leanprover/lean4:v4.36.0 -DwarningAsError=true \
        -o TwentyData.olean TwentyData.lean)
    lean -j6 -DwarningAsError=true -o "$work/TwentyCheck.olean" TwentyCheck.lean
    python3 bytes_cert.py "$work/ByteData.lean"
    (cd "$work" && lean +leanprover/lean4:v4.36.0 -DwarningAsError=true \
        -o ByteData.olean ByteData.lean)
    python3 -B carry_cert.py "$work/CarryData.lean"
    (cd "$work" && lean +leanprover/lean4:v4.36.0 -DwarningAsError=true \
        -o CarryData.olean CarryData.lean)
    for module in ByteCheck Seed Decay Coupling FiniteTail RowTail NextBit FourBytes FourCount SmallPeriods Forcing Midpoint \
        ByteStats TwoBytes FiveSteps LastByte SharpCount \
        DiagonalDigits RankDescent LowFill Amplify DyadCut CubeJump CubePrefix CubeCut CubeTerminal \
        CubeDigits CubeFull WideScale Aligned F19 Outer Inner OldFill Weak Lift Diagonal \
        BlockEnd CapInduction Exceptional Transition Repeated Pure ShiftRank ShortRanks \
        ShiftTransport MixedDigit ShortReady Transitions SmallStep Thirteen LongRank \
        LastDigits LastShift LastPure LastPrefix LastInterval LastRows LastMixed \
        FourCarry CarryEdge; do
        lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
    done
    lean -j6 -DwarningAsError=true -o "$work/CarryRows.olean" CarryRows.lean
    for module in CarryCheck Certified SmallProduct StrictSteps; do
        lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
    done
    lean -DwarningAsError=true BlockAudit.lean | tee "$work/blockaudit"
    diff -u block-axioms.txt "$work/blockaudit"
fi

# A built mathlib checkout, either standalone or in a parent Lake workspace.
if [[ $# -ge 3 ]]; then
    mathlib="$3"
    revision=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    if [[ $(git -C "$mathlib" rev-parse HEAD) != "$revision" ]]; then
        echo "Expected mathlib at $revision" >&2
        exit 1
    fi
    deps="$mathlib/.lake/packages"
    if [[ ! -d "$deps/batteries" ]]; then
        deps=$(dirname "$mathlib")
    fi
    export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean"
    for dep in batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
        export LEAN_PATH="$LEAN_PATH:$deps/$dep/.lake/build/lib/lean"
    done
    for module in Law HaarRows Moments Support JumpCover Dimension Interval LimitingLaw DynamicsCycle LimitShelf Congruence; do
        lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
    done
    lean -DwarningAsError=true LawAudit.lean | tee "$work/lawaudit"
    diff -u law-axioms.txt "$work/lawaudit"
fi
