# Two guesses on countable binary stacks

## Result and scope

The [standalone source](run_coding_K2.tex) and [typeset manuscript](run_coding_K2.pdf) give a proposed consistency proof over ZFC. For each fixed positive integer R, the construction supplies a ccc extension with a run of R successive threshold increments. The construction can depend on R. The proof does not provide a single model with runs of every length.

The appendix proves a stronger endpoint. For every fixed positive m and all sufficiently large q, one can choose a ccc extension in which G(4q+3) = q and G(4q+m+4) ≥ q+m. The main construction separately uses 4q+2 and permits up to four flat steps. The stronger endpoint relies on additional arguments at the witnesses, the parity bits and the immediate predecessor tables.

Taking m = 2R+1 in the appendix gives all thresholds through q+1 exactly, at four players per point. In addition, one of the following equations holds throughout 0 ≤ j ≤ R.

* M₂(q+1+j) = 4q+4+j
* M₂(q+R+1+j) = 4q+R+5+j

For example at R = 2 the run can start at q+1 or q+3. The argument chooses no numerical bound for the size of q.

## Proof map

- The opening reduction removes the distinguished labels and first-stage tags. In the parity nomination section alone the discard count includes both scans. The excess-label parameter there is the later r. The matching cutoff in the combined rule is b+2h. The earlier b+h lemmas are used with the explicit change of variables in the matching section.
- The low nominations use paired labels, a cofactor sign, seven pairs per complete cluster and a favorable parity at a closed missing set. Pressure from a high number of repeated labels is handled in the sections on the matching and the two subsequent changes for zero-private actors.
- The information estimate uses low-degree Walsh energy, a common resampling grid, differences in sparse directions and a choice between two menus. The signed-copy tests have degree at most four on each closed private row. Every first source and each fallback source is distinct within the tests as stipulated in the mask theorem.
- The heavy comparison handles probes using two different grant flags as well as a single flag. The interpolation step after the Hall estimate bounds edits in every label chunk. Its interpolation parameter can be fixed after the gate and visibility estimates.
- The common-mask theorem fixes one mask at each label. Local lookups read the factor at that label's actual line. Foreign lookups and up to two exceptional masks per position are excluded simultaneously on the finite cube. The finite state section verifies the joint visibility and score hypotheses.
- The lifting argument uses preliminary antichains over the appropriate rank cuts. Newly added Cohen bits on selected masks are padded in the prescribed box or star before returning to the full diagram. Each column operation is applied at a center with at most one additional private label per required tag.
- The appendix uses independent parity bits indexed by distinguished labels and the clusters met by the apparent missing set. Every query at an editable entry misses the bit controlling that entry, even when other parity bits are visible. After saturation, the extra grants at direct predecessors touch only previously charged observers.

## Reproducing the finite checks

Run `python run_coding_verify.py` using Python 3.10 or later, with the standalone TeX file next to it. There are no third-party imports. The checker reads the actual octet table from that source, performs exhaustive checks on small graphs, and uses a fixed seed for the larger graph sample.

| Check | Number of cases |
| --- | ---: |
| Octet masks | 256 |
| Pairs of seven-packet patterns | 4,096 |
| Ordered graphs on four labels and five actors | 161,051 |
| Larger sampled ordered graphs | 10,000 |
| Ordered lists for marker-pair balance | 16,384 |
| Mixed witness profiles | 359,436 |
| Small nominal quota cases | 115,076 |
| Larger extreme quota count tuples | 17,852,278 |

All these tests completed without an assertion failure. These are finite checks, and the asymptotic and forcing arguments remain mathematical proofs requiring review. No theorem prover was used.

## Typesetting

The manuscript source contains the full text and all macros. It can be typeset via `tectonic -X compile run_coding_K2.tex`, or a standard LaTeX engine with the packages in its preamble and enough passes for references. The compiled version has 107 pages. Its last run reported no unresolved references or overfull boxes.

