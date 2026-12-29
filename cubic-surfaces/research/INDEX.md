# Mathematical records by origin

[Project guide](../RESEARCH.md) · [Original line ranges and SHA-256 digests](ORIGINS.tsv) · [Release inventory](../verification/CLAIMS.md)

These files preserve the development of the argument. An objection, conjecture, or unfinished calculation in a historical note records the state at that point. Refer to the [findings register](../verification/FINDINGS.md) for the outcome on the released proof.

The line ranges in the provenance table are one-based and inclusive. The first digest binds the whole original input, even for a short selection. The second binds this edition. A table entry with the same original name but a different input digest refers to different material.

* **exact** preserves the original bytes.
* **links** relocates links into the application inventory. If no link needed relocation the digests agree.
* **math** presents the mathematical text of a working file in edited form. Nonmathematical labels, paths, earlier repository identifiers, relative links, encoding and line endings may change.
* **extract** selects indicated parts of a longer notebook and applies the same editorial treatment. Section numbers, formula numbers and old cross-references retain their historical meaning. A link to a selected notebook need not include every section referred to in passing.

Bare references to earlier notes describe the context of an experiment. Some refer to absent material outside this selection. No such reference is needed to follow the current proof. Source ledgers preserve their original input descriptions. The [application inventory](../verification/SOURCES.md) gives the disposition after assembly.

## From the assembly to the article

* [Proof body P](article-reading/assembly-body.tex) is a line extract of the revised assembly after the checks between sections. Line 1 is line 188 of that assembly. Its original macros are retained, so read this as a fragment. The seven mathematical changes from [I](interface-checks/cubics-interface-copy.tex) are identified in the [findings register](../verification/FINDINGS.md#checks-across-proof-steps).
* [Reading copy J](article-reading/cubics-article-copy.tex) is the complete, superseded first article in the present format. It includes the numbered results and the local comparison in Appendix F. The [article review](../verification/FINDINGS.md#reading-the-article) records the mathematical objections and the changes made in response. The [published text](../manuscript/cubic-surfaces.tex) incorporates those revisions.

## Drafts before assembly

Superseded arguments in their original form. Sections and decision are TeX fragments.

| File | Form |
| --- | --- |
| [bm-and-trace.md](drafts/bm-and-trace.md) | exact |
| [decision.tex](drafts/decision.tex) | exact |
| [dimensions.md](drafts/dimensions.md) | exact |
| [family-proof.md](drafts/family-proof.md) | exact |
| [sections.tex](drafts/sections.tex) | exact |

## Targeted checks

Twelve mathematical reviews on specified inputs. Relative source links have been adapted for this package.

| File | Form |
| --- | --- |
| [exceptions.md](audits/exceptions.md) | links |
| [fixed.md](audits/fixed.md) | links |
| [gluing.md](audits/gluing.md) | links |
| [hyperplanes.md](audits/hyperplanes.md) | links |
| [local-global.md](audits/local-global.md) | links |
| [nine-units.md](audits/nine-units.md) | links |
| [pointing.md](audits/pointing.md) | links |
| [polar.md](audits/polar.md) | links |
| [signs.md](audits/signs.md) | links |
| [sums.md](audits/sums.md) | links |
| [trace.md](audits/trace.md) | links |
| [trees.md](audits/trees.md) | links |

## Readers of the assembled version

Reports on [the preserved reading copy](second-reading/cubics-for-review.tex). Each report is limited to its own mathematical scope. Corrections after that reading are in the [findings register](../verification/FINDINGS.md).

| File | Form |
| --- | --- |
| [01-descent.md](second-reading/01-descent.md) | exact |
| [02-parametrization.md](second-reading/02-parametrization.md) | exact |
| [03-polar.md](second-reading/03-polar.md) | exact |
| [04-matching.md](second-reading/04-matching.md) | exact |
| [05-exceptional.md](second-reading/05-exceptional.md) | exact |
| [06-sheets.md](second-reading/06-sheets.md) | exact |
| [07-inertia.md](second-reading/07-inertia.md) | exact |
| [08-traits.md](second-reading/08-traits.md) | exact |
| [09-local.md](second-reading/09-local.md) | exact |
| [10-lci.md](second-reading/10-lci.md) | exact |
| [11-equivariant.md](second-reading/11-equivariant.md) | exact |
| [12-pencil.md](second-reading/12-pencil.md) | exact |
| [13-duality.md](second-reading/13-duality.md) | exact |
| [14-collision.md](second-reading/14-collision.md) | exact |
| [15-chebotarev.md](second-reading/15-chebotarev.md) | exact |
| [16-slicing.md](second-reading/16-slicing.md) | exact |
| [17-algorithm.md](second-reading/17-algorithm.md) | exact |
| [18-nine.md](second-reading/18-nine.md) | exact |
| [19-scope.md](second-reading/19-scope.md) | exact |
| [20-uniformity.md](second-reading/20-uniformity.md) | exact |
| [cubics-for-review.tex](second-reading/cubics-for-review.tex) | exact |

## Checks across proof steps

Twenty further reports from the same readers on [the revised TeX](interface-checks/cubics-interface-copy.tex), assigned across section boundaries. See the [dispositions](../verification/FINDINGS.md#checks-across-proof-steps).

| File | Form |
| --- | --- |
| [01-places.md](interface-checks/01-places.md) | exact |
| [02-boundary.md](interface-checks/02-boundary.md) | exact |
| [03-fixed.md](interface-checks/03-fixed.md) | exact |
| [04-endpoints.md](interface-checks/04-endpoints.md) | exact |
| [05-extension.md](interface-checks/05-extension.md) | exact |
| [06-torsor.md](interface-checks/06-torsor.md) | exact |
| [07-finite-parts.md](interface-checks/07-finite-parts.md) | exact |
| [08-poles.md](interface-checks/08-poles.md) | exact |
| [09-uniform.md](interface-checks/09-uniform.md) | exact |
| [10-cuts.md](interface-checks/10-cuts.md) | exact |
| [11-albanese.md](interface-checks/11-albanese.md) | exact |
| [12-translations.md](interface-checks/12-translations.md) | exact |
| [13-parity.md](interface-checks/13-parity.md) | exact |
| [14-return.md](interface-checks/14-return.md) | exact |
| [15-images.md](interface-checks/15-images.md) | exact |
| [16-grid.md](interface-checks/16-grid.md) | exact |
| [17-test.md](interface-checks/17-test.md) | exact |
| [18-affine.md](interface-checks/18-affine.md) | exact |
| [19-inputs.md](interface-checks/19-inputs.md) | exact |
| [20-codimension.md](interface-checks/20-codimension.md) | exact |
| [cubics-interface-copy.tex](interface-checks/cubics-interface-copy.tex) | exact |

## Source and application records

Full texts. Consult the [source inventory](../verification/SOURCES.md) before using any conclusion, especially where another argument replaced a proposed citation.

| File | Form |
| --- | --- |
| [affine.md](../verification/sources/affine.md) | exact |
| [closed-point.md](../verification/sources/closed-point.md) | exact |
| [cusp.md](../verification/sources/cusp.md) | exact |
| [deformation.md](../verification/sources/deformation.md) | exact |
| [effective.md](../verification/sources/effective.md) | exact |
| [matching.md](../verification/sources/matching.md) | exact |
| [monodromy.md](../verification/sources/monodromy.md) | exact |
| [nine.md](../verification/sources/nine.md) | exact |
| [pairing.md](../verification/sources/pairing.md) | exact |
| [rays.md](../verification/sources/rays.md) | exact |
| [secants.md](../verification/sources/secants.md) | exact |
| [sections.md](../verification/sources/sections.md) | exact |
| [selmer.md](../verification/sources/selmer.md) | exact |
| [sha.md](../verification/sources/sha.md) | exact |
| [singular.md](../verification/sources/singular.md) | exact |
| [slicing.md](../verification/sources/slicing.md) | exact |
| [specialization.md](../verification/sources/specialization.md) | exact |
| [symmetric.md](../verification/sources/symmetric.md) | exact |
| [tori.md](../verification/sources/tori.md) | exact |

## Checks during development

Working extracts, including the two earlier readings of the surface argument. Each reference to the current proof refers to its historical version.

| File | Form |
| --- | --- |
| [arithmetic_actuator.md](crosschecks/arithmetic_actuator.md) | extract |
| [automorphic_bounds.md](crosschecks/automorphic_bounds.md) | extract |
| [branch_purity.md](crosschecks/branch_purity.md) | extract |
| [bsd_input_audit.md](crosschecks/bsd_input_audit.md) | extract |
| [conductor-audit.md](crosschecks/conductor-audit.md) | extract |
| [decision-product.md](crosschecks/decision-product.md) | extract |
| [e8-parity.md](crosschecks/e8-parity.md) | extract |
| [e8_lattice_audit.md](crosschecks/e8_lattice_audit.md) | extract |
| [exceptional_nine.md](crosschecks/exceptional_nine.md) | extract |
| [field_transfer.md](crosschecks/field_transfer.md) | extract |
| [global_bm_audit.md](crosschecks/global_bm_audit.md) | extract |
| [height_collision.md](crosschecks/height_collision.md) | extract |
| [isogeny_exchange.md](crosschecks/isogeny_exchange.md) | extract |
| [lambda_descent.md](crosschecks/lambda_descent.md) | extract |
| [multiscale_norm.md](crosschecks/multiscale_norm.md) | extract |
| [order_of_limits.md](crosschecks/order_of_limits.md) | extract |
| [prime_values-norm-audit.md](crosschecks/prime_values-norm-audit.md) | extract |
| [rational_slicing.md](crosschecks/rational_slicing.md) | extract |
| [scalar_geometric_escape.md](crosschecks/scalar_geometric_escape.md) | extract |
| [scalar_pairing.md](crosschecks/scalar_pairing.md) | extract |
| [section_obstruction.md](crosschecks/section_obstruction.md) | extract |
| [sign_realization.md](crosschecks/sign_realization.md) | extract |
| [xu_distribution.md](crosschecks/xu_distribution.md) | extract |
| [xu_reciprocity.md](crosschecks/xu_reciprocity.md) | extract |
| [xu_tower_orbit.md](crosschecks/xu_tower_orbit.md) | extract |

## Origins and variants

The transition to varying the family occurs in the later sections of family_geometric. The other files give inputs, objections and competing proposals.

| File | Form |
| --- | --- |
| [analytic_rank_twists.md](antecedents/analytic_rank_twists.md) | math |
| [binary-stopping.md](antecedents/binary-stopping.md) | math |
| [birational-section.md](antecedents/birational-section.md) | math |
| [branch_purity.md](antecedents/branch_purity.md) | extract |
| [conductor-audit.md](antecedents/conductor-audit.md) | extract |
| [conductor_three.md](antecedents/conductor_three.md) | extract |
| [cyclic-gluing.md](antecedents/cyclic-gluing.md) | math |
| [decision-interpolation-audit.md](antecedents/decision-interpolation-audit.md) | math |
| [decision-product.md](antecedents/decision-product.md) | extract |
| [decision-profile.md](antecedents/decision-profile.md) | math |
| [decision-signed-profile.md](antecedents/decision-signed-profile.md) | math |
| [decision_without_points.md](antecedents/decision_without_points.md) | extract |
| [delayed-ideal.md](antecedents/delayed-ideal.md) | math |
| [determinant-lift.md](antecedents/determinant-lift.md) | math |
| [diagonal-head.md](antecedents/diagonal-head.md) | math |
| [double-pole.md](antecedents/double-pole.md) | math |
| [e8-affine.md](antecedents/e8-affine.md) | extract |
| [e8-initial.md](antecedents/e8-initial.md) | extract |
| [e8-monodromy.md](antecedents/e8-monodromy.md) | math |
| [e8-parity.md](antecedents/e8-parity.md) | extract |
| [e8-stop.md](antecedents/e8-stop.md) | extract |
| [e8_lattice_audit.md](antecedents/e8_lattice_audit.md) | extract |
| [enlarged-axis.md](antecedents/enlarged-axis.md) | math |
| [exceptional-chart.md](antecedents/exceptional-chart.md) | math |
| [family_geometric.md](antecedents/family_geometric.md) | math |
| [filter-test.md](antecedents/filter-test.md) | math |
| [fixed-ternary.md](antecedents/fixed-ternary.md) | math |
| [fresh-height.md](antecedents/fresh-height.md) | math |
| [ft-addendum.md](antecedents/ft-addendum.md) | math |
| [gauss-inertia.md](antecedents/gauss-inertia.md) | math |
| [gauss-moving.md](antecedents/gauss-moving.md) | math |
| [global_bm_audit.md](antecedents/global_bm_audit.md) | extract |
| [hecke-point.md](antecedents/hecke-point.md) | math |
| [height_collision.md](antecedents/height_collision.md) | extract |
| [heisenberg-connection.md](antecedents/heisenberg-connection.md) | math |
| [heisenberg-norm.md](antecedents/heisenberg-norm.md) | math |
| [kummer-ramified.md](antecedents/kummer-ramified.md) | math |
| [kummer-second.md](antecedents/kummer-second.md) | math |
| [level_nine_points-audit-2.md](antecedents/level_nine_points-audit-2.md) | math |
| [level_nine_points-audit.md](antecedents/level_nine_points-audit.md) | math |
| [linear-frobenius.md](antecedents/linear-frobenius.md) | math |
| [marked-rank.md](antecedents/marked-rank.md) | math |
| [mixed-primes.md](antecedents/mixed-primes.md) | math |
| [mixed-tower-audit.md](antecedents/mixed-tower-audit.md) | extract |
| [multiscale_norm.md](antecedents/multiscale_norm.md) | extract |
| [norm-sections.md](antecedents/norm-sections.md) | math |
| [odd-pencil.md](antecedents/odd-pencil.md) | math |
| [opposite-orientations.md](antecedents/opposite-orientations.md) | math |
| [opposite_selmer.md](antecedents/opposite_selmer.md) | extract |
| [orientation-width.md](antecedents/orientation-width.md) | math |
| [origin-chart.md](antecedents/origin-chart.md) | math |
| [overlap.md](antecedents/overlap.md) | math |
| [pencil-kernel.md](antecedents/pencil-kernel.md) | math |
| [polar-axes.md](antecedents/polar-axes.md) | math |
| [prime_values-norm-audit.md](antecedents/prime_values-norm-audit.md) | extract |
| [prime_values.md](antecedents/prime_values.md) | math |
| [profile_width_audit.md](antecedents/profile_width_audit.md) | extract |
| [quartic_centralizer.md](antecedents/quartic_centralizer.md) | extract |
| [rank_transition.md](antecedents/rank_transition.md) | extract |
| [scalar_geometric_escape.md](antecedents/scalar_geometric_escape.md) | extract |
| [scalar_h3.md](antecedents/scalar_h3.md) | extract |
| [section_obstruction.md](antecedents/section_obstruction.md) | extract |
| [terminal-three.md](antecedents/terminal-three.md) | math |
| [toric-CI.md](antecedents/toric-CI.md) | math |
| [twist_point_seed.md](antecedents/twist_point_seed.md) | extract |
| [u8-monodromy.md](antecedents/u8-monodromy.md) | math |
| [w-full.md](antecedents/w-full.md) | math |
| [wc-moments.md](antecedents/wc-moments.md) | math |
| [wreath-orbit.md](antecedents/wreath-orbit.md) | math |
| [xu_distribution.md](antecedents/xu_distribution.md) | extract |
| [xu_reciprocity.md](antecedents/xu_reciprocity.md) | extract |
| [xu_tower.md](antecedents/xu_tower.md) | math |
| [xu_tower_orbit.md](antecedents/xu_tower_orbit.md) | extract |

## Earlier descent calculations

Arithmetic tests on twists, marks, and pairings. These notes contain unresolved approaches.

| File | Form |
| --- | --- |
| [arbitrary-support.md](descent/arbitrary-support.md) | math |
| [conductor-final-audit.md](descent/conductor-final-audit.md) | math |
| [conductor-review.md](descent/conductor-review.md) | math |
| [contact-bounds.md](descent/contact-bounds.md) | math |
| [decision-without-points.md](descent/decision-without-points.md) | math |
| [field-transfer.md](descent/field-transfer.md) | math |
| [graph-conversion.md](descent/graph-conversion.md) | math |
| [inverse-twist.md](descent/inverse-twist.md) | math |
| [joint-extension.md](descent/joint-extension.md) | math |
| [opposite-selmer.md](descent/opposite-selmer.md) | math |
| [pair-global.md](descent/pair-global.md) | math |
| [paired-general.md](descent/paired-general.md) | math |
| [prime-field-control.md](descent/prime-field-control.md) | math |
| [prime-reduction.md](descent/prime-reduction.md) | math |
| [scalar-pairing.md](descent/scalar-pairing.md) | math |
| [twist-point-seed.md](descent/twist-point-seed.md) | math |
| [twist-sieve.md](descent/twist-sieve.md) | math |
| [xu-extensions-referee.md](descent/xu-extensions-referee.md) | math |
| [xu-reciprocity.md](descent/xu-reciprocity.md) | math |
| [xu-tower.md](descent/xu-tower.md) | math |

## Where other methods stopped

Terminal calculations on related strategies. The limitations concern those strategies. No termination claim in them is an input to the paper.

| File | Form |
| --- | --- |
| [arithmetic_actuator.md](alternative-endpoints/arithmetic_actuator.md) | extract |
| [automorphic_bounds.md](alternative-endpoints/automorphic_bounds.md) | extract |
| [central_pulse.md](alternative-endpoints/central_pulse.md) | extract |
| [conductor_three.md](alternative-endpoints/conductor_three.md) | extract |
| [decision_without_points.md](alternative-endpoints/decision_without_points.md) | extract |
| [delayed_detector.md](alternative-endpoints/delayed_detector.md) | extract |
| [e8-stop.md](alternative-endpoints/e8-stop.md) | extract |
| [exchange_deep.md](alternative-endpoints/exchange_deep.md) | extract |
| [exchange_nonnorm.md](alternative-endpoints/exchange_nonnorm.md) | extract |
| [exchange_split.md](alternative-endpoints/exchange_split.md) | extract |
| [field_transfer.md](alternative-endpoints/field_transfer.md) | extract |
| [folded_audit.md](alternative-endpoints/folded_audit.md) | extract |
| [global_bm_audit.md](alternative-endpoints/global_bm_audit.md) | extract |
| [lambda_descent.md](alternative-endpoints/lambda_descent.md) | extract |
| [level_nine_points-product.md](alternative-endpoints/level_nine_points-product.md) | extract |
| [level_nine_points.md](alternative-endpoints/level_nine_points.md) | extract |
| [mixed-tower-audit.md](alternative-endpoints/mixed-tower-audit.md) | extract |
| [multiscale_norm.md](alternative-endpoints/multiscale_norm.md) | extract |
| [opposite_selmer.md](alternative-endpoints/opposite_selmer.md) | extract |
| [order_of_limits.md](alternative-endpoints/order_of_limits.md) | extract |
| [profile_width_audit.md](alternative-endpoints/profile_width_audit.md) | extract |
| [quartic_centralizer.md](alternative-endpoints/quartic_centralizer.md) | extract |
| [rank_transition.md](alternative-endpoints/rank_transition.md) | extract |
| [scalar_h3.md](alternative-endpoints/scalar_h3.md) | extract |
| [scalar_pairing.md](alternative-endpoints/scalar_pairing.md) | extract |
| [sign_realization.md](alternative-endpoints/sign_realization.md) | extract |
| [slope_duality.md](alternative-endpoints/slope_duality.md) | extract |
| [twist_point_seed.md](alternative-endpoints/twist_point_seed.md) | extract |
| [twist_sieve.md](alternative-endpoints/twist_sieve.md) | extract |
| [xu_distribution.md](alternative-endpoints/xu_distribution.md) | extract |
| [xu_tower_orbit.md](alternative-endpoints/xu_tower_orbit.md) | extract |

## Earlier termination proposals

Alternative ways to control a potentially unbounded search.

| File | Form |
| --- | --- |
| [first-height.md](termination/first-height.md) | math |
| [geometric-height.md](termination/geometric-height.md) | math |
| [global-seed.md](termination/global-seed.md) | math |
| [local-uniform.md](termination/local-uniform.md) | math |
| [negative-certificates.md](termination/negative-certificates.md) | math |
| [plane-pencils.md](termination/plane-pencils.md) | math |
| [prime-elimination.md](termination/prime-elimination.md) | math |
| [scalar-all.md](termination/scalar-all.md) | math |
| [uniform-tower.md](termination/uniform-tower.md) | math |
| [universal-analytic.md](termination/universal-analytic.md) | math |

## Earlier reductions

Mathematical notes and TeX fragments from the study of special and mixed cases, including prior versions of the decision tree. The TeX fragments use earlier macro and inclusion conventions.

| File | Form |
| --- | --- |
| [E6-height.md](reductions/E6-height.md) | math |
| [E6-index.md](reductions/E6-index.md) | math |
| [affine-cubic-reduction.md](reductions/affine-cubic-reduction.md) | math |
| [affineswitch.tex](reductions/affineswitch.tex) | math |
| [alderliefste-first-pairings.md](reductions/alderliefste-first-pairings.md) | math |
| [alderliefste-mixed-example.md](reductions/alderliefste-mixed-example.md) | math |
| [alderliefste-ordered-a.md](reductions/alderliefste-ordered-a.md) | math |
| [all-cubics-diagonal.md](reductions/all-cubics-diagonal.md) | math |
| [alocal.tex](reductions/alocal.tex) | math |
| [aone.tex](reductions/aone.tex) | math |
| [basejoint.tex](reductions/basejoint.tex) | math |
| [codimension-three-hasse.md](reductions/codimension-three-hasse.md) | math |
| [cyclic-nine.md](reductions/cyclic-nine.md) | math |
| [cyclicpairs.tex](reductions/cyclicpairs.tex) | math |
| [cyclictrace.tex](reductions/cyclictrace.tex) | math |
| [fano-definite-cross-obstruction.md](reductions/fano-definite-cross-obstruction.md) | math |
| [finalpacket.tex](reductions/finalpacket.tex) | math |
| [frozensplit.tex](reductions/frozensplit.tex) | math |
| [general.tex](reductions/general.tex) | math |
| [geometry.tex](reductions/geometry.tex) | math |
| [inertiadefinite.tex](reductions/inertiadefinite.tex) | math |
| [jet-neutral.md](reductions/jet-neutral.md) | math |
| [macros.tex](reductions/macros.tex) | math |
| [mastergeo.tex](reductions/mastergeo.tex) | math |
| [masterplan.tex](reductions/masterplan.tex) | math |
| [mastersetup.tex](reductions/mastersetup.tex) | math |
| [middlefour.tex](reductions/middlefour.tex) | math |
| [middleprobe.tex](reductions/middleprobe.tex) | math |
| [normprimes.tex](reductions/normprimes.tex) | math |
| [order-27.md](reductions/order-27.md) | math |
| [partition.tex](reductions/partition.tex) | math |
| [primary.tex](reductions/primary.tex) | math |
| [prym-affine.md](reductions/prym-affine.md) | math |
| [prym-deep-pairing.md](reductions/prym-deep-pairing.md) | math |
| [scalarassembly.tex](reductions/scalarassembly.tex) | math |
| [scalaraway.tex](reductions/scalaraway.tex) | math |
| [scalarell.tex](reductions/scalarell.tex) | math |
| [scalarkummer.tex](reductions/scalarkummer.tex) | math |
| [scalarplane.tex](reductions/scalarplane.tex) | math |
| [tower.tex](reductions/tower.tex) | math |
| [uniformgluing.tex](reductions/uniformgluing.tex) | math |
| [vertex-pro3.md](reductions/vertex-pro3.md) | math |
| [vertex-slice.md](reductions/vertex-slice.md) | math |
| [vertex-special-cubics.md](reductions/vertex-special-cubics.md) | math |
| [xu-descent.tex](reductions/xu-descent.tex) | math |

## Historical programs and sample output

Mathematical experiments supplied as text. Old path and invocation instructions describe the original experiments. No assertion of the release depends on running them.

| File | Form |
| --- | --- |
| [alderliefste-mixed-check.py.txt](historical-programs/alderliefste-mixed-check.py.txt) | math |
| [analytic-output.txt](historical-programs/analytic-output.txt) | math |
| [arithmetic-output.txt](historical-programs/arithmetic-output.txt) | math |
| [ruling-localization.py.txt](historical-programs/ruling-localization.py.txt) | math |
| [u8_check.py.txt](historical-programs/u8_check.py.txt) | math |
| [verify_order_27.py.txt](historical-programs/verify_order_27.py.txt) | math |
| [verify_xu.py.txt](historical-programs/verify_xu.py.txt) | math |
