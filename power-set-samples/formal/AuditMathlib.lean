import Ordinals
import Compactness
import EdgeExistence
import MotionLists
import ArithmeticStandard
import Reserve
import EdgeThreshold
import EdgeStandard
import MotionThreshold
import Standard
import Sizes
import Domination
import Growth
import Independence
import Strictness

/-! Axiom reports for the files that use Mathlib. -/

#print axioms Samples.Ordinals.exists_chain
#print axioms Samples.zfcMinus_of_lists
#print axioms Samples.zfc_of_lists
#print axioms Samples.Existence.exists_list
#print axioms Samples.Existence.unbounded
#print axioms Samples.Edge.Passes.cert
#print axioms Samples.Edge.zfcMinus_of_lists
#print axioms Samples.Edge.zfc_of_lists
#print axioms Samples.Edge.zfc_of_full
#print axioms Samples.Edge.exists_list
#print axioms Samples.Edge.unbounded_full
#print axioms Samples.Edge.unbounded_sampled
#print axioms Samples.zfcMinus_of_motion_lists
#print axioms Samples.zfc_of_motion_lists
#print axioms Samples.Existence.exists_motion_list
#print axioms Samples.unbounded_motion
#print axioms Samples.Isometry.exists_motion
#print axioms Samples.Motions.path_iff
#print axioms Samples.Motions.Passes.oneMotion
#print axioms Samples.Motions.zfcMinus_of_lists
#print axioms Samples.Motions.zfc_of_lists
#print axioms Samples.Motions.exists_list
#print axioms Samples.Motions.unbounded
#print axioms Samples.Peano.exists_code
#print axioms Samples.Peano.exists_sparse
#print axioms Samples.isix_of_certificate
#print axioms Samples.IList.stage
#print axioms Samples.Stages.chain
#print axioms Samples.exists_translation
#print axioms Samples.ILists.omega_eq
#print axioms Samples.ILists.add_iff
#print axioms Samples.ILists.mul_iff
#print axioms Samples.ILists.omega_iff
#print axioms Samples.EventualOf.selection
#print axioms Samples.zfc_arithmetic
#print axioms Samples.zfcMinus_arithmetic
#print axioms Samples.zfc_arithmetic_eventual
#print axioms Samples.zfcMinus_arithmetic_eventual
#print axioms Samples.Existence.selection
#print axioms Samples.Uni.mem_ind
#print axioms Samples.Uni.recursion
#print axioms Samples.Uni.reflect
#print axioms Samples.Uni.exists_rows
#print axioms Samples.Om.omega_iff
#print axioms Samples.Om.d2_of_cl
#print axioms Samples.Shadow.passes
#print axioms Samples.Uni.twins
#print axioms Samples.Uni.ex_fpow
#print axioms Samples.Uni.exists_ilist
#print axioms Samples.eventual_omega
#print axioms Samples.selection_omega
#print axioms Samples.SelectionProves.zf
#print axioms Samples.selection_iff_zfc
#print axioms Samples.eventual_iff_zfc
#print axioms Samples.zf_iff_zfc
#print axioms Samples.Uni.St.plan
#print axioms Samples.eventual_omega_minus
#print axioms Samples.selection_omega_minus
#print axioms Samples.selection_iff_zfcMinus
#print axioms Samples.eventual_iff_zfcMinus
#print axioms Samples.zfMinus_iff_zfcMinus
#print axioms Samples.IList.passes_iff
#print axioms Samples.IList.Spaces.least
#print axioms Samples.Preserved.within
#print axioms Samples.Preserved.nested
#print axioms Samples.Preserved.no_twins
#print axioms Samples.Stages.edgeChain
#print axioms Samples.edgePasses_zfc_arithmetic
#print axioms Samples.edge_zfc_arithmetic
#print axioms Samples.edge_zfcMinus_arithmetic
#print axioms Samples.Shadow.edge
#print axioms Samples.edgePasses_eventual
#print axioms Samples.edge_iff_zfc
#print axioms Samples.edge_eventual_iff_zfc
#print axioms Samples.edge_sampled_iff_zfc
#print axioms Samples.edge_sampled_eventual_iff_zfc
#print axioms Samples.edge_sampled_iff_zfcMinus
#print axioms Samples.edge_sampled_eventual_iff_zfcMinus
#print axioms Samples.Edge.preserves_iff_preserved
#print axioms Samples.Edge.edgePasses_selection
#print axioms Samples.IList.SqSpaces.least
#print axioms Samples.IList.oneMotion_iff
#print axioms Samples.motion_zfc_arithmetic
#print axioms Samples.motion_zfcMinus_arithmetic
#print axioms Samples.Shadow.oneMotion
#print axioms Samples.motion_eventual
#print axioms Samples.motion_eventual_minus
#print axioms Samples.motion_iff_zfc
#print axioms Samples.motion_eventual_iff_zfc
#print axioms Samples.motion_iff_zfcMinus
#print axioms Samples.motion_eventual_iff_zfcMinus
#print axioms Samples.IList.passes_iff_choice
#print axioms Samples.IList.oneMotion_iff_choice
#print axioms Samples.motion_selection
#print axioms Samples.Choice.Tests.grow
#print axioms Samples.three_sizes
#print axioms Samples.three_sizes_motion
#print axioms Samples.five_pow
#print axioms Samples.ILists.bounded_iff
#print axioms Samples.ILists0.pairs
#print axioms Samples.exists_length
#print axioms Samples.no_bound
#print axioms Samples.zfc_sizes
#print axioms Samples.zfcMinus_sizes
#print axioms Samples.zfc_no_bound
#print axioms Samples.zfcMinus_no_bound
#print axioms Samples.motion_zfc_sizes
#print axioms Samples.motion_zfcMinus_sizes
#print axioms Samples.motion_zfc_no_bound
#print axioms Samples.motion_zfcMinus_no_bound
#print axioms Samples.edge_zfc_sizes
#print axioms Samples.edge_zfc_no_bound
#print axioms Samples.strict_of_lists
#print axioms Samples.Choice.distance
#print axioms Samples.Choice.pattern
#print axioms Samples.Choice.Passes.fast
#print axioms Samples.Choice.Passes.second
#print axioms Samples.Cert.exists_choice
#print axioms Samples.Cert.has
#print axioms Samples.bf_cert
#print axioms Samples.Existence.Seq.exists_cert
#print axioms Samples.certSentence_iff
#print axioms Samples.certSentence_true
#print axioms Samples.certSentence_not_zfc
#print axioms Samples.certSentence_not_zfcMinus
#print axioms Samples.strict_of_zfc
#print axioms Samples.Uni.Ctb.union
#print axioms Samples.Uni.exists_first
#print axioms Samples.Uni.ty_reps
#print axioms Samples.Uni.Fst.exists_rows
#print axioms Samples.Uni.Sys.plan
#print axioms Samples.Uni.Sys.chain
#print axioms Samples.Uni.Sys.cert
#print axioms Samples.exists_hasCert_zfc
#print axioms Samples.certSentence_strict
#print axioms Samples.selection_strict
#print axioms Samples.eventual_strict
#print axioms Samples.motion_strict
#print axioms Samples.edge_strict
