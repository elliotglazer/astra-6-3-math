import StrictSteps
import Transitions
import Exceptional
import CapInduction
import Diagonal
import LastByte
import SharpCount
import TwentyCheck
import Midpoint
import FourCount
import SmallPeriods
import Forcing
import RowTail
import NextBit

open Laver.Dynamics.Words
#print axioms tables_agree
#print axioms actual
#print axioms ell_prefix
#print axioms block
#print axioms small
#print axioms full
#print axioms T_mono
#print axioms replace_high
#print axioms reset_below
#print axioms no_pair
#print axioms avoid_step
#print axioms avoid_bound
#print axioms after_hit
#print axioms stop_count
#print axioms passing_to_square
#print axioms geometric
#print axioms proposition8
#print axioms one_jump

#print axioms Gamma11.shifted_action_bound
#print axioms Gamma11.guarded_shift_multiplication
#print axioms Gamma11.shifted_period_bound
#print axioms Gamma11.double_width_bridges
#print axioms action_agree
#print axioms scaling
#print axioms double_gap
#print axioms reverse_mixed
#print axioms project_bound
#print axioms lemma6
#print axioms square_estimates
#print axioms square_recurrence
#print axioms jump_count

open Laver.Dynamics.Cert
#print axioms Data.correct
#print axioms byte_period
#print axioms bound16_ok
#print axioms aligned16_ok
#print axioms small_valid
#print axioms wide_valid
#print axioms byteLength_eq
#print axioms read_wide
#print axioms byteTest_iff
#print axioms bad_byte
#print axioms bad_sixteen
#print axioms bad_256
#print axioms coarse_recurrence
#print axioms decay_step
#print axioms dyadic_decay
#print axioms lemma9

#print axioms square_tail
#print axioms avoid_decay
#print axioms finite_tail
#print axioms moves_count
#print axioms row_tail
#print axioms row_tail_256

open Laver.Dynamics
#print axioms low_actions
#print axioms fourth_of_next_bit
#print axioms row_kernel
#print axioms fibers_zero
#print axioms Fibers.step
#print axioms Fibers.size
#print axioms sizes_of_next_bit
#print axioms g23

#print axioms four_bytes
#print axioms four_count
#print axioms small_periods
#print axioms forcing_count
#print axioms scaled_period
#print axioms positive_count

#print axioms run_action
#print axioms midpoint_action
#print axioms low_lift_iff
#print axioms doubled_midpoint
#print axioms doubled_row

#print axioms insertion_first
#print axioms insertion_endpoint
#print axioms insertion_rank
#print axioms insertion_cut
#print axioms insertion_action
#print axioms insertion_comp
#print axioms insertion_block
#print axioms row_tail_fine
#print axioms byte_le_two
#print axioms byte_gt_four
#print axioms two_bytes
#print axioms two_bytes_lower
#print axioms two_above_four
#print axioms two_above_eight
#print axioms five_steps
#print axioms Laver.Dynamics.Cert.Prefix.correct
#print axioms Laver.Dynamics.Cert.Twenty.valid
#print axioms last_byte
#print axioms upper32
#print axioms sharp_count
#print axioms exact_four
#print axioms sharp_rows

#print axioms Laver.Dynamics.Diagonal.zero
#print axioms Laver.Dynamics.Diagonal.single
#print axioms Laver.Dynamics.Diagonal.step
#print axioms Laver.Dynamics.Diagonal.persist
#print axioms Laver.Dynamics.Diagonal.grow
#print axioms Laver.Dynamics.Diagonal.descend
#print axioms Laver.Dynamics.Diagonal.descending
#print axioms Laver.Dynamics.Diagonal.before
#print axioms Laver.Dynamics.Diagonal.wide_scale
#print axioms Laver.Dynamics.Diagonal.wide_repeat
#print axioms Laver.Dynamics.Diagonal.aligned_prefix
#print axioms Laver.Dynamics.Diagonal.old_rank
#print axioms Laver.Dynamics.Diagonal.small_survives
#print axioms Laver.Dynamics.Diagonal.preserved
#print axioms Laver.Dynamics.Diagonal.half_entry
#print axioms Laver.Dynamics.Diagonal.f19
#print axioms Laver.Dynamics.Diagonal.cap_eq
#print axioms Laver.Dynamics.Diagonal.g23_of_carries
#print axioms Laver.Dynamics.Diagonal.skip_period
#print axioms Laver.Dynamics.Diagonal.low_fill
#print axioms Laver.Dynamics.Diagonal.low_step
#print axioms Laver.Dynamics.Diagonal.comp_lift
#print axioms Laver.Dynamics.Diagonal.transfer_bound
#print axioms Laver.Dynamics.Diagonal.outer
#print axioms Laver.Dynamics.Diagonal.insert_bound
#print axioms Laver.Dynamics.Diagonal.inner
#print axioms Laver.Dynamics.Diagonal.short_zero
#print axioms Laver.Dynamics.Diagonal.old_fill
#print axioms Laver.Dynamics.Diagonal.old_comp
#print axioms Laver.Dynamics.Diagonal.at_least
#print axioms Laver.Dynamics.Diagonal.extend
#print axioms Laver.Dynamics.Diagonal.forget
#print axioms Laver.Dynamics.Diagonal.inner_steps
#print axioms Laver.Dynamics.Diagonal.prepare
#print axioms Laver.Dynamics.Diagonal.Fill.entries
#print axioms Laver.Dynamics.Diagonal.Fill.compose
#print axioms Laver.Dynamics.Diagonal.Fill.reach
#print axioms Laver.Dynamics.Diagonal.lift_prefix
#print axioms Laver.Dynamics.Diagonal.alternatives
#print axioms Laver.Dynamics.Diagonal.actions
#print axioms Laver.Dynamics.Diagonal.transport
#print axioms Laver.Dynamics.Diagonal.carries
#print axioms Laver.Dynamics.Diagonal.diagonal_and_drops

#print axioms Laver.Dynamics.Diagonal.low
#print axioms Laver.Dynamics.Diagonal.high
#print axioms Laver.Dynamics.Diagonal.ones
#print axioms Laver.Dynamics.Diagonal.preserve_block
#print axioms Laver.Dynamics.Diagonal.First.short
#print axioms Laver.Dynamics.Diagonal.alternatives_of_zero
#print axioms Laver.Dynamics.Diagonal.carries_of_zero
#print axioms Laver.Dynamics.Diagonal.finish_diagonal
#print axioms Laver.Dynamics.Diagonal.next_half
#print axioms Laver.Dynamics.Diagonal.complete_block
#print axioms Laver.Dynamics.Diagonal.Short.project_to
#print axioms Laver.Dynamics.Diagonal.first_digit
#print axioms Laver.Dynamics.Diagonal.block_period
#print axioms Laver.Dynamics.Diagonal.base_steps
#print axioms Laver.Dynamics.Diagonal.Higher.second
#print axioms Laver.Dynamics.Diagonal.grow_block
#print axioms Laver.Dynamics.Diagonal.at_block
#print axioms Laver.Dynamics.Diagonal.old_of_transitions
#print axioms Laver.Dynamics.Diagonal.from_transitions
#print axioms Laver.Dynamics.Diagonal.Old.embeds
#print axioms Laver.Dynamics.Diagonal.diagonal_256

#print axioms Laver.Dynamics.Diagonal.low_fill_at
#print axioms Laver.Dynamics.Diagonal.mixed_cap
#print axioms Laver.Dynamics.Diagonal.cube_amp
#print axioms Laver.Dynamics.Diagonal.cube_guard
#print axioms Laver.Dynamics.Diagonal.dyad_cut
#print axioms Laver.Dynamics.Diagonal.dyad_cross
#print axioms Laver.Dynamics.Diagonal.dyad_full
#print axioms Laver.Dynamics.Diagonal.cube_jump
#print axioms Laver.Dynamics.Diagonal.cube_cut
#print axioms Laver.Dynamics.Diagonal.cube_prefix
#print axioms Laver.Dynamics.Diagonal.cube_terminal
#print axioms Laver.Dynamics.Diagonal.cube_repeat
#print axioms Laver.Dynamics.Diagonal.repeat_split
#print axioms Laver.Dynamics.Diagonal.cube_digits
#print axioms Laver.Dynamics.Diagonal.cube_full
#print axioms Laver.Dynamics.Diagonal.wide_square
#print axioms Laver.Dynamics.Diagonal.wide_precision
#print axioms Laver.Dynamics.Diagonal.penultimate
#print axioms Laver.Dynamics.Diagonal.exceptional_columns
#print axioms Laver.Dynamics.Diagonal.exceptional_step
#print axioms Laver.Dynamics.Diagonal.top_slack
#print axioms Laver.Dynamics.Diagonal.Regular.higher
#print axioms Laver.Dynamics.Diagonal.diagonal_of_regular
#print axioms Laver.Dynamics.Diagonal.wide_embedding

#print axioms Laver.Dynamics.valuation_run
#print axioms Laver.Dynamics.Diagonal.repeat_comp
#print axioms Laver.Dynamics.Diagonal.repeat_trim
#print axioms Laver.Dynamics.Diagonal.exact_period
#print axioms Laver.Dynamics.Diagonal.cube_at
#print axioms Laver.Dynamics.Diagonal.cube_period
#print axioms Laver.Dynamics.Diagonal.cube_scale
#print axioms Laver.Dynamics.Diagonal.repeat_action
#print axioms Laver.Dynamics.Diagonal.repeat_slack
#print axioms Laver.Dynamics.Diagonal.repeat_strict
#print axioms Laver.Dynamics.Diagonal.repeat_range
#print axioms Laver.Dynamics.Diagonal.repeat_exception
#print axioms Laver.Dynamics.Diagonal.pure_ready
#print axioms Laver.Dynamics.Diagonal.short_two
#print axioms Laver.Dynamics.Diagonal.dyad_double
#print axioms Laver.Dynamics.Diagonal.dyad_iterate
#print axioms Laver.Dynamics.Diagonal.short_square
#print axioms Laver.Dynamics.Diagonal.shift_ready
#print axioms Laver.Dynamics.Diagonal.shifted_hit
#print axioms Laver.Dynamics.Diagonal.shifted_fill
#print axioms Laver.Dynamics.Diagonal.mixed_cases
#print axioms Laver.Dynamics.Diagonal.short_ready
#print axioms Laver.Dynamics.Diagonal.CasesAt.at_double
#print axioms Laver.Dynamics.Diagonal.shift_period
#print axioms Laver.Dynamics.Diagonal.Short.all_cases
#print axioms Laver.Dynamics.Diagonal.CasesAt.rank
#print axioms Laver.Dynamics.Diagonal.f17
#print axioms Laver.Dynamics.Diagonal.Short.regular
#print axioms Laver.Dynamics.Diagonal.diagonal_of_short

#print axioms Gamma11.exponential_growth
#print axioms Laver.Dynamics.Diagonal.thirteen_hits
#print axioms Laver.Dynamics.Diagonal.long_jump
#print axioms Laver.Dynamics.Diagonal.long_rank
#print axioms Laver.Dynamics.Diagonal.last_digits
#print axioms Laver.Dynamics.Diagonal.last_shift
#print axioms Laver.Dynamics.Diagonal.last_pure
#print axioms Laver.Dynamics.Diagonal.last_shift_period
#print axioms Laver.Dynamics.Diagonal.last_prefix
#print axioms Laver.Dynamics.Diagonal.last_interval_rank
#print axioms Laver.Dynamics.Diagonal.last_interval_fill
#print axioms Laver.Dynamics.Diagonal.last_interval_strict
#print axioms Laver.Dynamics.Diagonal.thirteen_of_carries
#print axioms Laver.Dynamics.Diagonal.last_rows
#print axioms Laver.Dynamics.Diagonal.final_fill
#print axioms Laver.Dynamics.Diagonal.last_product
#print axioms Laver.Dynamics.Diagonal.last_offset
#print axioms Laver.Dynamics.Diagonal.last_mixed
#print axioms Laver.Dynamics.Diagonal.DigitInputs.short
#print axioms Laver.Dynamics.Diagonal.f16
#print axioms Laver.Dynamics.Diagonal.diagonal_of_digits

#print axioms Laver.Dynamics.Diagonal.four_carries
#print axioms Laver.Dynamics.jump_witness
#print axioms Laver.Dynamics.jump_fourteen
#print axioms Laver.Dynamics.jump_edge
#print axioms Laver.Dynamics.Cert.GuardRows.valid
#print axioms Laver.Dynamics.Cert.GuardRows.node
#print axioms Laver.Dynamics.Cert.GuardRows.guards
#print axioms Laver.Dynamics.Diagonal.thirteen_product
#print axioms Laver.Dynamics.Diagonal.rank_256
#print axioms Laver.Dynamics.Diagonal.jump_256
#print axioms Laver.Dynamics.Diagonal.offset_16
#print axioms Laver.Dynamics.Diagonal.small_product
#print axioms Laver.Dynamics.Diagonal.rank_thirteen
