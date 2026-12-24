import Consequences

#print axioms Consequences.Lines.doubling
#print axioms Consequences.Lines.amplify
#print axioms Consequences.Lines.iterated
#print axioms Consequences.period_transfer
#print axioms Consequences.sandwich

#print axioms Consequences.Graph.Minor.trans
#print axioms Consequences.Graph.Minor.order_le
#print axioms Consequences.Graph.reflect_pad
#print axioms Consequences.longest_exists
#print axioms Consequences.worst_exists
#print axioms Consequences.graph_sandwich
#print axioms Consequences.theorem20
#print axioms Consequences.compose_gaps
#print axioms Consequences.run_lower
#print axioms Consequences.block_growth
#print axioms Consequences.corollary21

#print axioms Consequences.Rows.rules
#print axioms Consequences.Rows.four
#print axioms Consequences.Rows.Orbit.scales
#print axioms Consequences.Rows.Orbit.scaled_line
#print axioms Consequences.Rows.proposition6
#print axioms Consequences.Rows.Edge.trans
#print axioms Consequences.Rows.height_to_length
#print axioms Consequences.Rows.Chain.usable
#print axioms Consequences.Budget.tower_index
#print axioms Consequences.Budget.slack
#print axioms Consequences.Budget.budget
#print axioms Consequences.Budget.game_chain
#print axioms Consequences.Game.Interpretation.play
#print axioms Consequences.Game.adaptive

#print axioms Consequences.Rows.Extra.room
#print axioms Consequences.Rows.Supplement.transport
#print axioms Consequences.Rows.Insertion.rebuild
#print axioms Consequences.Rows.Insertion.Stage.update
#print axioms Consequences.Rows.Insertion.insertion
#print axioms Consequences.Rows.project_edge
#print axioms Consequences.Rows.projected
#print axioms Consequences.Rows.adaptive_of_rows
#print axioms Consequences.Game.Conditional.adaptive
#print axioms Consequences.Game.common_interval
#print axioms Consequences.Game.Conditional.costs_exist
#print axioms Consequences.Game.Conditional.forces
#print axioms Consequences.Game.Conditional.theorem12
#print axioms Consequences.Hindman.gapColor
#print axioms Consequences.Hindman.collisions
#print axioms Consequences.Hindman.finiteInterval
#print axioms Consequences.Hindman.finiteReduction
#print axioms Consequences.Hindman.corollary17
#print axioms Consequences.Joint.joint
#print axioms Consequences.Joint.theorem22
#print axioms Consequences.Budget.scale_exists
#print axioms Consequences.Budget.schedule_cost
#print axioms Consequences.Joint.dominates
#print axioms Consequences.Joint.simultaneous
#print axioms Consequences.Joint.level_iff
#print axioms Consequences.Hindman.of_win
#print axioms Consequences.Hindman.diagonal_of_win
#print axioms Consequences.Hindman.period_of_games
#print axioms Consequences.Minimal.parts
#print axioms Consequences.Minimal.words
#print axioms Consequences.Forest.kruskal
#print axioms Consequences.Forest.firstEmpty
#print axioms Consequences.Forest.spec
#print axioms Consequences.Forest.Result.maximal
#print axioms Consequences.Forest.lower
#print axioms Consequences.Hindman.bareFinite
#print axioms Consequences.TreeColor.Program.correct
#print axioms Consequences.TreeColor.Program.total
#print axioms Consequences.TreeColor.theoremA_threshold
#print axioms Consequences.TreeColor.theoremA_period
#print axioms Consequences.TreeColor.theoremA_color
#print axioms Consequences.TreeColor.scale_low
#print axioms Consequences.TreeColor.K_spec
#print axioms Consequences.TreeColor.logStar_spec
#print axioms Consequences.TreeColor.K_logStar
#print axioms Consequences.TreeColor.K_five
#print axioms Consequences.TreeColor.request
#print axioms Consequences.TreeColor.iterate
#print axioms Consequences.TreeColor.theoremC
#print axioms Consequences.TreeColor.K_diagonal

#print axioms Consequences.FiniteTests.covers
#print axioms Consequences.FiniteTests.mem_subsets
#print axioms Consequences.Forest.mem_vertices
#print axioms Consequences.Forest.embeddingTest_spec
#print axioms Consequences.Forest.levelTest_spec
#print axioms Consequences.Hindman.intervalTest_spec
#print axioms Consequences.SearchTrace.pack_iff
#print axioms Consequences.SearchTrace.check_iff
#print axioms Consequences.SearchTrace.code_bounds
#print axioms Consequences.SearchTrace.run_ok
#print axioms Consequences.TreeColor.first_tree
#print axioms Consequences.TreeColor.first_colors
#print axioms Consequences.TreeColor.verify_iff
#print axioms Consequences.TreeColor.accepted_iff
#print axioms Consequences.TreeColor.unique
#print axioms Consequences.TreeColor.computeTree_spec
#print axioms Consequences.TreeColor.computeColors_spec
#print axioms Consequences.TreeColor.request_trace
#print axioms Consequences.TreeColor.iterate_trace
#print axioms Consequences.TreeColor.theoremC_checked

#print axioms Consequences.ColorRounds.threshold
#print axioms Consequences.ColorRounds.period
#print axioms Consequences.ColorRounds.period17
#print axioms Consequences.ColorRounds.execute_spec
#print axioms Consequences.ColorRounds.covers
#print axioms Consequences.ColorRounds.growing

-- Executable smoke tests only. The theorems above are independent of these runs.
open Consequences.TreeColor Consequences.Forest Consequences.Hindman
#guard computeTree 0 == (0,7)
#guard computeTree 1 == (1,68)
#guard computeTree 2 == (3,19642)
#guard verify .tree 2 3 19642
#guard !verify .tree 2 3 19643
#guard !verify .tree 2 3 9642
#guard verify .colors 0 0 7
#guard verify .colors 1 1 68
#guard !verify .colors 1 0 7
#guard !verify .colors 1 2 994
#guard !verify .colors 1 2 1002
#guard !(intervalTest 1 2 2)
#guard intervalTest 1 2 3
