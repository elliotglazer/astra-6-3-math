# Projection audit of the Goucher grid

Checked the sources at apgoucher/q5_bounds commit 4997b0cf25f2ae8cf2633c07cab80b379aacd09c. The cap is valid by a paper strengthening of the upstream proof. It is not the statement of the exported theorem.

Fix m with 32 ≤ period m 1 and use the family A = tables throughout. Write ax for act A m a x. All actor definitions below use the original order m, even when later projecting. All files except Tables/Actions.lean are in Q5/Lower.

1. In Scale.scaleActor take the explicit R = B∗1, B = F∗8, F = S∗π, π = 11∗2. Let μ = 7(2), ν = 9(3). AtlasConstants and Atlas give 8 < μ < θ₅ = 11(4) < θ₆ < θ₇ < ν < θ₈ < m. The source proves πμ = θ₅, Sμ = ν, Sν = θ₈, F4 = ν, B3 = ν, 8(4) = μ, 1(3) = 8. By application,

       Rν = B8 < Bν = Fμ < Fν = Sθ₅ < Sν = θ₈ < m.

   Read the strict inequalities right to left. Each uses act_strict_below_cap with the larger image already strictly below m. Scale also proves ν < R2. Hence C = Rν is a fixed cap independent of the requested break and length. Use the displayed actors or strengthen scaleActor to retain these identities. Its exported existential by itself forgets the intermediate inequalities.

2. Epsilon.fundedDiagram uses Growth.liftLowLine, yielding a seed y of length u with y u < ν. Growth.diagramOfGrid trims to n ≤ u, so y n ≤ y u < ν. Scale.scaleGrid uses interpolation at s−1,n−1, legitimate for 2 ≤ s < n. Thus I2 < y n and H = R∗I. In LiftBase.liftGridOfRows the output grid is z i = Z(t i) with t n = H2 and Z(H2) = Hν by zlast. Therefore

       z n = Hν < H(R2) = R(I2) < Rν = C.

   The final strict inequality uses I2 < ν and C < m. The first uses ν < R2 and H(R2) < m, already obtained by application. There is even a uniform cap R(ν−2), since I2 ≤ ν−2 and z n < R(I2). For this refinement preserve the strict seed bound lost in the signature of scaleGrid. The endpoint identity is existentially hidden by LiftData. Carry the endpoint through liftGridOfRows, Lift.liftGrid, scaleGrid, diagramOfGrid and fundedDiagram or build the projected witness inside the construction.

3. For z n < c ≤ m, projection preserves every required assertion. For each t ≤ c, Tables/Actions.le_signature and le_act_iff give the equivalences between t ≤ signature at c and m, and between t ≤ act at c and m, using the very same natural actor and input. Thus the small values are min(c,original), by the two upper bounds signature_le and act_le. No compatibility of multiplication of lifted actors needs to be assumed anew. GridBase.Grid.four uses only signatures and outputs among z i for i ≤ n, all ≤ z n by mono. The rest of LiftBase.LiftData uses signature J = 0, signature G = z 0, and

       0 < w < q < r < Jq < Jr = z 0,   J0 = q,   Jw = r,
       J(z i) = G(z i) < z s  for i < s.

   All displayed outputs lie strictly below c since s < n. Unchanged indices, signatures and point equations give LiftData A c n s. In particular this projects an existential witness and its finite equations, not the construction, threshold or auxiliary congruences.

4. Graph.prepareAt after fundedDiagram needs only this LiftData with n = last V (d+11)+1 and s = rank+2 (wide and last ensure s < n), then initialise, funds.install and publish. Rebuild Ready at c. Reduction.ProgramAt quantifies over every table order, so the tail of ProgramAt.witnessAt applies Clock.witness at c with that Ready, keeping rank, child, grade, code and translated formula unchanged. No period assumption at c is used in either tail. FiniteReflection.FiniteTest.boundFor calls firstTable only at the last witnessAt application. Replace that step, preserving cost_up_to and all earlier proof and program bounds. This yields a witness strictly below C for every covered request, using one common C. In fact the smaller uniform cap above also works.

The strengthened witness bound implies the nonempty set of least witnesses has maximum below C by the upper bound C−1. C is positive by the chain or by Rν ≥ ν. For m=q(5), C ≤ m−5 by the four displayed strict inequalities after C with θ₈ < upper < m from higherData splitting the last one, and R(ν−2) ≤ C−2 by strict increase. In particular slack to q(5)−1 needs no padding of the arithmetic witness.
