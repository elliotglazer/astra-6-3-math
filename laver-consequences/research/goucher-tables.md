# A larger diagonal in the first crossing

This is a paper deduction from [Goucher 4997b0c](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower) and [hzyhhzy d736642](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543/finite-order/lean/ProofLength). I checked the source statements and proof steps. The combined theorem has not been compiled.

Assume m = q(5) exists. Write f(t) = t·2^t, D = f^[256] (8), N = 2^D−1, I = 2^(D−2)−37. With Goucher’s Hilbert calculus, proofSize, bounded matrices and fastEpsilon convention, the witness bound holds simultaneously for all proof lengths up to

    L = max(2^257, 1 + max { fastEpsilon(i) | 0 ≤ i ≤ I }).

In particular L strictly exceeds fastEpsilon(21796) without needing a monotonicity lemma. The witness is below m. The projection refinement below gives a smaller ceiling.

## Conventions

Goucher Tables/{Finite,Actions} and Q5/Lower/AtlasLines agree with hzyhhzy LaverLowerBounds/{FiniteTable,Signature,FiniteLines}. Both use Fin(2^m), residue zero for the last row, right multiplication by 1 equal to increment modulo the size, and capped valuation v_m. The action P(x) is v_m(P∗2^x). In both, Lined(r,d,a,b) has d links, a terminal point below m and each link x→y witnessed by a row P of valuation r with P(r)=x and P(x)=y. For a formal transfer, repackage Goucher’s op and the three proof fields as the other FiniteTable at every order. Products coincide by construction, signatures by induction on m, and lines by induction on their constructors. There is no shift of indices.

## Producing the first grid

Write μ=J₇(2), θ₅=J₁₁(4), θ₆=J₁₀(4). The period premise gives m>9 and μ<θ₅<θ₆<m. In hzyhhzy, ShortAction.xi_below_theta and makeBridge give c<ρ<ξ<θ₅. The only low data needed are 1<a<b<c, a=μ, J₁₃ taking 0,1,4 to 1,4,a, g taking 0,1,a to 1,a,b and H taking 0,1,a to a,b,c.

1. Rows 1 and 3 give a root-zero line 1→2→4. Its image under J₁₃ is a root-one line 4→⋯→a of length 2. Each higher link doubles the lower line by appending its image under that link’s owner. Thus 1→⋯→a has length 2·2²=8 at root zero. Its H-image has root a and runs from b to c in 8 links.
2. Call x→y a triple if one row takes 0,1,x to 1,x,y. Start with g giving a→b. For each of the 8 higher links, its owner fixes 0 and 1 because its critical point is a>1. Append the image of the accumulated triples to get 256 triples from a to c. For each triple x→y, map the current length-t root-zero line from 1 to x by its witness. This produces a length-t root-one line x→⋯→y, so doubling along it gives f(t) links from 1 to y. We have Lined(0,D,1,c). Equivalently take line.append tail in LongLine.bridgeLine **before** mapping by K. The theorem’s final mapped tail has a different root.
3. Goucher AtlasEntrance.entrance_actor supplies U taking 0,1,θ₅ to 4,θ₅,θ₆. The image is Lined(4,D,θ₅,U(c)) with U(c)<θ₆. Start with the same single root-two link 4→θ₅ used in entrance_line. Apply Lined.multiply_tail with t=0 to delete the original link after the D doublings. This yields Lined(2,N,θ₅,U(c)). Since θ₅>μ, Grid.gridOfLine gives a GridSeed x of last index N with x(N)<θ₆.

## Spending the grid

Select indices σ(0)=0, σ(1)=1, σ(k)=k+I for k≥2. Then y=x∘σ is a GridSeed of last index N−I. Grid.select gives its grid. For j<k<N−I use interpolation at σ(j),σ(k) and σ(k)+1≤σ(k+1). This selection matters because the unshifted x(124) need not be known to exceed I.

Set J=130+3I. Then J+17=N−I exactly. GridSeed.index_le on x gives y(124)≥124+I. For every i≤I, Diagonal.idx(i+2)=130+3i≤J. Applying Hierarchy.level_lt to y trimmed at J with input i, then Cantor.level_eq, gives fastEpsilon(i)<y(J). Also 2^257≤y(259)<y(J) by GridLine.gap at 256. Thus L≤y(J), sufficient for GridCost.price16 with its non-strict length premise. This gives bill(L)≤y(J+16). GridLine.lowLine there consumes J+17 and supplies a root-zero line of length u>bill(L) ending at b≤y(J+17)<θ₆.

Exactly as in Epsilon.fundedDiagram, Growth.liftLowLine and diagramOfGrid now cover every requested n≤bill(L) and break 2≤s<n. With d=Replay.localLimit(L), V=capCost(L), the grade is d+3. The required index last(V,cutCost(d+3,18)+11)+1 is ≤bill(L)=last(V,cutCost(V,18)+11)+1. Here last(V,c)=V+1+c and cutCost(a,b)=max(a,b)+3. The fixed reflection deduction has budget 2^256+101 with another 5 for compilation, within L. Reuse bounded_reflection and boundedScript at L. Generalize the fixed-funding calls in Epsilon, Graph.prepareAt, Reduction.ProgramAt.witnessAt, FiniteReflection.boundFor, UniformBound.Fixed.bound and GenericZFDCPositive.positive. The exported q5_witness_limit alone does not imply the larger allowance.

## Optional independent ceiling improvement

Put θ₇=J₁₁(θ₅), ν=J₉(3), θ₈=J₉(4). Use Scale.scaleActor’s explicit S=J₉∗J₄, π=J₁₁∗J₂, F=S∗π, B=F∗J₈ and R=B∗J₁. Then R(ν)=B(8)<B(ν)=F(μ)<F(ν)=S(θ₅)<S(ν)=θ₈<m. Strictness follows from right to left. Growth.lineTransport gives E with E(θ₆)<θ₇<ν. The second seed w in liftLowLine has w(n)≤w(u)<E(b)≤E(θ₆). In Scale.scaleGrid, the interpolator T has T(2)<w(n), and ν<R(2). In LiftBase.liftGridOfRows the last output z(n) equals (R∗T)(ν), hence is strictly below (R∗T)(R(2))=R(T(2))<R(E(θ₆))=:M.

Project LiftData to order M using le_signature and le_act_iff. All required grid outputs are ≤z(n), both window endpoints are ≤z(0), and agreement outputs are <z(s). Run prepareAt from initialise onward at M. ProgramAt quantifies over every order, so the tail of witnessAt and Clock.witness now give a witness <M. The period hypothesis is used at m only. The published LiftData statement hides z(n)’s specific value, so retain that equality in the construction.

## Stronger alternative using every high link

This supersedes the single-grid estimate above. Retain the same ceiling and exact compilation costs. Let b₀=θ₅ and b_D=U(c)<θ₆ with Q_j owning the root-four link b_j→b_{j+1}. For A_j=Q_j∗J₁₁ the fixed points 0,1,2 of Q_j give

    A_j(0)=2,   A_j(1)=b_j,   A_j(b_j)=Q_j(θ₅)≤Q_j(b_j)=b_{j+1}.

Thus any root-zero line from 1 to z≤b_j maps to a root-two line starting at b_j>μ and ending at most at b_{j+1}<m. By gridOfLine the new seed of the same length has last point strictly below b_{j+1}. This is the only use of each Q_j.

Put P₁=⌊(D−147)/4⌋ and P_{j+1}=1+max({P_j} ∪ {fastEpsilon(i) | i≤P_j}). Since f(8)=2048 and f(2048)>4·21796+147, P₁>21796. Apply the first link to the original length-D root-zero line ending at c. This gives a seed of last index D≥4P₁+147. Maintain a seed of last index ≥4P_j+147 below b_j.

For j<D, select indices 0,1,k+P_j for k≥2 as above and set J=130+3P_j. Then J+17 is available. The same diagonal argument gives P_{j+1}≤y(J) since also P_j<y(J). GridLine.gap at J−1 yields y(J+2)≥2^y(J)≥32y(J)≥4P_{j+1}+147 by Allowance.stretch and y(J)≥130. GridLine.lowLine at J+2 needs only J+3. Its root-zero line starts at 1, ends at most at y(J+3)<b_j and has length greater than y(J+2). Apply A_j and gridOfLine to restore the invariant. After D links fund L=max(2^257,P_{D+1}) using the 16+1 points as above. This also dominates the D-fold iterate of fastEpsilon starting at any input ≤P₁, by induction using the maximum. No monotonicity property of fastEpsilon is needed. The smaller cap R(E(U(c))) works since the final low line ends strictly below b_D.

Goucher alone supplies D=16 with c=θ₅. Here U(c)=θ₆ is allowed. Use A₀ directly on the short_initial_line to obtain N=16, then gap at 13 gives x(16)≥2^x(14), but lowLine needs a spare point. Instead use gap at 12 to get x(15)≥2^x(13)≥8192. Use lowLine at 15 and A₁ to reach length greater than 8192. Start P₂=2000 since 4·2000+147=8147. The same argument then funds max(2^257,P₁₇), with 15 diagonal applications counted from P₂, entirely from Goucher's own finite-table lemmas.
