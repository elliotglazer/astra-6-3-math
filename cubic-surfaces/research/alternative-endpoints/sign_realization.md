> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3757–3806*

## 62. The unselected old branch places and a single forced small-line excess

### 62.1. A split-label tangent outside the prescribed finite set

After the original A and its controls are fixed there are only finitely many further bad places. Enlarge the set for the auxiliary construction to include these, before §60. Use the ordinary avoidance and collision description of §2. At unramified places and at isolated line contacts take B good with split branches. For a line contact there is a simple fixed label, so if the old label sign becomes trivial over the local K the remaining two labels split. The argument of §58.2 works also with unramified old surface permutations since only the inertia kernel and surjectivity on coinvariants were used. If the contact valuation is divisible by three the coefficient is unramified.

At an ordinary tangent with nontrivial local sign on K the line has zero cohomology away from three. Suppose therefore that the labels split locally over K, since the third label is already fixed. When the original inertia there is trivial B can again be good. Otherwise the integral old A lattice decomposes into its one moving line and unramified orthogonal complement, with primitive cubic action on the moving line, by [e8-initial §1](../antecedents/e8-initial.md) and [e8-monodromy](../antecedents/e8-monodromy.md). This decomposition is stable over the lower local field by normality of inertia, and the line reduces to \(k d_0\).

Choose the three tails of B to match the scalar first letter of that moving line over K. This is possible even if the two labels separate only after a quadratic extension. Indeed that letter is additive over the local K and transforms by the cyclotomic sign over the lower field by semilinearity of the moving line. The same holds for the fixed j-zero reference character on this kernel. Their difference therefore comes from the lower field by prime-to-three restriction and Kummer theory. The twisting formula of §44.2 and the freedom of §61.2 realize it. Here the old sign twist of B is trivial after restriction to the local K.

It suffices to check the product limit for B, keeping A fixed, then apply local constancy. The paired-letter argument of §61.1 again forces the first two elliptic permutation letters to agree with the chosen moving letter. The two permutation factors are isomorphic over the local K, and the same cross-entry adjustment separates the modified **lattice** on the five moving lines. Here one only needs the lattice decomposition since the place is away from three.

The five scalar characters on that summand agree modulo \(\lambda^3\). Indeed their first letters agree and the ratio of any two characters has norm one, because their multipliers coincide. A norm-one unit congruent to one modulo \(\lambda^2\) is one modulo \(\lambda^3\) by expanding the norm. Thus on the original five lines every element is a common scalar congruent to one modulo \(\lambda\), up to a matrix divisible by \(\lambda^3\). It follows from
\[
              \lambda L\subset L'\subset\lambda^{-1}L
\]
that the modified first module of that summand is trivial. On the inertia generator the five scalars are the same primitive cube root, since the first letter distinguishes those roots. Take a vector \(\tilde w\) of the modified summand whose first image projects nontrivially on the sign line. Then \(\lambda^{-1}\tilde w\bmod L'\) gives a rational local torsion point. Its division by \(\lambda\) has inertia reading
\[
              \frac{g-1}{\lambda}\tilde w\bmod\lambda L',
\]
projecting nontrivially onto the sign line. Hence \(\mathcal F_{\rm out}\) has dimension one, as required. This proof needs no assertion that the actual elliptic specializations have identical unramified Tate characters.

### 62.2. Using the nonsplit tests

Take the initial lower field F and \(K=F(\mu_3)\) as in §45, with the full independent label group over K. This is prior to any optional external quadratic enlargement. Use §61 at the original finite exceptional places, including those over three. At the original order-six inert markers keep the sign of the ramified transposition nontrivial over K. At auxiliary old lines and the two within-triple B collision lists use §58.2. Keep an ordinary compensated T collision and the independent B-only cross collision Q tests for the inertia computations, but choose the old label transposition Frobenius there over K as in §52.4. For T this means the unramified nonsquare leading discriminant unit after contact valuation two. The inertias and their independent conjugate letters are unchanged. The local conditions used to prove §§49–50 require only the effect of restriction to inertia. In particular the three moving permutation coordinates at Q can be checked after the unramified quadratic splitting of the labels. The line has zero local cohomology at all these negative-sign places.

The separation tests for \(\mathcal D/k\delta\) likewise use the transposition Frobenius of §52.4. For each such test the projected unramified class in the permutation module has nonzero reading in its coinvariants. It cannot be Kummer there since the three permutation coordinates have primitive cubic inertia. Here \(\delta(g)=gE_1-E_1\) denotes the label inflation, independently of any auxiliary involution notation.

There remains the single test to exclude \(\delta\) itself. For this test use a large place of F inert in K, with label Frobenius a three-cycle, and A good. These simultaneous prescriptions on the lower Frobenius are possible by independence of the label group over K. The Frobenius over K still has nontrivial three-cycle action. Impose a single B cross collision with split branch data at this prime, as in §60.1.

Now \(l(\delta)r\) has nonzero unramified projection onto the B moving line, so cannot be Kummer. This proves the last separation without a second conjugate test. The local W Euler contribution of §52.1 for \(L_s\) is exactly one at this **single** place of K. Indeed \(N_Q\) on D is injective and the unramified first condition projects to zero by saturation, without any hypothesis on residual Frobenius acting trivially on the labels. The line is locally trivial since a three-cycle has positive sign.

Choose the rest of the auxiliary family by §60 and treat all the old unselected places as in §62.1. The local equality at all other places, and the complex and degree cancellation of §52.1, now give the exact formula
\[
                    \dim S_{\rm in}(L_s)
                    -\dim S_{\rm out}(L_s^\ast)=1.            \tag{SR117}
\]
The global line kernel still has dimension one, by the proof of §52.1 using the changes of §59. Its generator is the connecting cocycle from \(D^\ast/L_s\), a nonzero multiple of \(l(\delta)\) on K. It belongs to \(S_{\rm in}\) since its image in W is zero. It is independent from \(S_{\rm out}\) since its reading at the last test is nonzero. In particular, identifying the lines by Z,
\[
                 S_{\rm in}= k\,l(\delta)\ \oplus\ S_{\rm out}.
                                                               \tag{SR118}
\]
There are **no forced extra first classes in W** from the excess in (SR117). The possibility of a nonzero common \(S_{\rm out}\) still has to be addressed.

### 62.3. Stability qualifications

One can add an independent quadratic sign after the choices just made by keeping all the finitely many old sensitive places split in that quadratic, except for the last separation test where it is totally ramified. This uses simultaneous square classes by approximation and an additional ramification prime for disjointness. Above the last test there is then still just one place, with the same residue degree over the original K and with a primitive cubic inertia generator. The preceding calculation applies. More generally it is enough to keep the sensitive places split and the last test single, of ramification and residue degrees prime to three. This statement only requires (SR101) for the original marking and its persistence by restriction of the terminal class; it does not assert (SR101) anew for every extended field. Further residual-split good pure conditions preserve (SR117) and (SR118), since both line conditions there become the same pure line.

If a later specialization by a divisor in \(|N o|\) as in §44.1 has a smooth local rational base point o and permits free local choice near \(N o\), there is a single totally ramified local point of degree N available at the distinguished test. Indeed take the section with divisor \(N o\), add a uniformizer times a section nonvanishing there, and use the local parameter at o. In a model with that disc and a trivialization, Weierstrass preparation gives an Eisenstein polynomial of degree N. For a general local analytic trivialization one may first shrink and rescale the disc, then choose the coefficient with valuation \(N m+1\) for the corresponding rescaling exponent m. This is an open condition and imposes no divisibility by three on N. Other prescribed local conditions in a particular specialization require their own compatibility.


---

*Original lines 3887–3895*

## 64. Why a different small-line repair in the auxiliary gluing would not substitute for FG63

Return **only in this section** to the modified module W of §§49 or 59. The equality (SR118) does not give the submodule inequalities of [arithmetic_actuator §29](arithmetic_actuator.md). Consider the whole bottom \(D^\ast\subset W\) over K. At each split old contact \(R_{\ell i}\) with B good and labels locally split, the ordinary preimage on \(D^\ast\) has dimension
\[
                        \dim (D^\ast)^{G_v}+1 .
\]
Indeed the inertia image is exactly \(k l_i\), since \((g-1)W\cap D^\ast=k l_i\) by the rank-two calculation in §50.1. A \(D^\ast\)-valued cocycle mapping into the ordinary condition must have its inertia in this line by saturation. Conversely such a reading is allowed because the ordinary condition on W is the entire unramified one, so a W-coboundary matching the inertia suffices. The unramified readings are arbitrary. The line is a genuine independent ramified parameter, since local labels are trivial and K contains the cube roots of unity.

The local Wiles index for this bottom therefore **increases** by one at each such old contact. At other places away from three where \(D^\ast\) is unramified and the entire unramified W condition is allowed the index is nonnegative by inclusion of unramified classes. At a split good full pure switch its index is zero. This explains why adding more of the usual old line contacts alone is unsuitable for obtaining a strict deficit on every proper submodule. The small-line calculation does not see the other bottom direction, because \(l_i(H)=1\), whereas \(l(H)=0\). This limitation applies only to the proposed auxiliary route.
