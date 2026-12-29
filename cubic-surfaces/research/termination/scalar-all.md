> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Simultaneous ordered scalar divisions and a common twist

Termination note. The statements below are uniform in the input surface. They give a restriction on the proposed method and exact tests after choosing a twist. They do not establish termination for arbitrary smooth cubic surfaces over Q.

## 1. Simultaneous cup products

Work over a number field k. Use inhomogeneous cochains over F₃ and write L = μ₃, τ ∈ Z¹(k,L) for the common twist letter. Let M_i be finite Galois modules, δ_i ∈ Z¹(k,M_i), and suppose the ordered divisions give global second letters
$$
  dD_i=-\tau\cup\delta_i,\qquad D_i\in C^1(k,L\otimes M_i).
$$
These are actual inputs. Vanishing of the cup classes by itself supplies cochains without prescribing the local point cosets. For any test with μ_i ∈ Z¹(k,M_i^∨) and scalar z satisfying
$$
 dz=\sum_i\langle\mu_i\cup\delta_i\rangle,
$$
put p_i(g)=μ_i(g)⊗τ(g), with the factors contracted in the indicated order. Then
$$
 C=\sum_i\langle\mu_i\cup D_i+p_i\cup\delta_i\rangle-\tau\cup z
 \quad\text{is a global }L\text{-valued 2-cocycle}.                 \tag{1}
$$
Indeed dp_i=−μ_i∪τ−τ∪μ_i with tensor factors reordered. The two types of triple terms cancel separately. This works with nontrivial modular actions, without projecting to isotypic summands.

At a place with δ_i locally trivial choose a_i with δ_i+da_i=0. Replacing
$$
 (\delta_i,D_i,z)\longmapsto
 (\delta_i+da_i,D_i+\tau\cup a_i,z-\langle\mu_i\cup a_i\rangle)
$$
changes C by −d⟨p_i∪a_i⟩. Primes below are evaluated after these simultaneous changes, denoted by primes on cochains. Let S include old bad places, places over three and all fixed ramification. Let T include **every** further place at which the displayed cochains can ramify, with all δ_i locally trivial there. Outside S∪T unramified terms have zero invariant. Global reciprocity gives
$$
 \sum_{v\in T}\operatorname{inv}_v
 \left(\tau\cup z'_v-\sum_i\langle\mu_i\cup D'_{i,v}\rangle\right)
 =\sum_{v\in S}\operatorname{inv}_v C_v.                          \tag{2}
$$
At T the primed cochains are cocycles. If the μ_i annihilate the corresponding local second-letter classes there, the aggregate primitive reading is fixed by the old data. This includes the case of locally zero μ_i. For a single new place its reading is fixed. With multiple places the sum, rather than the individual entries, is fixed. If local annihilation fails, the correction in (2) must be retained. Any extra ramification lacking trivial first classes must be evaluated by (1) itself.

This is the constraint on combining ordered-point constructions with commutator switches. It holds simultaneously for a whole vector space of tests. A commutator calculation with full rank on a finite Galois quotient need not realize arbitrary aggregate readings through values of one ordered-point family with fixed local divisions. Equation (2) also gives a positive criterion. If the desired readings equal the forced sum, that entire set of tests is settled for every allowed support satisfying the annihilation conditions.

## 2. The residual middle problem

In the notation of paper/aone.tex, take the three first letters β, α, y and second letters D_β, Y, Z, with the same τ throughout. If the β division is supplied as well, subtract the closed ordered scalar expression
$$
 z\cup\tau+\mu\cup(D_\beta-(\tau\beta))
       +a\cup(Y-(\tau\alpha))+b'\cup(Z-(\tau y))
$$
from the gauge in that paper. Parentheses denote pointwise products. Its closedness follows by differentiating the three corrected letters, exactly as in (1) with reversed cup order. The difference is **exactly**
$$
                  \Theta+\mu\cup(m-D_\beta).
$$
Thus the scalar gauges cannot independently set a second copy of the same aggregate reading. One needs dκ=C₀ and m=D_β+κ+x with x a global cocycle. Here C₀=−ρ∪β+b∪α+α∪y. The class of C₀ must vanish in the stipulated global cochain problem. If κ exists, the remaining prescribed local cosets are
$$
             h_v=[m_v-D_{\beta,v}-\kappa_v]\bmod E_{0,v}.
$$
The brackets require local solutions of the same differential and admissible common frames. Other plane conditions must already have been imposed, or be included as joint local subspaces. For several middle letters take the product module with these joint subspaces. The same subtraction works for any equivariant linear combination of the D_i in the middle equation.

There is a useful sufficient condition independent of the number of new primes. Find one old global correction x with the required old cosets, unramified elsewhere, whose restrictions are zero at every allowed new Frobenius, when the required new cosets are zero. Then it works for every such support and every new dual test. For instance this holds if x is an equivariant image of the tuple of protected first classes vanishing locally there. For a constant scalar correction and **all** elements of the kernel of independent additive labels, this vanishing condition is equivalent to membership in their linear span, by factoring the character through the elementary abelian quotient. With nontrivial residual action one tests x(g) ∈ (g−1)M on allowed unramified elements. A splitting condition on the labels alone does not imply this condition for an arbitrary old correction.

## 3. Exact rank test at all new places

Here is a finite test that includes newly ramified dual classes. Fix the residual module M and its Tate dual. Keep the old local conditions away from T, using unramified conditions U at T. First suppose the new conditions N at T are complementary to U in H = ⊕_{v∈T} H¹(k_v,M). Use direct sums over all places of T. Let S₀ and S₀* be the two old homogeneous Selmer spaces for mutually orthogonal conditions. Write C ⊂ U and D ⊂ N^∨ for their respective evaluation images, identifying U^⊥ with N^∨ by local duality.

For prescribed old affine cosets h and given n ∈ N, seek a global class with these old cosets and localization in n+U at T. Poitou–Tate says precisely
$$
    \sum_{v\notin T}\langle h_v,s_v^*\rangle_v
          +\langle n,s_T^*\rangle_T=0 \quad(s^*\in S_0^*).        \tag{3}
$$
The prescribed new cosets can be absorbed as fixed local offsets in both equations. For any solution of (3) choose a global trial x_n. Its U projection at T modulo C is independent of the trial. The remaining equation is
$$
                     \operatorname{pr}_U(x_{n,T})=0\bmod C.      \tag{4}
$$
Indeed one can then subtract an old class with the same projection. With h=0 this defines a linear map B:D^⊥→U/C. With h fixed the map is affine on the solution set of (3), with linear part B. In particular
$$
   \dim S_{\rm new}=\dim S_0-\dim C+\dim\ker B .
$$
This follows by taking the N projection of new classes. Its kernel is the old space with zero evaluation, and its image is exactly ker B. For intersecting U and N first quotient H by U∩N, with dual ambient space restricted to its annihilator. If U+N is proper, restrict the primal relaxed space to U+N and quotient the dual by its annihilator. Equivalently use the old dual evaluations restricted to N/(U∩N), and take the old primal image in U/(U∩N). Equations (3)–(4) follow by choosing representatives in N and projecting in (U+N)/(U∩N). The dimension formula uses those reduced images.

Surjectivity of the old dual evaluations onto N^∨ suffices to prevent new homogeneous rows. It is not automatic for a varying set T. Completely split Frobenii in the joint finite fields of the old classes have zero evaluations, even when the local change has positive dimension. This observation rules out a blanket surjectivity argument from splitting requirements. It does not imply that B has a kernel on a particular support. Under field variation the spaces in (3) must be taken over the new field, including the kernel of corestriction. Testing just the restricted old classes is insufficient.

## 4. Galois equivariance and the source of the divisions

For the scalar model E_t with T_t=(0,t), outside the bad set a place with 3∤v(t) forces every unramified additive ordered character to vanish locally. Over the extension adjoining s³=t identify E_t with E₁ by scaling by s⁻¹. A totally ramified deck element acts by a nontrivial cube root on the good reduction. An unramified ordered point therefore reduces into E₁[λ]=⟨T₁⟩. Galois acts trivially there for ordinary additive labels, forcing zero translation. With a residual multiplicity action the reduction instead gives a fixed point for the affine action, which is local coboundary vanishing. Thus independent additive labels impose simultaneous splitting at **each** new prime. This argument does not force arbitrary other modules or middle corrections to split.

There is a second restriction on adding divisions to a fixed generic family. Over the geometric field, the ordered parameter for r scalar divisions on one twist, modulo simultaneous scaling, is birational to
$$
                Y_r=E_1^r/\langle\zeta\rangle
$$
with diagonal action. Indeed choosing s³=t scales all ordered points to E₁, with precisely the common deck ambiguity. Open conditions removing special points do not affect this description. Arithmetic labels twist the descent by affine translations and any prescribed multiplicity action. A generic extra division over this full parameter pulls back to a rational map E₁^r→E₁, hence a morphism and a homomorphism plus a translation. Deck equivariance forces the translation into E₁[λ]. Thus further scalar first letters from this source are linear combinations of the old ones modulo coboundaries. The same calculation for an abelian target with no geometric homomorphism from E₁ leaves only a constant after untwisting, subject to deck equivariance.

For clarity let g act on input and output by affine rules R↦A_g gR+c_g and R'↦A'_g gR'+c'_g with c_g,c'_g killed by λ. A morphism BR+b descends exactly when
$$
 BA_g=A'_g\,gB,\qquad Bc_g+b=A'_g\,gb+c'_g .
$$
The first is an **integral** condition on the CM homomorphism lattice, including conjugation. For the resulting finite action on that lattice Λ, reduction of invariants has cokernel measured by the connecting map
$$
 (\Lambda/\lambda\Lambda)^\Gamma\longrightarrow H^1(\Gamma,\lambda\Lambda).
$$
One must test its kernel and the translation equation. Taking arbitrary invariant residual matrices can lose this obstruction. For a fixed twist and fixed descended additive labels, a prime-to-three extension of the parameter function field cannot supply a missing generic division. Sum the conjugate solutions, then multiply by an inverse of the degree modulo three. The affine translation error is then the original one. Equivalently the torsor class, killed by three, descends by restriction and corestriction. This argument does not concern a new twist defined only over the extension.

## 5. A geometric bound on unrestricted rational parametrizations

For r≥3 every rational map from projective space to Y_r has image of dimension at most two, over the algebraic closure. For any three indices the wedge of the corresponding invariant elliptic differentials is diagonal-deck invariant. It extends to a resolution. At a fixed point use local linearizing coordinates x_j of weight one, blow up the point and divide by the deck action. In a chart x₁=u, x_j=u v_j, the quotient coordinates are u³ and the v_j. In a triple wedge each term containing du has a factor u² and every term without du has a factor u³. The invariant coefficient functions descend, so the resulting forms are regular. This resolves all the isolated quotient points. Away from them the covering is étale and the triple wedges span the space of three-forms pointwise. If the image had dimension at least three, some such form would pull back nontrivially in characteristic zero. Resolving the source cannot give a nonzero regular three-form on a smooth projective rational variety. This proves the bound, also for arithmetic forms after scalar extension.

Consequently rational parameter families cannot furnish unrestricted simultaneous approximation of three independent ordered point coordinates on a common twist. A finite union of such families still misses an open set of local tuples on a smooth chart. This does **not** exclude rational points, approximation of particular finite congruence classes, lower-dimensional families carrying independent characters, or varying-field constructions. For two coordinates the bound gives no obstruction, while the generic homomorphism calculation still applies.

## 6. Consequence for termination

Equations (1)–(4) separate the forced primitive readings, the old correction, and the new rank calculation. They combine actual ordered points with a possible independent rank argument for the remaining factors. They produce no universal existence theorem for twists satisfying all three requirements. In particular neither primary cup vanishing nor the rank of a free commutator map gives actual ordered points with the required local cosets and support. A rank argument must also certify genuine marked classes on the other factors and compatibility through the actual gluing. No proof is given that the middle correction lies in the protected span for every surface, or that some admissible support always passes (3)–(4) together with those other conditions. The general termination question remains open in this approach.

Local references for notation and comparison are paper/aone.tex, the simultaneous gauge and middle equation, continuation/C18/generic-points.md for the two-point geometry, and the private field-transfer and opposite-selmer notes for the varying-field and finite-depth limitations.
