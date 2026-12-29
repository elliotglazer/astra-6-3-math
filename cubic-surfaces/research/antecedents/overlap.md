> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Auxiliary representations seeing the actual marked cubic fields

27 December 2026. Working note on simultaneous twisting at three. These are tests for a proposed construction only.

Suppose several classes on a repeated equianharmonic quotient become independent additive cubic characters $\psi_i$. One could seek a marked point upstairs on an auxiliary twist and project it through two equivariant maps to one common twist over a field of degree prime to three. [The rank note](analytic_rank_twists.md) treats disjoint auxiliary groups. Here we allow overlap.

Let $\mathcal O=\mathbf Z_3[\zeta_3], \pi=1-\zeta_3,F=\mathcal O/\pi$. Let $G$ be finite, $\Gamma$ of index $N$ prime to three and $\theta:\Gamma\to\mu_3$. Put $Q=\operatorname{Ind}_\Gamma^G\mathcal O_\theta$ with orthonormal coset basis for a Hermitian pairing linear in the first entry. Reduction gives a permutation module with constant vector $e$ and $\langle e,e\rangle=N$. Let $T$ be a lattice absolutely irreducible over the fraction field. Assume there are equivariant $\Phi_i:T\to Q$ and $c\in Z^1(G,\bar T)$ whose images have Shapiro components $\psi_i|_\Gamma$, for independent homomorphisms $\psi_i:G\to F$.

By Shapiro and splitting off constants,
$$
 \overline\Phi_i c(g)=e\psi_i(g)+(g-1)b_i,\qquad b_i\in e^\perp\subset\bar Q.
$$
Transitivity makes $b_i$ unique. On the augmentation ideal $I\subset F[G]$, the map $C(g-1)=c(g)$ is $G$-linear and $\overline\Phi_i C(x)=e\psi_i(x)+xb_i$.

For any subgroup acting trivially on $\bar Q$, the restricted $\psi_i$ have collective rank at most one. Indeed the Gram matrix of lifts of $C(u_j-1)$ with rows $(i,i')$ and columns $(j,j')$ has rank at most one by Schur's lemma (a nonzero pulled-back form is nondegenerate), and its reduction is $N$ times the tensor square of the matrix of constants. Also $\theta$ cannot extend to all of $G$, since integral averaging onto that character preserves constants and all projected maps would be proportional.

Assume the $\langle\Phi_i-,\Phi_j-\rangle$ have symmetric reductions on $T$, for example when the pullbacks vanish mod $\pi$. For $x,y\in I$,
$$
 N(\psi_i(x)\psi_j(y)-\psi_i(y)\psi_j(x))=-\langle b_i,(x^*y-y^*x)b_j\rangle,
$$
with $*$ inversion. Take $x=g-1$, $y=gh-g$. Then $x^*y-y^*x=(g-g^{-1})+(h-h^{-1})-(gh-(gh)^{-1})$. Thus the right side is a coboundary, so $2N[\psi_i\smile\psi_j]=0$ in $H^2(G,F)$ by graded commutativity. Equivalently the pair must lift to the central Heisenberg group over $F$ by the law $(a,b,z)(a',b',z')=(a+a',b+b',z+z'+ab')$. This holds also for two distinct sources with orthogonal images, using the mixed pairing zero. Vanishing globally need not imply vanishing in a given finite group quotient.
