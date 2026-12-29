> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Conjugate cubic orientations and a signed bound on vertical dimension

29 December 2026. Working note. This is an algebraic test for the simultaneous limits of level_nine_points-product §§58–59 and quartic_centralizer §147. It does not by itself prove that their local and global arithmetic hypotheses can be met. The idea to exploit the sign of the cubic orientation operator on the vertical part is due to the author of quartic_centralizer. Here I give the reduced-matrix comparison including the entire component over t=0.

## 1. Setup and signs

Use $k=\mathbf F_3$, $R=k[[t,u]]$, $t=(x-1)/(x+1)$ and $u=H-1$. The involution $c$ negates $t$ and fixes $u$. Write $R'=R[1/u]$, a ring over $K=k((u))$, **without completing it at $t$**. Let $D$ be the finite module presented by the aggregate compact data over $O[[t,u]]$ before reduction, with bounded $\lambda$-power torsion quotiented out, and with a central cubic operator $Y$ obeying $1+Y+Y^2=0$, $cYc^{-1}=Y^{-1}$. This uses both nontrivial orientations and excludes the trivial one. Write
\[
  V=(D/\lambda D)[1/u],\qquad e=Y-Y^{-1},\qquad V_0=V/eV.
\]
Thus $e^2=0$ on $V$ and $cec^{-1}=-e$. There is a sign issue in the proposed rank bound. If $\dim_K V_0^\pm\le d_\pm$, then the map $e:V_0\to eV$ is surjective and **reverses sign**. Thus
\[
 \dim_K(eV)^\pm\le d_\mp,\qquad \dim_K V\le 2(d_++d_-).                 \tag{1}
\]
One needs a second bound on $(eV)^\pm$ by $d_\pm$ to replace the last expression by $d_++d_-+2\min(d_+,d_-)$. For the h Kummer cochain $Z$, the cochain $e Z$ has the opposite exterior sign, hence just recovers the first inequality. One cannot forget the sign of this scalar multiplication. An abstract countercheck takes $D=(O[[u]][Y]/(1+Y+Y^2))^d$, $t=0$, with $c$ acting by conjugation on $O$ and inversion on $Y$ in the standard basis. Then $V_0$ is purely positive of dimension $d$, and $eV$ purely negative of the same dimension. Both individual orientations have positive dimension $d$. There is no general sign-preserving projection of $V$ onto $eV$ that kills $eV$ and still surjects. This example is algebraic. It makes no claim about the arithmetic.

## 2. Normalizing boundaries without losing the t=0 support

Here is the one-sided estimate on $V_0$. Let $W$ be the space of old admissible first classes with the formal moving unramified condition, including the scalar subspaces $A=aT$ and $B=bT$ where $a,b$ are the residual horizontal and invariant characters and $T$ is the old invariant torsion space. Suppose that both maps from $T$ are injective and the images disjoint. Let $d_\pm=\dim (W/A)^\pm$ and $d=d_++d_-$. Take stable complements throughout.

Assume a reduced cochain matrix
\[
  \Xi: R\otimes W\longrightarrow R\otimes U
\]
obtained by eliminating ordinary coboundaries and the invertible constant pairs as in exchange_split §80. Use the induced $c$ signs in the target, which can differ from the input signs. The constant term of $\Xi$ vanishes and its t coefficient has kernel exactly $A$. The invariant boundaries give columns $D_T:T\to R\otimes W$ with
\[
       \Xi D_T=0,\qquad D_T=t\,a+u\,b+O((t,u)^2).
\]
Here rescaling the units on the two scalar injections is harmless. Their projections to $A,B$ may be taken exactly $tI,uI$. In fact write $D_T=t\,A(t,u)+u\,B(t,u)$ equivariantly by separating the pure u terms, extend these two frames by the remaining constant frame on $W$, and change coordinates. The change is invertible already at the origin. All equations have their natural $c$ actions, in particular $a$ reverses and $b$ preserves sign.

Retain $d$ obstruction rows whose linear t term is onto, with a sign-stable choice. In these rows let $L_A,L_B$ be the square matrices obtained by deleting the $A,B$ columns respectively. In $R'$ normalize a solution by killing the $B$ entry via the boundary, uniquely since $u$ is a unit. For a vector with $A$ entry already zero, this change of gauge is the linear map
\[
     J:W/A\to W/B,\qquad (z_B,z_C)\longmapsto(-(t/u)z_B,z_C)
                  \quad(C\text{ the common complement}).
\]
Identification of the $T$ coordinates is understood. The map is equivariant, injective over $R'$ and $L_A=L_B J$. It follows that
\[
   \operatorname{coker} L_B^{\mathsf T}
                    \hookrightarrow \operatorname{coker} L_A^{\mathsf T}
                  \quad\text{over }R'                             \tag{2}
\]
by $J^{\mathsf T}$, since the additional image is exactly $J^{\mathsf T}\operatorname{im} L_B^{\mathsf T}$. The cokernel on the right over $R$ is free of rank $d$ over $k[[u]]$ with sign dimensions $d_\pm$ after inverting $u$. Indeed at $u=0$ the presenting matrix is t times an invertible matrix. Weierstrass preparation on its determinant gives finiteness over $k[[u]]$, reduction is $(W/A)^\vee$ and injectivity of the reduced presenting map gives no u torsion. In particular no t component was discarded.

For an equivariant compact comparison, suppose $Z$ after inverting $u$ has coefficients in $V_0$, satisfies the above comparison and has upper restriction readings spanning $V_0$ that kill coboundaries. Then after the change of gauge its $W/B$ entries still generate $V_0$, so (2) gives the asserted sign bounds. Such spanning is the reason to use the h cochain of scalar_geometric_escape §115, not only the t cochain. This argument requires the residual pure conditions on all the x-only and mixed slots and their complements. In particular one cannot replace a nontrivial h Frobenius by zero only to first order. The upper row comparison must persist in the compact presentation, including after passage to coinvariants for $Y$. If all these hypotheses hold, they supply only the bound on $V_0$. They give no new bound on $eV$ unless a second sign comparison is found.
