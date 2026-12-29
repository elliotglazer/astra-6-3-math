# Poles, ordered roots and simultaneous specialization

Reviewed manuscript SHA-256 **b6e97998924b554ed69f6d3f9883384ed989e177dad0d63dea098a87bff3241f**.

**Finding.** I found no defect in the joint specialization of §§7.1, 7.4–7.5. The two places where the order of choices matters most are adjoining the scalar root before cutting the projective curve, and choosing one closed point using the entire ordered-root cover together with the constant fields.

I checked the cuts, the two normalizations, all the divisorial tests in (21), the good-place estimate with arbitrary ramification, the local conditions on every zero of a section, and the field degrees including the later quadratic change. I use the existence and geometric connectivity of the marked cover from §6, the marked point $Q$ and local attachments of §7.2, and the smooth local lift of §7.3. This check does not establish those inputs or the independent monodromy and Selmer computations of §§9–11. Write $K$ for the field just before the last specialization.

## The two cuts preserve geometric monodromy

On $u\ne0$, replacing $A_*$ by $F_{\rm new}$ is an invertible coordinate change with inverse $(F_{\rm new}-fh^3)/u^4$. The ordered distinct roots give a geometrically integral cover of degree $d!$ there. Over geometric constants the marked chart has geometrically integral generic coefficient fibre. Its function field therefore stays a field on tensoring with the splitting field. One may take the étale locus in the normalization containing the marked point and the good open. No arbitrary extra étale neighbourhood splitting the ordered roots is needed.

Here is a dimension check for Bertini with this cover. Work over algebraically closed constants on the smooth open of dimension $n\ge2$ where the cover $W$ is finite étale, deleting the prescribed finite base set. High hypersurfaces through that set separate two distinct remaining base images. For a system of projective dimension $N$, incidence of two points of $W$ with distinct images on a section is irreducible of dimension $2n+N-2$ by the projective bundle description. Pairs above the same image contribute dimension at most $n+N-1$, strictly smaller. A general section meets the open and is smooth there by single-point jet separation. Its pulled-back fibre square has pure dimension $2n-2$, so the generic square is irreducible. Several geometric components of the smooth generic fibre would separate the square into pairs in the same and in different components, two nonempty disjoint open and closed subsets defined over the parameter field. This proves geometric irreducibility at each cut, including the last one from dimension two. Apply the argument also to the identity cover. The dimension estimate for a general cut on any fixed proper boundary excludes components supported there.

For the first slice at $Q$ prescribe independent linear terms on the relative tangent kernel. This makes the coefficient map étale at $Q$. At the local point of (20) prescribe the corresponding independent jets separately over $K_{v_0}$. Solving for a nearby point under small perturbations leaves a local open of equations through $Q$. This meets the global Bertini conditions by approximation. The smooth quasi-finite open of the slice embeds in the normalization of the projective coefficient product in its field. Indeed factor through an open immersion into a finite model, take the reduced closure and normalize. The smooth open is preserved. [Zariski's main theorem](https://stacks.math.columbia.edu/tag/05K0).

## The bad loci and the scalar root

The monic affine chart with $u\ne0$ has no indeterminacy and cube codimension $d-d/3$. The only remaining divisorial tests for (21) are as follows.

| Generic divisor | Reason the binary form survives and is not a geometric cube |
|---|---|
| $u_1=0$ | $fh^3$ has a simple root of $f$ off $h$. |
| $a_f=0$ | The first term has a simple root at infinity. |
| $a_h=0$ | A simple finite root of $f$ still has multiplicity one. |
| $u_0=0$ or $A_0=0$ | The surviving $A_*$ has a simple root at infinity. |

The zero and cube loci thus have codimension at least two. Both miss $Q$ since its old $f$ is separable and coprime to $h$. Finiteness preserves these codimension bounds.

For $b(F_Q)=1$ one can avoid every generic image above $a=0$, since each surviving form there is linearly independent of $F_Q$. This makes the simultaneous zero locus of $a,b$ have codimension at least two. The same family of $b$ gives infinitely many distinct affine hyperplanes $b=0$ on the independent monic chart. Choose one whose generic point avoids the branch divisors of the **joint geometric field** of the slice and ordered roots. The value of $a/b$ in every valuation above it is $-1$. Consequently $T^3-a/b$ is irreducible even in that field. The degree-three normalization is geometrically integral and the ordered-root degree is still $d!$ over it. This accounts for a degree three in a function field of parameters only.

The condition $b(F_Q)=1$ gives a simple root $1$ at $Q$. The condition that $b$ be close to $a$ at $v_0$ preserves the local lift by the same simple-root argument and is compatible with the preceding algebraic open. Both marked locations are smooth. For the second series of high cuts the jets at $Q$ can leave a tangent line on which $du\ne0$. The local point is retained as before. The singular locus of the normal projective model has codimension at least two. All the forbidden sets miss $Q$, and each general cut drops their dimensions until the curve misses them. Thus the resulting smooth projective $\Gamma$ has the coefficient morphism everywhere, $u$ a local parameter at $Q$, and full geometric ordered-root image on its good open.

## Uniformity outside the fixed list

The precise quantifier is a point of the **monic good open** of $\Gamma$ over any finite extension $D/K_v$. Its reduction may lie anywhere on the proper model. Spread the projective graph and the avoidance conditions before making the Hilbert choice. Projective cubes are a closed condition, obtained by projecting the incidence with a projective degree-$d/3$ form. Properness excludes this condition and the simultaneous vanishing of $a,b$ on every geometric special fibre outside finitely many places.

Use primitive integral coordinates $G$ for the binary form over $D$. If $a(G)$ is a nonunit, $b(G)$ is a unit. The scalar root is regular above $b\ne0$ by integrality and normality. Hence $3$ divides the normalized valuation of $a(G)$, a conclusion automatic when $a(G)$ is a unit. Writing $a(G)=\pi^{3j}\epsilon$ gives
$$
 (\pi^j y)^3=(d_0/\epsilon)G(t,1).
$$
Outside the fixed list the scalar is a unit. No step assumes that $D/K_v$ is unramified.

The geometric reduction is a noncube of degree $d$ as a binary form. Since $3\mid d$, some finite root must have multiplicity nonzero modulo three, even when infinity is a root. The reduced equation $z^3=cg(t)$ is therefore irreducible over the geometric rational function field. Away from the zeros of $g$ it gives a smooth geometrically integral affine curve, by monicity and the invertible derivative $3z^2$. Adding $wg(t)=1$ bounds the presentation independently of $D$. The affine estimate gives $q+O_d(\sqrt q)$ points for the extension residue size $q$. [Ghorpade–Lachaud, Remark 11.3](https://www.math.iitb.ac.in/~srg/preprints/ghorpade-lachaud.pdf#page=37), [corrigenda](https://www.math.iitb.ac.in/~srg/preprints/SupplementInMMJ.pdf). Removing small base residue sizes suffices for every extension. Smooth lifting gives the required point.

## All branches on the finite list

At an old soluble place choose a finite point off the roots and attachments. Multiplying its old root coordinate by $h$ gives a nonzero central root, which persists. At a failure put $c_v=(-A_*/f)(\theta,0)$ at the specified simple root of $h$. For $\beta^3=c_vu^4$ solve
$$
 b^3=(-A_*/f)(t,u)/c_v,\qquad h(t,u)=\beta b.
$$
At $(b,t,u,\beta)=(1,\theta,0,0)$ the determinant in $b,t$ is $3h_t(\theta,0)\ne0$. The local inverse theorem works even above three. The resulting $t$ kills $fh^3+u^4A_*$, giving $y=0$.

Fix large $m$ prime to three. In the perturbation of §7.5 take $\gamma=c_v^{-1}$ at a failure and $1$ at an old soluble place. Substitution $u=\delta^3 w$ gives $m$ distinct initial roots $\gamma\xi$ for $\xi\in\mu_m$. They all lift in $K_v(\mu_m)$ and exhaust the section degree. The derivative is nonzero in characteristic zero, including when the residue characteristic divides $m$. Disjoint Galois-permuted neighbourhoods preserve the exact stabilizers, also under arbitrary sufficiently close perturbations after $\delta$ has been fixed. The zero near $\gamma\xi$ thus has field $K_v(\xi)$. There $w/(\gamma\xi)$ is sufficiently close to one to be a cube, and $\xi$ itself is a cube since $3\nmid m$. This verifies $[u]=[\gamma]$ in the zero's own field. Only finitely many such fields are involved. At $v_0$ the one prescribed simple local zero preserves (20) and inertness in the same completion. All other branches there have the point at infinity since $d_0$ is already a local cube.

## One Hilbert choice

Take a single finite Galois constant field $C_0/K$ containing $K(\mu_3)$ and the other prescribed constants. Over the good open of $|mQ|$ the zero incidence is finite étale of degree $m$. Pull it back along the ordered-root torsor on the good curve open and include $C_0$. This total space is integral by the projective bundle description over the geometrically integral ordered-root cover and has degree
$$
 m\, d!\,[C_0:K].
$$
Apply Hilbert irreducibility with the section opens just constructed to this single tower. A field at the top forces every intermediate finite étale algebra to be a field. Thus the zero field $K'/K$ has degree $m$ and is disjoint from $C_0$. The ordered-root algebra retains degree $d!$ over $K'C_0$ and gives the full $S_d$ there, hence also over $K'(\mu_3)$. The local factors of the zero are exactly the completions of $K'$. The final quadratic change of §10.4 preserves the image when its fresh ramified prime is unramified in the full earlier Galois field including the cyclotomic and root data.

For clarity, in a general version of §7.1 one should take the Galois closure to retain the full monodromy of a non-Galois cover. Transitivity alone can be weaker. Here the ordered-root torsor already supplies the required cover, and the joint degree calculation supplies the independence.
