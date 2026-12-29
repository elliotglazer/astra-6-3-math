> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The horizontal head and the marker lower bound

29 December 2026. This is a conditional verification of the lower argument for [scalar_geometric_escape §134](scalar_geometric_escape.md). It does not construct the arithmetic family or verify the first pairing on that family.

## 1. Two central digits suffice after taking an exact diagonal image

Keep that section's notation, and set $P=\mathcal M/\lambda \mathcal M$, $R=k[[t,v]]$, $F=k((t))$, $A=F[[v]]$. Use $N=H-1$, $HXH^{-1}=XY$, $HY=YH$, $X=1+t$, $Y=1+v$. Assume $tP$ finite over R. Thus $P_A=P\otimes_R A$ is finite, since t is invertible here and the completed localization is flat. The $v$-torsion in $P_A$ has some finite exponent L. Its torsion-free quotient equals the extension to A of the double dual C of $P$ modulo R-torsion. Indeed the R-torsion-free quotient is finite by multiplication by t, and double dualization is invisible at the height-one prime $(v)$.


Suppose for arbitrarily large b that $P_A$ has an H-equivariant surjection onto a nonzero free $A/(v^b)$ module $Q_b$ with $NQ_b\subset vQ_b$. These are the fixed central order Gauss quotients of [decision-product §§89.3,100](decision-product.md), with $b=d/3$. For $b\ge L+2$ the map composed with reduction modulo $v^2$ annihilates all the torsion in $P_A$, since it originally maps into $v^{b-L}Q_b$ on that torsion. Thus there is an H-equivariant surjection
$$
                      C_A\longrightarrow Q_b/v^2 Q_b.
$$
This observation requires an exact diagonal module with the indicated quotients, not merely converging presentation matrices. Splitting off the generalized one-primary in the residue and lifting by Sylvester equations as in §89.2, only that primary can contribute: N is bijective as an additive map on the others modulo $v^2$ by the two-step filtration, while $N^2=0$ on the target.


Write V for the generalized one-primary at $v=0$ over F. Require the generation and equations (218) of §89 there, with an invertible $EB$. The quotient gives a nonzero map on V modulo v. On the target $NI=vJ$, so, applying N again and taking residues after division by v,
$$
                  0=N\bar J=EB\bar I.
$$
Here $N^2 Q_b\subset v^2 Q_b$ follows from the fact that H fixes v, and cancellation loses just one digit. Thus the images of all $I$ vanish modulo v. Applying $NI=vJ$ once more shows that all $J$ vanish modulo v too. Some ordinary coordinate must survive by generation. This verifies exactly hypothesis 2 of §89.1. It needs no identification of generating evaluations at the different central levels, no division by v inside a nonfree module, and no estimate of horizontal denominators.


In fact the first conclusion follows immediately by pushing $N\bar P=B\bar I$ to the quotient modulo v and using injectivity of B. Only the conclusion about J needs the second digit. In particular if $\bar I\ne0$ in V and $EB$ is irreducible, the rank in §89 is $2m+1$ directly, independent of the determinant computation on a rank-$2m$ alternative.

## 2. Effect of a shallow full-X place on the regular term

Assume the pure local comparison with normalized inertia X and normalized tower Frobenius one. Take old good reduction with old residual Frobenius one and the X-equivariant section of [e8-parity §126](e8-parity.md), and retain the genuine cochain $q=vp-\kappa e_Y+T K$ of decision-product §96. Work in $C$ before the two localizations of §91. Since $te_Y=0$, its image in C vanishes. So do the images of all section errors, by $v e_g=(g-1)e_Y$. This does **not** show $K=0$. On the normalized Frobenius, however, $K(F)=0$ as a deck value. At finite stages p on F kills t-multiples of the point lattice since the section is X-equivariant and X acts trivially after good reduction, whose kernel away from three is divisible by the uniformizer. Thus $t p(F)=0$ also in the contragredient convention and $q(F)=0$ in C. Alternatively use the limiting tame identity $tq(F)=0$.


The integral Gauss representative $(q-d(Tb/t))/v$ also has zero Frobenius coordinate, because this local F fixes the residual module and the entire deck action is trivial on F. Boundary changes preserve that coordinate. Both here and at fixed central order the pure coordinate graph has zero multiplier. In (233) there is no pole from this place. Using $r$ for its Frobenius map and $s$ for the inertia map in the ordinary comparison, the term $-s^\star r$ stays in the ordinary operator. Its telescope on the residual cochain is exactly the term in the signed derivative of that ordinary operator. There is no assertion that deletion of the place would preserve the ordinary comparison.

## 3. The only tensor test still needed

Assume the bounded complexes, signed pairings and homotopies of §§94–96, the local graph hypotheses there, the horizontal dimension $m+1$ and nonsingular symmetric first pairing $C_h^{\rm hor}$ in (235), the signed good-space pairing $\beta$, and irreducible $E B$ of degree $m>1$, where $B=\pm(C_h^{\rm hor})^{-1}E^\top\beta$. Suppose that on the generalized one-primary the only polar term comes from the marker with denominator v, with both numerator arguments marker inertia. On other summands allow the simple central graph poles of §93.


If $\bar I=0$ the primary is a line by (218) and §1. In the Gauss lift of that line, $I\equiv0\bmod v$, and every independent graph coordinate at a nonresonant probe also vanishes modulo v by its tame displacement. Hence the middle terms of (233) with graph denominator have strictly positive order on that line, since both arguments are multiples of v. The two end terms of the product formula for telescopes, together with $-r^\star s$, leave the ordinary term $-s^\star r$ on reduction as in §95.3. Thus the residual pairing is $w^\top C_h^{\rm hor}w$ in a generator, with $0\ne w\in\ker E$. This is nonzero: the orthogonal complement of $\ker E$ is the image of B, and $EB$ is invertible. The ordinary signed pairing is negated under c by the normalized invariant map as in §96.3, so taking its negative part does not remove this coefficient. This requires the signed ordinary cochain comparison.


Even if the other branches carry poles, clear the global tensor by an even power of the odd parameter $(Y-Y^{-1})/2$. Boundary independence on the Gauss patch and the raw formula on $R[1/v]$ make this integral over R. Its visible nonzero grade has even order. The nonprimary grades have no eigenvalue 1 or $-1$ and hence even dimension when nonsingular. On the saturated tensor image one gets an odd total number of even elementary grades, forbidden by the determinant parity of [mixed-tower-audit §95](mixed-tower-audit.md). Thus the line case is excluded. This argument requires neither a description of cross terms between distinct hidden primary factors nor joint nonsingularity of their polar matrices.

The conditional rank bound is therefore $2m+1$. The arithmetic requirements include ensuring that the first comparisons use the same places and old conditions, together with the nonsingular signed height and irreducible marker product. In particular the scalar test of e8-parity §127 cannot be ignored.


## 4. All conjugates of a shallow place

At a place with I=X, tR reduces to zero. At its conjugates with $I=XY^j$, it reduces to $(Y^{-j}-1)R$, not known zero. Use the quotient suggested by scalar_geometric_escape on the compact $\mathcal M$ and $P=\mathcal M/\lambda$ of §134.1:
$$
 K=\overline{\sum_{j\in\mathbf Z}\ker(XY^j-1:P\to P)},\qquad L=P/K.
$$
K is stable under X,Y,H. We have $tK\subset vK$, since t acts on each kernel as multiplication by $Y^{-j}-1$, and $vK$ is compact. Suppose L is R-free, as would follow by matching upper and lower bounds, and $K[v^\infty]=K[v^a]$ for some a. Then each crossing b vanishes on the head of L.

Indeed $(t+v+tv)t e_H=0$ so $e_H\in K$ by freeness. Thus $e_Y=-(t+v+tv)e_H=vQ$ with $Q\in K$. Set $z=tQ$. Then $z\in K[v]$ and $t^a z\in v^a K$. As $K[v]\cap v^a K=0$ we have $t^a z=0$ in P. Lift Q to $\widehat Q\in\mathcal M$. Put $B=vt\widehat Q/\lambda$. This is integral and $t^a B\in v\mathcal M$ since $t^{a+1}\widehat Q$ is divisible by $\lambda$. As t is regular on $L/vL$, B maps into $vL$. Write $\hat e_Y=v\widehat Q+\lambda R'$. Then $b=-B-tR'$ has zero image as asserted.

The bounded exponent input follows from Noetherianity for P finite over the **noncommutative** completed group ring of the pro-three Heisenberg group G. Indeed v is central, so kernels of its powers are submodules. Give $t,H-1,v$ weights 1,1,3. Ordered monomials form a topological basis by the finite group quotients with all three coordinates taken modulo $3^a$. Commuting $H-1$ and t adds only terms of weight at least three. Hence the associated graded is a polynomial ring. Successive cancellation of leading forms proves the assertion by completeness, also for submodules of finite free modules and then their quotients.

Apply the inflation calculation of §134.3 to the **whole** finite group of X,Y,H. From invariant point reductions a torsion lift costs at most $3u$ by $\operatorname{Hom}(G_i,T)$, and Kummer transgression at most $6u$ by the three power and three commutator relations. The resulting descents over the original base have bounded dimension if there are boundedly many new places or by any uniform root-level comparison. Dualizing gives the finite skew generator bound on all finite quotients, hence by compactness on P. The head is a Hausdorff quotient as the three augmentation images have compact sum. Lifts of generators span by nilpotence on each finite quotient then by compactness.

A continuous head functional f of L factors on P through a finite equivariant quotient with $H^s=1$. The corresponding functionals on the finite lattices eventually kill all translates of $\ker t$ together. Otherwise choose a countersequence with a fixed translate modulo s and lift kernel members $y_i$ with $t y_i=\lambda z_i$. Pass to a subsequence on all the diagonal truncations, yielding $t y=\lambda z$ in $\mathcal M$ with f nonzero on the translate of y mod $\lambda$, impossible. Thus the functional gives genuine finite points in every conjugate image simultaneously. The lower comparisons survive since all maps to the truncated Gauss quotients kill K by invertibility of each $D_j$ there and continuity through the compact factors. For precision see the next paragraph.

## 5. Section error

To handle lifts of $D_j R$ kill section errors as in scalar_geometric_escape §136. Set $K'=K+\sum_i k[[H-1]] e_{H,i}$ and $L'=P/K'$. Then t,v kill $J=K'/K$ since $v e_H=(H-1)e_Y$, $t e_H=-Xv e_H-e_Y$. Projection to each compact fixed-d factor modulo $\lambda$ followed by quotient by its t-torsion kills K by v nilpotence, hence kills $K'$ as well.

A second shallow retraction at $g=XH$ gives $X e_H=(g-1)\phi$. If g−1 acts injectively on $L'$, then $\phi\in K'$, giving $e_H=(H-1)\phi$ in J. Nakayama kills J, returning to §4. The same works for $XH^a Y^j$ with a unit. A second retraction can however change the pure conditions and allow an extra $H=X^{-1}$ mode.
