# Descent of the torsor through the tail interpolation

Reviewed SHA256

`b6e97998924b554ed69f6d3f9883384ed989e177dad0d63dea098a87bff3241f`

**Conclusion.** I find no gap in §§4.3, 6.3 and 6.4 leading to (17) and (18). The argument uses (7)–(8), the interpolation and smooth chart of §§4.2–4.4, the boundary extension of §5 and the pointing of §6.1. This check concerns descent given those inputs.

## Nonproper families

For (13) let $S$ be a strict localization of the smooth base. It is regular local and integral. Each smooth surjection has a section there by [étale local splitting](https://stacks.math.columbia.edu/tag/055V). Each total space over $S$, including the product, is regular and integral. Its components are open and dominate $S$ by smoothness, while the generic fibre remains geometrically integral. This proves the assertion about direct images in degree zero.

Restrict a class to the factors using the other sections and subtract the pullbacks. The difference vanishes on the geometric generic fibre by [Künneth](https://stacks.math.columbia.edu/tag/0F1P). For cyclic coefficients of order $3^a$ reduce first modulo $3^{a-1}$ and use induction. A class zero on the slices then lifts from $\mathbf F_3$ with zero restrictions, since constant sections on each slice surject under reduction. This reduces to field coefficients. Over the generic field the difference consequently comes from that field by the fundamental group exact sequence. The simultaneous section kills it since $H^1(S,M)=0$. Normality extends generic triviality of a finite torsor. Restriction to the same slices proves injectivity. Finite étale torsors and isomorphisms descend to étale neighborhoods, so this computes the required stalks. Leray with (7)–(8) gives (14) after adjoining the unused target factors and affine interpolation bundles. Passing to the ordinary open needs the separate boundary argument of §5.

## Could the old vectors miss a component?

Over geometric coefficients $k$ write $D=\mathcal T^{3e}$, $U$ for the ordinary single old vector family, $L$ for the tail data and $X=\mathscr M_f$. Then $I=X\times_D L$. The endpoint values exhaust the matching conditions between old and tail data. Thus the tested family is $U\times_D L$ with the stated open conventions. Independent interpolation and (8) give geometrically integral generic fibres for $U,L$ over $D$. For $L$ one first retains the $e$ independent triple targets and then projects away that geometrically integral factor.

The generic fibre $X_\eta$ over $k(D)$ is integral by dominance and smooth by [regularity in characteristic zero](https://stacks.math.columbia.edu/tag/00TV), since its local rings come by localization from $X$. Its geometric components are disjoint and transitively permuted. The point over $k(U)$ selects a component, and this extension of $k(D)$ is regular, so its absolute Galois group still acts transitively. There is only one component.

On $X_{\bar\eta}\times L_{\bar\eta}$ restriction at one available old vector kills the tail summand by §5 and (14). A dense open of that slice suffices by normality. Künneth leaves a class from $X_{\bar\eta}$, hence zero on the geometric generic fibre over $X$. No dominance of $U$ over $X$ is required. Apply the strict localization argument above to (15). The class vanishes at every stalk of $R^1p_{I*}G_0$, so Leray gives unique geometric descent. Pullback to $U$ is zero by injectivity along the tail projection there, again by its degree-zero direct image. The old equal-sheet parameter meets the assigned smooth opens by common-vector interpolation. Normality extends triviality from that dense open.

## The possible constant twist

[Invariance under extension of algebraically closed fields](https://stacks.math.columbia.edu/tag/0F0B) identifies the finite abelian quotient $P$ via its characters. Uniqueness of descent makes $\varphi:P\to G_0$ Galois equivariant over $K(f,\theta)$. Pure transcendence gives surjectivity onto the old absolute Galois group, hence stability of the kernel over $K(f)$. This gives (17) over the auxiliary field. Inertia acts trivially on $I$ and any translation of a geometric lift cancels in abelian monodromy. Uniqueness therefore gives $\sigma\varphi=\varphi$ for inertia, fixing the image pointwise.

Geometric agreement alone allows a constant arithmetic twist. The old quotient kills the pointing loops by injectivity in (17), so §6.1 gives the pointed $E_1$. The common-start, identical-tail family is geometrically integral by affine interpolation and defined over the auxiliary field by permutation of the roots. The final pointing extends after the root change on the full smooth vector family of (12), by finiteness and normality, before imposing the central jets. Its restriction is arithmetic and inertia fixed by uniqueness. The pushed-out old pointing has the same invariances. On this connected family their discrepancy under any geometric isomorphism is a single translation. Correcting it determines a unique isomorphism on connected $I$. Every Galois conjugate and inertia translate has the same normalization, proving (18) without a rational point on the pointing family.
