# From the proposed surface criterion to other dimensions

Working verification, 29 December 2026. This implication is conditional on the universal-torsor criterion in family-proof.md, which is still being audited. We consider one polynomial over the rationals.

## 1. The cohomology calculations for large line groups

Let \(X/\mathbf Q\) be a smooth projective cubic surface. Write \(\Lambda=\operatorname{Pic}\bar X\) with its integral intersection form, \(H=-K_X\), \(G\) for the action on the 27 lines, and \(T\) for the torus of character lattice \(\Lambda\). Suppose \(G=W(E_6)\) or its even subgroup \(W^+\). Only the first case is needed for higher smooth dimensions.

**Lemma.**
\[
 H^1(G,\Lambda)=0,\qquad
 \ker\left(H^2(G,\Lambda)\longrightarrow
              \prod_{C\subset G\text{ cyclic}} H^2(C,\Lambda)\right)=0.
\]
Use a simple root basis \(\alpha_1,\ldots,\alpha_6\) of \(H^\perp\), with reflections \(s_i z=z+(z,\alpha_i)\alpha_i\). The roots are part of an integral basis of \(\Lambda\). In the usual blowup coordinates take the five differences \(e_i-e_{i+1}\) and \(h-e_1-e_2-e_3\), whose span equals the kernel of degree. By unimodularity the map \(z\mapsto ((z,\alpha_i))_i\) onto \(\mathbf Z^6\) is surjective, and so is its extension with coefficients in \(\mathbf Q/\mathbf Z\).

A rational cocycle is a coboundary by averaging. For an integral cocycle write its values as \((g-1)v\) for \(v\in\Lambda\otimes\mathbf Q\). Already for the generators \(g_i=s_1s_i,\ 2\le i\le6\) of the even subgroup,
\[
 (g_i-1)v=(v,\alpha_1)\alpha_1+(v,\alpha_i)s_1\alpha_i.
\]
The two roots are a basis of a primitive summand, so both coefficients are integral. Choose an integral element with the same six pairings. Its difference from v is fixed by all reflections, proving the first assertion.

For the second assertion the connecting isomorphism reduces the problem to a one-cocycle \(b\) in \(\Lambda\otimes\mathbf Q/\mathbf Z\) which is a coboundary on every cyclic subgroup. For the full group each \(b(s_i)\) is a multiple of \(\alpha_i\). Choose one element with these six pairings. Its coboundary agrees on all the generators. For the even subgroup write
\[
 b(g_i)=c_i\alpha_1+d_i s_1\alpha_i.
\]
For \(i\ne j\), both distinct from 1,
\(b(s_js_i)=g_j^{-1}(b(g_i)-b(g_j))\)
belongs to the span of \(\alpha_i,\alpha_j\) by the cyclic condition. Its coefficient of \(\alpha_1\) is \(-(c_i-c_j)\). Thus all \(c_i\) are equal. Choose a single element pairing to \(c_i\) against \(\alpha_1\) and to \(d_i\) against \(\alpha_i\) for the other five roots. Its coboundary agrees on the \(g_i\), proving the lemma.


## 2. Automatic satisfaction of the surface test for these groups

Suppose \(X\) has points everywhere locally. Write \(\Sha^i\) for the kernel of restriction to all completions. By inflation-restriction \(H^1(\mathbf Q,\Lambda)=0\). Also \(\Sha^2(\mathbf Q,\Lambda)=0\). Indeed over the splitting field the second group is the group of continuous characters with coefficients in \(\Lambda\otimes\mathbf Q/\mathbf Z\), where a character trivial everywhere locally is zero by Chebotarev. A locally trivial class therefore inflates from G, since the first cohomology of the trivial free lattice vanishes over the splitting field. Local inflation is likewise injective. Every cyclic subgroup occurs up to conjugacy as an unramified decomposition group by Chebotarev. Apply the second assertion of the lemma.

Global duality for tori gives \(\Sha^2(\mathbf Q,T)=\Sha^1(\mathbf Q,T)=0\). The obstruction to a torsor of type the identity is in \(H^2(\mathbf Q,T)\) by the type exact sequence and is zero locally by the assumed points. It vanishes. Fix such a torsor \(\mathcal T\). The local evaluations have finite support by spreading out and Lang's theorem. Poitou–Tate gives exactness at the middle of
\[
 H^1(\mathbf Q,T)\longrightarrow\bigoplus_v H^1(\mathbf Q_v,T)
                 \longrightarrow H^1(\mathbf Q,\Lambda)^\vee .
\]
Thus a single constant twist makes all the chosen evaluations zero.

For this twist put \(d=\mathcal T(H^2)\). At every completion take a general local point P in the open lifting to \(\mathcal T\), off the lines. This is possible by smoothness and Zariski density of a nonempty analytic open. A general tangent through P has cycle \(2P+Q\). The normalization of the tangent cubic is a rational curve, and the length-two preimage of P has the same evaluation as twice the value at Q. Thus \(d_v=\mathcal T(Q)\) and \(2d_v=0\). As \(\Sha^1(\mathbf Q,T)=0\), this gives \(2d=0\). Twisting by \(-d\) preserves local points using Q and changes line evaluation to \(d-3d=0\). The proposed criterion would therefore imply the Hasse principle for both large line groups. This proof uses no vanishing of the cyclic-test group for smaller subgroups.

