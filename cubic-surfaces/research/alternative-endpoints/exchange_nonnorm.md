> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3640–3796*

## 73. Descent for (107)

Suppose again that the presentation is permuted as in §70 with two largest valuations and distinct leading coefficients. In the split case after taking a Galois extension of degree prime to three the same descent argument as in §70 works. The effective fourth coefficient can change sign under interchange of the two largest, but its square is invariant. Thus a Galois-stable triple still gives a ground-field square of the product. It remains to treat a cyclic triple of low coordinates in (100) over the allowed field, with \(b=c>a\) and \(\beta'=\beta-\gamma\) of valuation \(c\). We prove (83) for the trivial class.

### 73.1. A choice of line

Seek a first point as in §66, with
\[
        h\ne0,\qquad v(h_0/h)\ge c-a,\qquad c_6\text{ a cube}.
\]
In split coordinates normalized by one conjugate of \(h\), this is near the plane component \(P\) of §71. The derivative in \(h_0\), in the same normalization, has the unit factor \(1-\gamma/\beta\), so the analytic solution still exists.

Take a second plane vector \(h'_0,h'\) with the three leading ratios of conjugates of \(h'\) to the corresponding conjugates of \(h\) distinct after common normalization. In the unramified case use a general residue and in the totally ramified case take \(h'\) of valuation different from \(v(h)\) modulo the ground value group. By a further extension of degree prime to three arrange
\[
                         0<\alpha=v(h'_0/h')<(c-a)/3 .
\]
In the totally ramified case this is possible even with \(h'\) chosen by the preceding condition. One may keep \(h'\) fixed and use the density of \(\mathbf Z_{(3)}\) for \(v(h'_0)\).

Over the splitting field normalize both vectors separately to have the three low coordinates units. On the line divide the quartic by the normalized \(h'_0\). Its reduction is a nonzero constant times the second line parameter times the product of the three low coordinates. This has four distinct roots. The residual three are conjugate over the ground field with their corresponding low indices. Indeed the conditions of which normalized low coordinate becomes small are carried into each other by conjugation. Thus they are defined over the cubic splitting field with orbit of size three. At any residual point the normalized high coordinate has valuation \(\alpha\). Eliminating it gives the class \((NA)^2\) in the splitting field, since the two high cubes are still small by \(c-a>3\alpha\). This is a cube by §§68 and 70. All four line-cut points therefore suffice for (83).

### 73.2. The first point

In the unramified case §66.2 applies with the leading \(y\)-coefficient replaced by \(\beta'\). The other terms in the \(\gamma\)-cube after removing the pure \(y\) term have positive normalized valuation because \(c>a\), and the displacement bound is now \(2(c-a)/3>0\). Thus the same tangent variation gives the first point. For a ramified triple with integral \(v(A)\), §67 applies in the same way, using \(\beta'\) also in (102). Indeed the mixed terms involving \(\gamma\) have valuation strictly greater than the lower of the effective trace and \(y\) valuations. Section 73.1 applies also when \(m=0\) there.

For fractional \(a\) in the totally ramified case make the following change to §68. Use
\[
        h=\alpha_0^{1/3}(1+\theta^s T),\qquad
        A=A_0\theta^r\alpha_0,\qquad \alpha_0\equiv1\bmod\theta ,
\]
with no initial factor of \(\theta\) in \(h\). Here \(\alpha_0\) is the principal unit of §68 and \(s\) is as there. The three conjugate plane coordinates now agree in reduction. With \(w=3v,\ D=w(\gamma/A)\), the two differences in each of the three low terms of (91) give

\[
                                w(h_0)\ge D+2 .
\]
Keep the ground frame \(h z=\theta U_0+\theta^2 V_0-h_0 y/3\). Normalize
\[
  y=(\beta')^{-1/3}Y,\qquad
     (\theta U_0,\theta^2 V_0)=(A_0\theta^r)^{-1/3}(U,V).
\]
The trace portion of (103) is unchanged except that
\(k=(h_0/3)(A_0\theta^r/\beta')^{1/3}\) has order at least \(2+2D/3\). The two binary coefficients of the final cube there now have orders at least \(1+D/3\), since the trace of each of the two leading powers of the cube root of unity is zero. The total \(Y^3\)-coefficient reduces to one, using \(\beta'\). Thus the forms \(P,Q\) of §68.1 have orders at least \(1+D/3,2+2D/3\) respectively, also for the indicated half-mixed coefficient. After removing \(Y^2 P\) the same \(Q\)-bound holds and the binary cubic agrees with its pure trace portion to order at least \(3+D\).

Consequently the \(Q\)-terms in (104) have orders at least \(6+2D\). The computations in §68.3 now apply, since the binary error has order at least four, and even in the characteristic-two case \(r=2\) only the individual mixed coefficients through order two and the order of the product of the pure coefficients are needed. This gives the same distinguished polynomial of degree one or two. Use its root to give the first point, completing (107) with descent.


## 74. Changing the fixed complementary block with a nonsplit Frobenius

Here is an additional dimension operation at the **same one prime**, for either sign of the excess in §§59–60. It can exhaust a negative excess even if \(u_-=d_-=R_J=0\). In contrast to those sections it changes the previously fixed block \(c_s(A_s,B_s)\). It uses arbitrary old evaluations only and leaves no unknown new rows or columns at the sites of this operation.

Keep §§51–53 and put \(C=\min(g,n/2-1)\). Choose a sign \(s\) and an integer
\[
               0\le h\le \min(z_{s\chi},u_s-[s=+]).
\]
Allocate sites of aggregate capacity at least \(h\), each of capacity \(C\), among the \(N\) embeddings. In any criterion requiring only the unaltered-site analysis of §§46, 50, 54, 59, 60 one may make the following preliminary replacement:
\[
       u_s\mapsto u_s-h,\qquad z_{s\chi}\mapsto z_{s\chi}-h,
                      \qquad d_s\mapsto d_s+h .                     \tag{108}
\]
All other \(u,z,d\) remain as before. The capacity bounds for the subsequent operations must use only the unallocated sites. One may choose which \(h\) directions of \(U_s,Z_{s\chi}\) to remove, excluding \(\eta\), so that any surviving ordinary Jacobian directions of §60 can still be used. This is a simultaneous prescription of a single Frobenius.

### 74.1. Local structure

At a site of size \(a\in[1,C]\), take \(a\) hyperbolic pairs on \(H\) with actions \(1,-1\) as in §50, and no other such eigenvalues. Take letter dimensions \(j_+=j_-=a\) by using two fixed letters and \(a\) even cycles, of lengths \(2,\ldots,2,n-2a\). A cycle length divisible by three is permitted by §59.1. Write \(F\) for this Frobenius with twists indicated on the modules. Use the off-diagonal residual freedom of (71) to require isomorphisms on both signs

\[
      \partial_s:M_s^F\xrightarrow{\ \sim\ }(H_s)_F,\qquad
      \partial_{s\chi}:M_{s\chi}^F
                              \xrightarrow{\ \sim\ }(H_{s\chi})_F ,
\]
where the subscript denotes coinvariants and the connecting maps come from the first sequence of (70). The two source eigenspaces in the underlying \(M\) are disjoint, so the prescriptions are independent. The corresponding maps \((H_{s\chi})^F\to(M_s)_F\) in the second sequence are isomorphisms by duality, with the analogous statement for the other sign.

Consequently \(H_s\to V_s\) and \(M_s\to W_s\) kill unramified cohomology. The maps \(V_s\to M_s,\ W_s\to H_{s\chi}\) give isomorphisms on it. The local Selmer conditions for the two subkernels remain exactly unramified. In fact by the isogeny factorizations they are the preimages of the full first conditions, hence contain the unramified spaces by the preceding calculation. For \(H_s\) use self-duality of \(\nu\) and equality of dimensions with the unramified Lagrangian. For \(M_s\) use the mutual orthogonality for \(b,b^\vee\) and the unramified inclusions in both signs. The old and new local conditions for the two full kernels are still transverse by the reduction argument in §50.1, which did not require the block-diagonal hypothesis for the full kernels.

### 74.2. The altered block

Initially take all other sites inactive. Thus \(A_s,B_s\) do not change. For \(v\in A_s\), \(t\in B_s\), use their unramified readings \(v_F\in(H_s)_F,\ t_F\in(M_s)_F\). Their images in the full modules are coboundaries, and the correction of §50.3 is now nonzero in general. Namely a solution \(v_0\) of \((F-1)v_0=v(F)\) in \(V_s\) projects to \(\partial_s^{-1}v_F\in M_s^F\). The coefficient pairing with \(t\) factors through this projection by (70). The primitive (76) is zero for this block. The change at this site is therefore

\[
                    c\,\langle\partial_s^{-1}v_F,t_F\rangle_M ,
                       \qquad c\in\mathbf F_3^\times.               \tag{109}
\]
There is no dependence on the choice of \(v_0\). The pairing between invariants and coinvariants is perfect even when the letter action has a Jordan block. This calculation uses the unramified corrective cochain of §50.3, so it does not assume arbitrary variation of an unknown spin term.

Prescribe readings only on the chosen \(h\) directions of \(Z_{s\chi}\subset A_s\) and \(U_s\subset B_s\), with their matching lifts in \(T_{s\chi},S_s\). The \(h\) dimensions of each are read isomorphically over these sites. Use zero for the other subkernel readings, including on the opposite sign. These are available by §47.2. The affine-letter mark is locally zero by the two fixed letters, and its full evaluation vanishes by the isomorphism on \(V_+\). Thus (109) adds a perfect pairing of just these \(h\) directions, previously in the two kernels of the block. By (74) this proves (108).

Every surviving row and column has an old lift with zero evaluation in its full coefficient module, and the dimensions just obtained leave no room for additional lifts. This applies also to the original subkernel classes whose unramified readings are nonzero, since these vanish after inclusion in the full modules. By §50.3 the central variation is unrestricted as before on the remaining free entries. In particular the enlarged complementary block uses slots on which the original coefficient pairing is zero, and its known value causes no loss in this variation.

To combine with the stated criteria, the additional sites cut \(A,B\) by the old evaluation kernels as before. Their transversality and reciprocity use only the unchanged subkernel conditions at the sites of (109). On the surviving old subkernel classes the pairing is precisely the restriction of the adjusted block, since the additional sites have block-diagonal Frobenius. One can use the \(h\) new complementary pairs as genuine complementary directions there, with either reading at the additional sites. Prescribe zero evaluation there on each required surviving lift and the usual matching projections for all other readings. The independence over embeddings is §52. Thus the old lift inclusions and (74) give just the asserted new dimensions and projections of §§50, 59 or 60 after (108). As there, the remaining prescriptions use only old-on-old entries, including transpose identities. This verifies the combination without applying a second Chebotarev move to a new marked scalar.

### 74.3. Bounds

For a positive excess \(K\) use \(s=-\) with \(h\le\min(K,u_-)\), so the remaining excess is \(K-h\). With enough sites for (88) the former inequality \(b_+\ge K+1\) can be replaced by
\[
                             b_++u_-\ge K+1 .
\]
For a negative excess \(-L\) use \(s=+\) with \(h\le\min(L,u_+-1)\). In particular \(L\le u_+-1\) suffices if there are enough sites for (108) and one reserved site for the parity move in §54. More generally apply (89) with \(L-h\), adjusting \(u_+\) and counting only the remaining sites. The parity (81) is unchanged. These improvements do not bound arbitrarily large excesses on a single fixed initial field.
