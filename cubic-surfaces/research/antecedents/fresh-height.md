> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Two fresh rows of the alternating height and the marked column

Calculation, 29 December 2026. This is a local programming lemma for the argument of [e8-stop §§50–51](e8-stop.md), conditional on the same geometric, signed, realization and duality inputs. It makes no assertion that the desired secondary direction occurs.

## 1. Data and result

Let O be the Eisenstein integers at three with λ²=−3. Work over the signed field K with a lift of the exterior involution c, with cλ=−λc. Use the polarized lattice and modules of [conductor-audit](conductor-audit.md), and work throughout over K in both signs. Write h for the unimodular Hermitian form with residue β symmetric. Take h linear in its first variable. The λ-coefficient of h gives the additive Weil pairing up to a common unit in the plus ring. Use the conventions for old point signs on the Tate lattice in [e8-stop §50](e8-stop.md). Write s for the sign of X in **point** coordinates on the Tate lattice. The identification with torsion by dividing by λ reverses that sign. Thus s is negative for a positive mark viewed in M=A[λ]. Use s as the base sign. For any g the multiplier on h is the cyclotomic character times the sign, with conjugation of the coefficients at negative g. This follows by evaluating the Weil pairing and the pairing after λ in the first entry.

Suppose no point has been obtained, so the old first mark η is nongenuine. Fix a signed Selmer lift X of η to at least the precision for the computation. The continuous cocycle representatives on K may be chosen with X mod λ literally the label cocycle. We use the residual kernel Γ in [xu_reciprocity §86](xu_reciprocity.md), including the stated finite constants. On Γ write
\[
       f=(\rho-1)/\lambda\bmod\lambda,\qquad
       \xi=X/\lambda\bmod\lambda .
\]
The height assertion requires a lift through the desired fixed precision only. It does not require the chosen lift to be compatible with a further lift on the final field.

Adjoin k fresh genuine points \(T_i\) of sign s and a fresh point \(P^\gamma\) of opposite sign over a prime-to-three extension, with the paired contact copies in [xu_reciprocity §§86.1–2](xu_reciprocity.md). Replace X by \(X+\lambda\kappa(P^\gamma)\) and repeat the final quadratic balance. Use the retained space W and its witnesses. All points and heights are now on the resulting field. Complete the T's to a signed O-basis of free old points. The sign lattice has this basis with opposite points multiplied by λ.

**Row assertion.** Evaluate the alternating form (168) of e8-stop on arguments multiplied by 3 and divide the entries by 9, with surplus precision. At any fixed precision we can prescribe the rows at T against the whole sign lattice subject to alternation, and independently against X. The remaining old matrix retains the bounded nonsingularity adjustment of §50.4 there. This concerns the shallow contribution, preserving the designated primary matrix on W. Extra deep terms must be accounted for separately.

## 2. Residual independence

Work on \(D_0=\ker(f,W)\) inside Γ with cyclotomic readings trivial to every needed finite order. All claimed first readings here are actual additive readings. The map \(T=(\kappa_1(T_i))_i\) is onto \(M^k\) by the fresh contact copies. If a linear combination P of first point columns satisfies
\[
          P+a\xi=\sum B_i T_i\quad\text{on }D_0                    \tag{1}
\]
with arbitrary residue endomorphisms, then each \(B_i\) is scalar. Indeed on the changed contact copy only the designated T has nonzero reading among the T and ξ, and P is radial there. This tests every one of the 84 lines. The scalar follows as in xu_reciprocity §62.1. The remainder is covered by §86.2 there. After subtracting the scalar T's it factors through f, W and possibly ξ. Cyclotomic enlargement is innocuous here by (231) there, multiplying by a cube in the original residual kernel to correct the extra cyclotomic reading. Comparing conjugates forces a=0 since η is nonzero. The remaining Kummer is in W plus torsion. The old radical test and nongenuineness of η make the remaining free combination zero. Thus (1) is possible only for the literal stated combination of the T's.

## 3. Local second differences

At a split shallow Frobenius v in Γ choose \(B=f(v)\) invertible, W readings zero, cyclotomic action trivial to surplus precision. Let x,y be old Kummer columns, permitting X as x. Choose \(dH=h(y\cup x)\) using ordinary and λ-scaled cups, Kummer isotropy and Brauer injectivity. For T against x in the sign lattice the normalized alternating entry uses the real part of
\[
       H(v)+h\big(y(v),\rho(v)(\rho(v)-1)^{-1}x(v)\big),\qquad y=\kappa(T).
                                                                    \tag{2}
\]
Apply (167) with the test multiplied by λ and take the λ-coefficient. Extract the two factors of 3 first, using a primitive scaled from the unscaled cup and an extra digit on the inverse. The simple pole in λ has zero real part, so this is integral.

First consider the columns \(x=\lambda\kappa(P^-)\) for opposite-sign points and x=X. On Γ they are divisible by λ, and we write \(Y=x/\lambda\bmod\lambda\). On \(v,vd,vd^2\), \(d\in D_0\), take weights \(1,-2,1\). The terms H are additive modulo λ and the inverse corrections give the second difference
\[
                   2\beta(T(d),B^{-1}Y(d)).                        \tag{3}
\]
Indeed both leading factors are affine in the exponent with constant B. On the mate this has the same sign. In a common orientation B changes by negation and transport, T(d) by s and transport, Y(d) by −s and transport. The extra coboundary in the conjugation of X contributes zero at d because f(d)=0. The tame weight is unchanged since the scalar and the common primitive cube root both change sign.

These differences span the rows in question. A dependence would give, with \(Y_i=P_i^-+a_i\xi\) allowing arbitrary opposite-sign combinations,
\[
              \sum_i T_i(d)\odot Y_i(d)=0 \quad(d\in D_0).
\]
Here every B occurs by the old zero-witness contacts, and the inverses span all self-adjoints (e.g. xu_reciprocity §87.2). Polarize on d,e with T(e)=0. By surjectivity of T each \(Y_i(e)=0\), so \(Y_i\) factors through T. This is (1) and hence gives the zero dependence.

Next take \(v[d,e]\) minus v, with d,e in \(D_0\). On all first columns of the previous paragraph this changes zero modulo λ. For a same-sign point y′ in the other slot it gives, up to a common unit,
\[
              \beta(T(d),y'(e))-\beta(T(e),y'(d)).                 \tag{4}
\]
Indeed the commutator has linear displacement divisible by \(\lambda^4\) and point readings divisible by \(\lambda^2\), so even with the pole the correction in (2) does not change in real degree zero. The primitive formula on the residual kernel gives (4) and the mate doubles it. A dependence with coefficients \(Y_i\) from same-sign points again gives \(Y_i(e)=0\) when T(e)=0, hence (1) applies. Substitution of its scalar combination into (4) forces that coefficient matrix to be symmetric, using surjectivity on d and e. These are just the relations of alternation.

Both moves preserve the primary matrix on W because the two W inputs vanish throughout and their primitive is additive. They satisfy the ray conditions to full prescribed order: d,e and v fix the requisite roots of unity, so on unit-root characters the second difference and the commutator difference are zero. Implement the latter difference by a triple \(v[d,e],v,v\) with weights \(1,1,-2\). The variant references can have different unrestricted columns, as in [twist_sieve (157)–(158)](../alternative-endpoints/twist_sieve.md). Keep the original detecting references and anchor pairs, and use the same large even number of real copies per variant, prime to three. The choices can depend on the actual finite precision, with a bound independent of tower height at fixed precision. Integer combinations follow by copying a triple or multiplying all its weights by a common integer unit ≡1 mod 3. Lifting the spanning assertion from mod 3 therefore uses just invertibility of a minor over \(\mathbf Z_3\). Subsequent matched drops use identical (2) data across each type, with total weight zero. This proves the prescribed-row assertion before the bounded adjustment on the remaining lattice.

For the remaining genuine submatrix use [e8-stop §50.3](e8-stop.md) after these prescriptions. Take both translating elements zero on all T and linearly trivial to the surplus precision. They may be nonzero on X. Their commutator has zero affine reading on every lift, since two pure translations commute. The central cup difference against T is zero. Thus the marked entries on T and every prescribed genuine entry are unchanged. The alternating additions on the remaining block are the ones there.

For k=2 choose the normalized height on \(T_1,T_2\) equal to \(3^a\), zero on cross terms with all remaining points, and the normalized pairing of X with \(T_1\) a unit. The remaining rank is odd, so the usual all-but-one bounded lengths apply. A marked coefficient below valuation \(2a\) cannot cancel via that genuine height row if additional terms vanish at the same precision. A marked coefficient at valuation \(2a\) can, so this alone does not give termination.
