> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 13366–13413*

## 223. A conditional cyclic variation for the earlier two-orientation approach

This calculation is independent of the fixed-pair argument in §222. It addresses a possible second entry in quartic_centralizer §§172–173 and related variants. It does not solve the remaining gluing case there. Use the local, compact-trace and isolated-translation hypotheses of arithmetic_actuator §§27.3,45 for the words below. The regular-source assertions in those sections are separate arithmetic requirements.

Write \(a=\gamma T_0\) for a nontrivial residual cyclic inflation, with \(\gamma\) additive through the residual group and \(T_0\) invariant. Let b be a mobile ordinary class. Assume first x lifts U,V exist with
\(dU=-x\cup a,\ dV=-x\cup b\).
A letter I is blank for a and b if it acts trivially on the full old Tate module and both first readings vanish. Require \(x(I)=1\) and vanishing of all other first readings treated as strict. For every g put
\[
 C_g=[I,g],\qquad
       u_g=U(C_g)=(1-\rho(g))U(I)+\gamma(g)T_0 .                 \tag{601}
\]
Indeed the cocycle for U together with a has upper-right action \(x(g)\rho(g)\), and evaluating the commutator gives (601). The old Tate action, the first readings and x all vanish on \(C_g\), where a trivial linear action is understood. Not all \(u_g\) vanish, since otherwise \(a(g)=(\rho(g)-1)U(I)\). If a blank h-inertia with zero old action is available, one may require h(g) zero by multiplying g by its powers.

### 223.1. A second pure x coefficient

Choose \(g_i\) and isolated letters \(m_i\) with \(b(m_i)=v_i\), killing x, h, the old Tate image and all other designated mobile readings. Let
\[
                 W=\prod_i[C_{g_i},m_i].
\]
This word has zero first readings and zero lift readings and is invisible in the two-step deck. On a primitive of the closed cochain
\[
           S=\beta_*(U\cup b-a\cup V-(xa)\cup b)
\]
of arithmetic_actuator (136), the jump up to the fixed sign is
\(\sum_i\beta(u_{g_i},v_i)\).
Indeed all actions on the two outer letters are trivial and \(a(m_i)=0\); the reversed bilinear evaluation leaves precisely this entry. Impose
\[
             \sum_i(1-\rho(g_i)^{-1})v_i=0.                    \tag{602}
\]
The jump reduces to \(\sum_i\gamma(g_i)\beta(T_0,v_i)\), still arbitrary. If this functional vanished under (602), it would factor through the left side via a functional \(\beta(B,-)\) on M. Thus \(\gamma(g)T_0=(1-\rho(g))B\) for every g, a contradiction. The constrained prescription can be made with finitely many letters by finite dimensionality. Primitive first-cup readings are unchanged by W since the inner letters \(C_g\) have zero first readings.

Here is the local-column check needed when the linear action of g is nontrivial. Over the scalar field of arithmetic_actuator §45.3 the outer letters are in the absolute group of that field, so W is invisible there. Over the field \(E_0\) of all first letters and the roots of unity, if I is an inertia word there, the protected column is a sum of double differences
\[
             (1-m_i)(1-\chi_{\rm cyc}(g_i)g_i)B_I .
\]
This follows by applying (121) to conjugates without the cyclotomic power correction, and using that \(m_i\) fixes the prescribed roots. This expression is supported at translates of the blank where the first letters vanish. On projection to a first lift with module
\[
      L_c(g)=
      \begin{pmatrix}\rho(g)&-c(g)\\0&1\end{pmatrix}
\]
for a first letter c, the Shapiro reindexing of a transported column uses inverse translates on the coefficient vector. The residual product on that vector is then \((1-L_c(g_i)^{-1})(1-L_c(m_i)^{-1})\). Its sum is zero by (602) for b and by isolation for the other inputs. With a direct action convention in the nonreversed order the product already vanishes by the bottom row. Thus this use of nontrivial linear g is compatible with the two protected projections. If more than one representative I is used, impose (602) separately at each.

The residual projection can use the coefficient vector \((U(\tau),1)\) in \(L_a\) when the common reference \(\tau\) is blank, \(x(\tau)=1\), but \(U(\tau)\ne0\). In fact the double-difference check is independent of this top component. The prescribed new raw Frobenius and inertia are then \((-U(\tau),-1)\) and \(e_i(U(\tau),1)\), so the old lift plus its correction is pure at the new places. The analogous choice works for V. The local terms in the quadratic cancellation of arithmetic_actuator §45.1 have a zero first letter on the blank and additional sites. For the sign transports one must use the same translated coefficient vectors at the mates. Subject to the other hypotheses there, this gives an opposite-c-sign, equal auxiliary-sign variation of \(D_x^2(a,b)\) with the old first primary unchanged. It gives no control of a second coefficient with two immobile inputs.

### 223.2. A first coefficient at an unramified central test

In the variant with a paired position \(I_q=Y,\ F_q=X^J,\ 3\mid J\), suppose \(a\) is zero on the Frobenius reference and consider the signed sum of its first x derivative against the reading of a mobile class m of **the same** c sign. The old scalar x is zero locally modulo three. For a blank I with \(h(I)=0\), changing that Frobenius by \(C_g\) with \(h(g)=0\) preserves the two-step deck action, old Tate action and old first readings. It preserves additive tests over the ground field with \(\mu_3\) by being a commutator. It changes \(U(F_q)\) by \(u_g\) at a residual-trivial reference. Choose \(m(F_q)\) pairing nontrivially with this vector. In the derivative of the signed local product the derivative of m is multiplied by zero. With conjugate weights opposite the two terms add, since U has the opposite c sign to a. The resulting variation is nonzero. For the original pair of *opposite* signs this first variation cancels by the same calculation. This argument presupposes that q can be selected after the first lifts and that remaining higher scalar or old-local prescriptions admit this Frobenius change. If a first lift is defined only modulo ordinary classes, its effect on the entry has to be accounted for or annihilated before using this variation.
