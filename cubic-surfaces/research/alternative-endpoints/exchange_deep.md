> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 10636–10776*

## 168. A signed matrix for the commutator test

Here is a linear-algebra check of (505)–(506). The construction need not be induced by arithmetic, and requires freedom in the off-diagonal response blocks as well as some diagonal ones.

Use an orthogonal c decomposition into the slope-zero space and two exchanged slope spaces \(P_0,P_+,P_-\), with \(a=(0,1,-1)\). Write \(c(p,u,v)=(c p,v,u)\) after identifying the exchanged spaces isometrically. Let \(T=(T^{(0)},T^{(+)},T^{(+)})\), with each component nonzero and the first of positive sign. Then
\[
 D_2^\perp=L_0\oplus L\oplus L,\qquad
 L_0=(T^{(0)})^\perp,\quad L=(T^{(+)})^\perp .
\]
Suppose \(\dim L_0^+=l-1,\ \dim L_0^-=l\) with \(l\ge2\) even, and \(\dim L=d\ge l+1\) odd. For example one may take \(l=8,d=15\). Take \(w=(p_0,u,-u)\) with nonzero \(p_0\in L_0^-\) and \(u\in L\) nonzero. There is a symmetric c-odd bilinear response on \(D_1^\perp\) with radical exactly \(\langle w,aw\rangle\) and with the commutator radical (506). This formulation uses the full pairings on P to identify \((D_i^\perp)^*\) with \(P/D_i\). The restricted spaces need not be nondegenerate.

First work on \(D_2^\perp\). Choose bases of \(L_0^-\) and L starting with \(p_0,u\) respectively. Take the block matrix
\[
 \mathcal R=
 \begin{pmatrix}
 S_0 & B & -c B\\
 B^\top & S & J\\
 -B^\top c & -J & -S
 \end{pmatrix},                                                \tag{508}
\]
where c on \(L_0\) is the sign diagonal, \(S_0\) is symmetric c-odd of radical \(\langle p_0\rangle\), S symmetric, J alternating, and B has row blocks \(B_\pm\). Give J the adjacent pairs \((1,2),(3,4),\ldots,(d-2,d-1)\) and radical the last vector. Take the rows of \(B_+\) to be dual coordinates \(d,3,4,\ldots,l\) and those of \(B_-\) to be \(2(Ju)^\top\) followed by the rows of \(B_+\). When \(l=2\) the sublist \(3,\dots,l\) is empty. Impose \(S u=-J u\). Then \(B u=0\) and \(B^\top p_0=2J u\), so (508) kills w and \(aw=(0,u,u)\).

On a c-sign \(\epsilon\), applying the commutator of (508) with a to \((p,y,\epsilon y)\) gives zero precisely when
\[
         B_\epsilon y=0,\qquad B_\epsilon^\top p=-2\epsilon J y .
\]
The \(B_\epsilon\) are onto. Thus the kernel has dimension the radical dimension of J restricted to \(\ker B_\epsilon\). On the positive sign this restriction is perfect, while on the negative sign the radical is exactly u. The commutator has the claimed kernel, independently of the remaining choices of S.

The cross pairing of (508) from plus rows to minus columns is
\[
                 \begin{pmatrix}
                    S_{0,+-}&2B_+\\
                    2B_-^\top&2(S-J)
                   \end{pmatrix}.
\]
The row belonging to u is zero. Delete it, the \(p_0\) column and the u column. In the resulting determinant the coefficient of the product of the remaining \(d-1\) diagonal variables of S is \(2^{d-1}\) times the nonzero determinant of \(S_{0,+-}\) with the \(p_0\) column deleted.
 The polynomial is affine in each variable separately, so choose these entries over k to make it nonzero. The left kernel now has dimension one, and the right kernel has dimension two. The passage from \(D_2^\perp\) to \(D_1^\perp\) adds just one positive direction. Pair it with a negative functional vanishing on w but nonzero on the other kernel generator. This extends the response with the asserted radical. The commutator test was computed entirely on \(D_2^\perp\), except that the formula uses a on each input. That space is a-stable by its displayed decomposition, so the extension has no effect on the test.

## 169. The admissibility issue and the exceptional elementary pole

The anchor alternative in §167 does **not** work with the literal old torsion Kummer at two sites (492). Indeed, in \(\pi\) coordinates this unramified Kummer has inertia zero and Frobenius \(b_i T_0\). At a site with \(b_i\ne0\) it violates the graph \(F=b_i I\). Subtracting a global \(x T_0\) does not repair this at two distinct \(b_i\). More generally if there are several commuting scalar columns and the Frobenius matrix of their characters is A, repairing the Kummer by their inflations requires
\[
                         b=A c .
\]
With Y absent the corresponding section equations are \(A e=b e_Z\), which then admit \(e_j=c_j e_Z\). Thus this direct method of killing the last central error is incompatible with the use of that particular repaired Kummer. The algebra of §§167–168 is useful only with a different reason for \(e_Z=0\) or a different source for its discarded vector.

Here is a test without X, Y or the two auxiliary anchors. Keep the cyclic positions, including one with exact word G, the marker, and the first comparisons of §167. The cases of regular H and both nonregular types have \(e_Z=0\). Indeed in the regular H case \(e_G=0\) by that cyclic splitting. In both nonregular types the images of e in the top are zero by the splittings, so \(e_H,e_G\) are in the common kernel and their commutator is zero. The proof of §167 applies in these cases.

### 169.1. The regular G type

Now take regular G, exceptional H. Use the basis \(G e_i=e_{i+1},\ H e_i=\zeta^i e_i\), \(n=\sum e_i\), with \(m,m_1\) as in §164. Subtract a coboundary to kill \(e_G\), permissible by the splitting at G. Then
\[
            e_Z=-g e_H,\qquad e_Z=C\bar n,\qquad
            e_H=C\bar D_H\bar n,\quad D_H=(H-1)/\pi .
\]
The last formula follows from (493), since \(D_H\) is integral. These equations are compatible because \(g\bar D_H\bar n=-\bar n\). More explicitly the cocycle
\[
                w_\gamma=(R_\gamma n-n)/\pi
\]
is integral and \(e=C\bar w\) on all three generators. Its residual class for \(C=1\) is not a coboundary because \(\bar Z=1\). It nevertheless splits at every cyclic support under discussion. In fact at \(J=H^\alpha G Z^c\),
\(\bar w_J=\alpha\bar D_H\bar n+c\bar n\in gV\), the image of \(\bar J-1\).

To match this class with (505), normalize the old torsion Kummer by
\[
                     \kappa=d\widetilde T_0/\pi\bmod\pi .
\]
Use the rational corrected cochain p and let \(z=p-(\widetilde C/\pi)\widetilde T_0 w\). This is integral and its residual differential is \(-C\kappa\cup\bar w\), with the usual tensor action. Since \(m\bar w=0,\ m_1\bar w=-a\), the two digits give
\[
       q=m\bar z,\quad q_1=m_1\bar z+C a\kappa,\qquad
       d q=0,\quad d q_1=-b\cup q-C a\cup\kappa .               \tag{509}
\]
Here the product \(a\kappa\) is pointwise, so its differential is \(-a\cup\kappa-\kappa\cup a\). In particular the top is a genuine first class even though the full integral Weyl cochain may not be closed.

At a cyclic site \(J=H^\alpha G Z^c\), the correction on inertia is killed by the norm of J. Thus \(q(I)=0\) by (490) and the regular reduction of J. Also
\[
        g\bar z(F)=C f T_0 \bar w_J,\qquad
        q(F)=-C\alpha f T_0,\qquad q_1(F)=C(c-\alpha) f T_0 .
\]
Use \(\bar D_H\bar n=-(g+g^2)e_0\) and \(\bar n=g^2e_0\). At the marker the correction cancels from the exact equation since \(\pi w_H=(H-1)w_Z\). Consequently \(q(F_M)=q_1(I_M)\). Testing against U kills \(q(I_M)\) as in §167.

Under (505), \(q+C\eta\) is thus in W and has zero inertia at every mixed site, so is in U. In particular the prescribed vector (505) is exactly the one needed to absorb the exceptional pole in this case. The first linear step reduces the remaining case to \(C\ne0\) and
\[
                              q=u-C\eta,\qquad u\in U .
\]
One needs more than an old obstruction on \(\eta\) alone. Equation (509) is a mixed derivative with a term involving the torsion cocycle. A scalar projection of the rational cochain has not furnished an ordinary lift of \(u-C\eta\) to the next vertical digit.

## 170. Trading marker rank for the final pole

One variation of §§167–169 really does exclude all four types at the first level, at the price of the parity needed for the usual point input. Here are the precise conditional implications. Keep the three cyclic slopes and exact G position as in §169. Use
\[
 W=U\oplus\langle A,B\rangle,\qquad
 E:U\simeq M',\qquad M=M'\oplus k T_0,
\]
where M is the marker space, \(M'\) is nondegenerate for \(\beta\), and the last decomposition is **linear**. The isotropy of \(T_0\) forbids using an orthogonal decomposition. As before \(EA=T_0,EB=0\), U is strict at the cyclic positions and \(D A=-E^\top\beta T_0,\ D B=0,\ D|_{U\times U}=0\). We do not need the kernel hypothesis on \(\Omega\). Use the actual unramified torsion Kummer \(\kappa\) with \(E\kappa=0\) and cyclic \(F=w\) satisfying (501).

Assume the relaxed old response with marker Frobenius zero has the form
\[
 F\in T^\perp,\qquad I\bmod kT=R'F,\qquad
 R':T^\perp\longrightarrow P/kT,\qquad R'^\top=R'.
\]
Any class with arbitrary marker readings can have marker Frobenius removed by subtracting a member of W. Its cyclic readings therefore satisfy \(I=R'F\bmod D_1\). Marker inertia is determined by testing against W since \(E(W)=M\), and is zero for \(F\in D_1^\perp\). In particular \(R'w=0\). Put
\[
                 K'=[R',a]:D_1^\perp\longrightarrow P/D_1 .
                                                               \tag{510}
\]
It is well-defined as \(aD_0\subset D_1\) for \(D_0=kT\). Suppose it is invertible.

For regular H with exceptional G, both marker readings vanish, and \(aF=aI=0\). Hence \(F\in D_1^\perp\) and \(K'F=0\), which gives \(F=0\). The class is in W with \(E=0\), and is thus in \(kB\). For regular G with exceptional H, use (509) first. The marker inertia vanishes by the testing assertion and (501), since \(F=-Ca w\) is orthogonal to both T and \(aT\). Moreover \(I=0\), so
\[
        C K'w=C R'a w=0\bmod D_1 .
\]
Since w is nonzero this forces \(C=0\). The regular G argument of §166.1 now gives a class in U and then zero by the nondegeneracy of \(M'\). For a nonregular one-dimensional top the equation on U gives
\[
           -E^\top\beta\, c T_0
                     =-E^\top\beta\,(Eu+c T_0)
\]
for \(q=u+cA+bB\). Again \(u=0\).

For the two-dimensional top, the marker readings of \(q_h\) vanish. Therefore \(F_h\in D_1^\perp,\ I_h=R' F_h\bmod kT\). The less precise \(I_g=R' F_g\bmod D_1\) suffices for the other class. Equations (507) imply \(K' F_h=0\), whence \(F_h=0\) and \(q_h\in kB\). This excludes generation in all four cases.

Here is the parity cost. Suppose the response describes the entire relaxed space, each vector of \(T^\perp\) is attained at marker Frobenius zero, and \(R'\) is c-odd for the usual signs. The ordinary space unramified on the cyclic sites and marker has dimension
\[
        \dim U+\dim\ker\left(R':D_1^\perp\longrightarrow P/D_1\right)
             \equiv \dim M-1+\dim P-2 \pmod 2 .
\]
Indeed the image in cyclic Frobenii is exactly that kernel by adjusting with W. The restricted \(R'\) is symmetric and pairs opposite signs, so has even rank. With one old torsion dimension, if the primitive parity count uses the ordinary dimension minus one plus the marker dimension, its value is \(\dim P\bmod 2\). In this count the character of \(\langle G,Z\rangle\) is nontrivial on Z and trivial on G. At a nonzero slope inertia intersects this subgroup trivially. At slope zero exactly two out of the three H sheets see ramified characters, giving an even correction. The marker is a single inert sheet in the H extension. But (510) is alternating, forcing \(\dim P-2\) even for invertibility. Thus under that parity input, the test does not guarantee a primitive point. The parity computation here assumes the usual comparison of the primitive multiplicity with the ordinary count and the indicated ramified local shifts. It is not an independent parity theorem.

In particular simply making \(E|_U\) miss the line of \(T_0\) cannot repair the failure of §169 while keeping this invertible test and odd primitive parity. No arithmetic realization is asserted.

## 171. The extra derivative required if the parity defect is restored

In the two-dimensional top case one can take the explicit lattice with basis \(1,u=h^2/\pi,r=h\), \(h=H-1\), in the polynomial model of §163.3. In this basis \(H\) preserves the constant-term functional m exactly, and \(G(h)=\zeta^{-1}(1+h)-1\). For \(H^aG^b Z^c\) one obtains
\[
             m R=m+\pi(c m-b m_r+b^2 m_u)\pmod{\pi^2}.
\]
Consequently, in addition to (507), the coefficient \(\widetilde q_h=m p\) has to satisfy
\[
  d\widetilde q_h/\pi
             =-c\cup q_h+b\cup q_*-b^2\cup q_g\pmod\pi .
\]
This uses the old differential on the left. The cocycle check on the right uses \(d c=b\cup a\) and \(d q_*=-a\cup q_h-b\cup q_g\). The marker condition gives \(\widetilde q_h(F_M)=0\) exactly with the prescribed marker equation. A second involution fixing \(\pi\) and negating the central coordinate could separate the two sides on some test rows **if** the \(q_h,q_g,q_*\) could be chosen of compatible signs including their prescribed local conditions. It need not preserve the selected central eigenspace, and these signs and the parity input have not been supplied. Thus no replacement for the failed invertibility test of §170 follows here. This closes the Weyl investigation for now.
