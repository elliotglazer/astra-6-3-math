# Pure kernels without weakly Löwenheim–Skolem cardinals after one set forcing

ZFA here has Foundation, Separation and Collection, and its atoms form a set. Choice is omitted. Subsets and the target objects \(X\) below are sets. The kernel of a model of ZFA consists of those objects whose transitive closure, including the object itself, meets no atom.

**Theorem.** Let \(M\) be the least countable transitive model of ZFC. There is a countable transitive model \(N\) of ZFA whose atoms form an amorphous set \(A\), with
\[
\operatorname{Ker}(N)=M.
\]
Every set-forcing extension of \(N\) in which \(A\) is well-orderable has a pure kernel satisfying ZF with no weakly Löwenheim–Skolem cardinals. In particular this holds after forcing with the finite partial injections from \(\omega\) to \(A\).

The construction works over any countable transitive model of ZFC with a definable set-like global well-order. The least one is of the form \(L_\delta\), since its constructible universe is itself a transitive model of ZFC.

## 1. A persistent obstruction

Say that a set \(X\) separates a sequence \(\vec P=(P_n)_{n<\omega}\) of pairwise disjoint two-element sets if there is a map
\[
f:\bigcup_{n<\omega}P_n\longrightarrow X
\]
which is nonconstant on infinitely many \(P_n\). Consider the following single assertion \(\Phi\) in the language of ZFA.
\[
\forall X\ \exists\vec P\quad X\text{ does not separate }\vec P.
\]
The weaker assertion that the union fails to inject into \(X\) would suffice.

**Lemma 1.** Set forcing preserves \(\Phi\).

**Proof.** Suppose \(W\models\mathrm{ZFA}+\Phi\), \(Q\in W\) is a forcing poset and \(G\) is generic. Use ordinary names which are atoms or sets of name-condition pairs as in [Yao, Definition 21](https://arxiv.org/pdf/2212.13627#page=12). For \(X=\dot X^G\) a set put \(D=\operatorname{dom}(\dot X)\). Choose \(\vec P\) in \(W\) which \(\mathcal P^W(Q\times D)\) does not separate. Let \(C=\bigcup_nP_n\).

Given any \(f=\dot f^G:C\to X\), form in \(W\) the map
\[
a\longmapsto S_a
 =\{(q,\sigma)\in Q\times D:
       q\Vdash\langle\check a,\sigma\rangle\in\dot f\}.
\]
If \(f(a)\ne f(b)\), choose \(\sigma\in D\) with \(\sigma^G=f(a)\). The truth lemma gives \(q\in G\) with \((q,\sigma)\in S_a\). This pair cannot belong to \(S_b\). Thus \(f\) can only separate pairs separated by the ground-model map. That map separates just finitely many. This uses neither a sequence of choices nor the maximum principle. \(\square\)

In this argument ordinary forcing over ZFA requires only the familiar set-forcing theorem. For clarity, atoms evaluate to themselves, the atomic relations are defined by the usual name recursion with atom equality as a base case, and the existential clause uses density of conditions with a name witnessing the assertion. Collection is preserved by collecting witnesses in the ground for the set of pairs consisting of a potential argument name and a strengthening that already forces an instance for some witness name. Such conditions are dense below any condition forcing existence. For Power Set every subset of \(\dot X^G\) has a name contained in \(D\times Q\), by using the conditions forcing membership. For Separation require that a condition forces both membership in \(\dot X\) and the desired formula. The remaining elementary axioms follow by the usual name operations. No new atoms appear.

**Lemma 2.** If \(W\models\mathrm{ZFA}+\Phi\) and its atoms are well-orderable, then \(\operatorname{Ker}(W)\models\mathrm{ZF}+\Phi\), and this kernel has no weakly Löwenheim–Skolem cardinals.

**Proof.** The kernel is transitive and satisfies ZF by relativization. A well-ordering of all atoms gives an injection \(e\) of the atoms into an ordinal. By recursion on any set-sized transitive domain there is an injective pure encoding
\[
c(a)=\langle 0,e(a)\rangle\quad(a\text{ an atom}),\qquad
c(x)=\langle 1,c[x]\rangle\quad(x\text{ a set}).
\]
For a pure target \(X\), take a witnessing sequence \(\vec P\) in \(W\) and replace each \(P_n\) by \(c[P_n]\). The resulting sequence is pure. A separating function in the kernel would give one in \(W\) by composition.

Now work inside the kernel. In [Usuba's Definition 1.1(1)](https://arxiv.org/pdf/2004.01515#page=1), a weakly Löwenheim–Skolem cardinal \(\kappa\) is uncountable and for every \(\gamma<\kappa\), \(\alpha\ge\kappa\), \(x\in V_\alpha\), there is \(Y\prec V_\alpha\) containing \(x\) and including \(V_\gamma\), with transitive collapse in \(V_\kappa\). Choose \(\vec P\) for \(X=V_\kappa\), take \(\gamma=\omega\) and \(\alpha\) sufficiently large, and apply this property to \(x=\vec P\). Then \(n\in Y\) and \(P_n\in Y\) for every \(n\), and elementarity puts both members of each pair in \(Y\). The collapse map would inject their union into \(V_\kappa\), a contradiction. \(\square\)

It remains to obtain \(\Phi\) in a model with the prescribed kernel. We first use auxiliary atoms. In §5 we make the entire set of atoms amorphous.

## 2. A symmetric class forcing over the specified kernel

We adapt the tree and localization argument of §§4–5 of *Amorphous atoms and the genericity of HOD over the pure kernel*. The ground here is \(M\) itself. No preliminary class extension is needed.

In \(M\) fix formal names for a stock of atoms \(B=\{b_i:i<\omega\}\). At each ordinal height \(\beta\) use the live nodes
\[
I_\beta=\{(i,u):i<\omega,\ u:\beta\to\omega,\ 
             \{\gamma:u(\gamma)\ne0\}\text{ is finite}\},
\]
ordered by restriction with the first coordinate retained. Identify the roots with the corresponding labels \(b_i\). Each node has infinitely many immediate successors. At height \(\beta+1\) take as rows
\[
J_{\beta+1}=I_{\beta+1}\ \dot\cup\
        \{e_{\beta,n,j}: n<\omega,\ j<2\}.
\]
The extra rows are separate symbols with neither parents nor children. The columns for each such level are \(I_\beta\). Let \(\mathbb P\) consist of the finite partial binary functions on
\[
\bigcup_{\beta\in\operatorname{Ord}^M}J_{\beta+1}\times I_\beta ,
\]
ordered by reverse inclusion. Write \(\mathbb P_{\le\eta}\) for the set forcing keeping only rows of height at most \(\eta\). By countability choose a class generic filter \(H\) meeting every dense subclass definable in \(M\) with set parameters. Such a filter can be chosen through any given condition. Each restriction is generic for the corresponding set forcing.

Use finite products of the following permutations.

* Permute finitely many roots, permuting the atom names accordingly.
* Permute finitely many live children of a live node.
* Interchange the two extra rows for a single \((\beta,n)\).

Root and sibling moves act on the live descendants by preserving all later labels. They fix the extra rows. In addition, allow flips of the bits on any finite set of coordinates. Thus an action \(g=(\pi,F)\) first permutes endpoints and then flips bits on \(F\) wherever the resulting condition is defined.

For a finite set \(E\) of nodes and extra rows, let \(G_E\) consist of the actions whose permutation fixes \(E\) pointwise and whose flips have no row in \(E\). These subgroups form a normal filter base. Indeed, for \(g=(\pi,F)\) enlarge \(\pi E\) by the two endpoints of each coordinate of \(F\), obtaining \(E'\). For \(h=(\rho,K)\in G_{E'}\) we have \(\rho F=F\), so the flip set of \(g^{-1}hg\) is \(\pi^{-1}K\). Hence \(G_{E'}\subseteq gG_Eg^{-1}\).

Use set-sized names, including the tagged atom names. A name is symmetric if some \(G_E\) fixes it, and hereditarily symmetric if this holds throughout its name tree. All notions here are first-order definable in \(M\) using finite codes for actions. Denote the interpreted hereditarily symmetric universe by \(N_0\). Every set of names uses forcing coordinates of bounded height by Replacement. An orbit of a name under any one of these definable classes of actions is a set, since its name rank and a common bound on coordinate heights are preserved. This also holds for orbits of name-condition pairs.

### Forcing, Separation and Collection

For atomic formulas use ordinary forcing on a bounded initial segment containing the names, projecting the condition to that segment. This is independent of the bound by the product factorization and the absoluteness of atomic formulas. Define \(p\Vdash_s\varphi\) for each fixed formula by recursion, treating conjunction directly, negation by the absence of an extension forcing the opposite, and an existential quantifier by density below \(p\) of conditions forcing an instance with a hereditarily symmetric name. All clauses are definable over \(M\) for each fixed formula. The usual induction gives monotonicity and equivariance under the actions. It also gives the truth lemma. For negation the generic meets the dense class deciding the subformula, and for existence it meets the definable dense witness class below any condition forcing existence. A true instance has an interpreted name and the inductive truth lemma applies to it. In particular incompatible assertions cannot be forced by compatible conditions, since a common extension lies on some generic.

Every definable dense class of conditions below a given condition has a set-sized predense antichain there. In the background global well-order repeatedly choose the first condition of the class incompatible with those previously chosen. If the construction lasted for \(\omega_1^M\) steps, definable recursion and Replacement in \(M\) would produce a set of \(\aleph_1^M\) pairwise incompatible finite binary functions. The finite \(\Delta\)-system lemma followed by thinning to constant root values rules this out. Thus the procedure stops, and density gives predensity. Witness names for chosen conditions can be taken least in the same well-order.

For Separation on \(\dot x^H\), for each \((\sigma,q)\in\dot x\) take such a deciding antichain below \(q\) for the formula at \(\sigma\). Collect \((\sigma,r)\) for the positive decisions \(r\) and close the resulting set of pairs under a stabilizer of \(\dot x\) and the parameters. This gives a set-sized hereditarily symmetric name. Every added pair still forces membership and the desired formula. The original antichains ensure that the evaluation contains every desired member.

For Collection fix \(p\in H\) forcing totality of a relation on \(\dot x\). For each \((\sigma,q)\in\dot x\) with \(q\) compatible with \(p\), take a predense antichain below \(p\cup q\) of conditions forcing the relation at \(\sigma\) with a named witness. Such conditions are dense by totality and the truth lemma through any stronger condition. Select the witnesses as above and collect them by background Replacement. Close this set of names under a stabilizer of \(\dot x\), the parameters and \(p\), including the endpoints of \(p\) in the support. Put all the resulting names under the top condition. Its evaluation contains a suitable witness for each actual argument. Extra elements cause no problem for Collection and can be removed by Separation.

The interpreted universe is transitive, all the atoms form a set by the invariant name for \(B\), and check names give the pure ground sets. Extensionality for sets and Foundation are inherited. Pairing and Union use the usual equivariant name operations, with compatible conditions joined by taking their union. Power Set and the kernel identification require a separate argument.

## 3. Localization

For a finite support \(E\), let \(T_E\) be all live initial segments of live members of \(E\), including the members themselves. Suppose \(E\) supports \(\dot z\), and \(\dot d\) has a finite support \(F\) through height \(\eta\). Define
\[
K(E,\eta)=\{(s,t):s\in E\cap J_{\beta+1},\quad
                    \beta>\eta,\quad t\in I_\beta\cap T_E\}.
\]
This is finite. Each of the finitely many protected rows has at most \(|E|\) marked columns.

**Lemma 3.** Suppose \(p,q\) agree on common coordinates through row height \(\eta+1\) and on common coordinates in \(K(E,\eta)\). They cannot force opposite answers to \(\dot d\in\dot z\). When \(\dot d=\check d\) for pure \(d\in M\), the same holds without any initial segment if we include in \(K\) the marked coordinates at *all* row heights.

**Proof.** Put \(S=E\cup F\). We move every live column endpoint of \(p\) outside \(T_S\) away from the column endpoints of \(q\), using a live tree permutation fixing \(S\) pointwise.

For each of the finitely many columns to move, consider the shortest prefix outside \(T_S\). It is a root or has successor height. Indeed, at a positive limit, if every proper prefix extends to a member of the finite set \(S\), one fixed member of \(S\) extends cofinally many of those prefixes, and so extends the limit prefix too. Distinct shortest free prefixes are incomparable. At each parent in this finite list swap the indicated children with distinct fresh siblings whose cones meet no live endpoint of \(p,q\) and no member of \(S\). Use the analogous exchanges among roots. The chosen fresh cones avoid the paths of all the other moves. This takes only finitely many allowed tree moves and requires no pointwise stabilization of whole levels.

Let \(\pi\) be the resulting permutation. Any remaining common coordinate of \(\pi p\) and \(q\) in a protected row \(s\in S\) has a column \(t\in T_S\), so both endpoints were already fixed. In rows through height \(\eta+1\) there is no disagreement by assumption. In a higher protected row we have \(s\in E\) and \(t\in T_E\), so the coordinate is in \(K(E,\eta)\). Flip exactly the finitely many remaining disagreements in unprotected rows. This action is in \(G_S\) and makes the image of \(p\) compatible with \(q\). Equivariance proves the claim. For a pure check name take \(F=\varnothing\) and use the same argument with all protected rows included in \(K\). \(\square\)

**Power Set.** Fix a name \(\dot x\) for a set. Let \(D\) be the full orbit closure of its domain names. This is an invariant set in \(M\) consisting of hereditarily symmetric names. Choose \(\eta\) bounding a finite support for each \(\dot d\in D\). This uses only background Replacement and its definable well-order. If \(\dot z^H\subseteq\dot x^H\) and \(E\) supports \(\dot z\), put \(K=K(E,\eta)\) and \(k=(\bigcup H)\restriction K\). The finite assignment \(k\) belongs to \(M\). Define
\[
\widehat z=\{(\dot d,p\restriction{\le\eta+1}):
   \dot d\in D,\ p\in\mathbb P,\ 
   p\restriction K\subseteq k,\ p\Vdash_s\dot d\in\dot z\}.
\]
This is a set by Separation on \(D\times\mathbb P_{\le\eta+1}\). Crucially, it is supported by the original \(E\). The group \(G_E\) fixes all coordinates of \(K\) and preserves their bits, and restriction to the indicated levels commutes with every action. Thus \(\widehat z\) is hereditarily symmetric even if the support itself uses higher rows.

Every actual member of \(\dot z^H\) has a name in \(D\) and by the truth lemma appears in \(\widehat z^H\). Conversely if an included name had value outside \(\dot z^H\), a condition in \(H\) forcing nonmembership would agree with its witnessing condition on common low coordinates and on \(K\), contradicting Lemma 3.

The set in \(M\) of all hereditarily symmetric names contained in \(D\times\mathbb P_{\le\eta+1}\) is invariant. Put them all under the top condition and use Separation in \(N_0\) to retain just the evaluated sets included in \(\dot x^H\). The preceding argument gives precisely the internal power set. This completes the verification of ZFA in \(N_0\).

**Kernel.** If \(\dot z^H\subseteq X\in M\) with \(X\) pure, use the second part of Lemma 3. Take \(K\) over all protected rows and again take the actual finite \(k\). Then
\[
\dot z^H
=\{d\in X:\exists p\in\mathbb P\
       (p\restriction K\subseteq k\ \land\ p\Vdash_s\check d\in\dot z)\}\in M .
\]
Every interpreted object has rank bounded by the rank of a set-sized name in \(M\). Induction on rank, taking a ground rank segment for \(X\), now gives \(\operatorname{Ker}(N_0)=M\).

## 4. Pairs at unbounded heights

Define names \(\dot x_s\) recursively. At roots use the corresponding atom names. For \(s\in J_{\beta+1}\) and finite \(D\subseteq I_\beta\) let
\[
\dot Y_{s,D}
=\{(\dot x_t,\{((s,t),1\mathbin{\oplus}\mathbf 1_D(t))\}):t\in I_\beta\},
\qquad
\dot x_s=\{(\dot Y_{s,D},1_{\mathbb P}):D\in[I_\beta]^{<\omega}\}.
\]
Thus \(\dot x_s\) is the class of a row modulo finite changes. For a live \(s\) of positive limit height \(\lambda\), use the canonical name for the sequence of the \(\dot x_{s\restriction\gamma}\), \(\gamma<\lambda\). Each fixed initial stretch of the recursion is available in \(M\).

For \(g=(\pi,F)\) put \(F_u=\{t:(u,t)\in F\}\). Induction gives literal equalities of names
\[
g\dot Y_{s,D}=\dot Y_{\pi s,\pi[D]\triangle F_{\pi s}},
\qquad g\dot x_s=\dot x_{\pi s}.
\]
At a limit use that tree moves respect restriction. These are hereditarily symmetric names, with supports \(\{s\}\cup D\) and \(\{s\}\) respectively. In every generic the values at each one height are pairwise distinct. At successors, for distinct rows and any \(m<\omega\), the conditions making them disagree on at least \(m\) columns are dense. Distinctness of the preceding live values implies that the corresponding classes modulo finite differences are disjoint. At a limit distinct paths already differ at some earlier restriction.

For each \(\beta\), set
\[
P^\beta_n=\{x_{e_{\beta,n,0}},x_{e_{\beta,n,1}}\},
\qquad C_\beta=\bigcup_{n<\omega}P^\beta_n.
\]
The sequence has an empty-support name and belongs to \(N_0\).

**Lemma 4.** \(N_0\models\Phi\).

**Proof.** Let \(X=\dot X^H\) be a set in \(N_0\). Choose \(\beta\) such that \(\beta+1\) exceeds every row height appearing anywhere in the name tree of \(\dot X\). We show that \(X\) does not separate \(\vec P^\beta\).

Fix \(f=\dot f^H:C_\beta\to X\), with a finite support \(E\) for \(\dot f\). Take any \(n\) with neither \(s_j=e_{\beta,n,j}\) in \(E\). If \(f(x_{s_0})\ne f(x_{s_1})\), choose \(\sigma\in\operatorname{dom}(\dot X)\) such that \(\sigma^H=f(x_{s_0})\). Take \(p\in H\) forcing functionality, the inequality, and \(\dot f(\dot x_{s_0})=\sigma\).

Interchange \(s_0,s_1\) and then flip exactly the disagreements between the resulting condition and \(p\) on their common domain. These flips occur in the two displayed rows only, even if \(p\) mentions both. The resulting \(g\in G_E\) fixes \(\dot f\). It fixes \(\sigma\) because it acts only on the extra rows above the chosen bound and leaves all atoms fixed. Yet \(g\dot x_{s_0}=\dot x_{s_1}\), including after the flips. Thus \(gp\) forces \(\dot f(\dot x_{s_1})=\sigma\) and is compatible with \(p\), a contradiction. All possible exceptions lie among the finitely many indices marked by \(E\). \(\square\)

Together with Lemmas 1 and 2 this already proves the theorem without the amorphousness requirement.

## 5. Amorphous atoms

The following variant of §6 of *Amorphous atoms and the genericity of HOD over the pure kernel* suffices because the transfer needs no internal definition of the original atoms.

Inside \(N_0\) use the Boolean group \(L=([B]^{<\omega},\triangle)\). Form a universe \(U\) with the old atoms \(B\) and a new disjoint set of atoms \(A=\{a_h:h\in L\}\). Use the hierarchy with distinct tags for old atoms, new atoms and sets interpreted in \(N_0\). More precisely the codes of the first two kinds are \((0,b)\) and \((1,h)\), and the set codes are \((2,z)\) for sets \(z\) of earlier codes. The membership of a code in \((2,z)\) is its membership in \(z\). This interpretation satisfies ZFA by the axioms in \(N_0\) with formulas relativized to the definable class of codes. In particular the internal subsets of a coded set correspond to the subsets of its member codes in \(N_0\). Externally identify these objects with their transitive realization using the two stocks of atoms. The part involving only the old atoms is exactly \(N_0\), by recursion in both directions on set-sized transitive domains. The labeling \(h\mapsto a_h\) belongs to \(U\).

In \(U\), for each \(b\in B\) write
\[
T_b(a_h)=a_{h\triangle\{b\}}.
\]
Act by all finitary permutations of \(A\), fixing every old atom. A support consists of finite sets \(S\subseteq A\) and \(F\subseteq B\). Its stabilizer fixes \(S\) pointwise and commutes with \(T_b\) for every \(b\in F\). These subgroups generate a normal filter. Indeed, for finitary \(\rho\), each \(\rho T_b\rho^{-1}\) differs from \(T_b\) on a finite set \(D_b\). Requiring a permutation to commute with \(T_b\) and to fix \(D_b\) and \((\rho T_b\rho^{-1})[D_b]\) pointwise entails that it commutes with \(\rho T_b\rho^{-1}\). Enlarge the transported point support accordingly for all \(b\in F\).

Let \(N\) consist of the hereditarily supported objects in \(U\) whose transitive closures, including themselves, contain no old atoms. This is a transitive model of ZFA. The class is definable in \(U\) and invariant. Separation inside it uses the supports of the parameters and domain. For Collection first use Collection in \(U\) with the formula relativized to \(N\). Discard any extraneous objects outside \(N\) and close the remaining witnesses under the stabilizer of the parameters and domain. The resulting set is hereditarily supported and involves only the new atoms. For Power Set restrict the ambient power set to the members of \(N\). It has the support of the given set. The elementary axioms follow by the corresponding supported constructions, and \(A\) is invariant. Pure objects are fixed hereditarily, so
\[
\operatorname{Ker}(N)=\operatorname{Ker}(U)=\operatorname{Ker}(N_0)=M.
\]

To see that \(A\) is amorphous, consider a subset of \(A\) with support \((S,F)\). The subgroup \(K\) of \(L\) generated by \(\{\{b\}:b\in F\}\) is finite. Discard the finitely many cosets of \(K\) meeting \(S\), identifying labels with atoms in \(U\). On the remaining cosets the stabilizer is transitive. Translations within one coset and equivariant exchanges of two cosets are finitary and commute with every listed \(T_b\). Thus the subset or its complement is finite. Every enumeration of a finite set of new atoms is hereditarily supported by those atoms, so finiteness here also holds in \(N\). The set \(A\) is infinite since it is infinite already in \(U\).

For each \(b\in B\) let
\[
d_b=\{\operatorname{graph}(T_b)\triangle D:D\in[A\times A]^{<\omega}\}.
\]
These are distinct because two different translations disagree everywhere. Each \(d_b\) is fixed by all finitary permutations of \(A\), as conjugation changes only finitely many graph entries. Each individual graph is supported by listing its translation, and finite modifications need only the additional endpoints of the modifications. In particular \(d_b\in N\).

Encode the old universe in \(U\) by
\[
j(b)=\langle 0,d_b\rangle,\qquad j(x)=\langle 1,j[x]\rangle
\quad(x\text{ an old set}).
\]
This is injective by induction. Every individual value is fixed by all finitary permutations and belongs to \(N\). Every restriction to an old set exists in \(U\).

Take any target \(X\in N\). Using the labeling in \(U\), code \(X\)'s members back into the old universe by the injective recursion
\[
r(a_h)=\langle 0,h\rangle,\qquad r(y)=\langle 1,r[y]\rangle
\quad(y\text{ a set with no old atoms}).
\]
Then \(r[X]\in N_0\), because this set and its whole transitive closure use only old atoms. Choose \(\vec P\) witnessing \(\Phi\) for \(r[X]\) in \(N_0\). The sequence \((j[P_n])_{n<\omega}\) belongs to \(N\) by hereditary symmetry. If \(f\) in \(N\) mapped its union to \(X\) and separated infinitely many pairs, the map
\[
u\longmapsto r(f(j(u)))\quad\left(u\in\bigcup_nP_n\right)
\]
would exist in \(U\), and its graph, being an old-only set, would belong to \(N_0\). It separates the same pairs, a contradiction. This proves \(N\models\Phi\).

By countability of \(M\) all the models constructed are countable externally. In \(N\), the forcing of finite partial injections from \(\omega\) to \(A\) has dense requirements for each argument to be in the domain and each atom to be in the range. These use only infinitude of \(A\). Its generic union is a bijection. Lemmas 1 and 2 now prove the theorem. \(\square\)

**Remark.** In any extension in which the atoms are well-orderable, the absence of weakly Löwenheim–Skolem cardinals in the pure kernel persists under all further set forcing of that kernel. Indeed the kernel satisfies \(\Phi\) already, and Lemma 1 applies directly to pure models.
