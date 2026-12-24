# Protocol A · WE · Generic filters and finite products

**Verdict.** I found no remaining obstruction in ChG or ChH to the stream and ordinal comparisons used with ChD. This conclusion is for the filters obtained by the stated guide construction and the products of source-model functions. The restrictions matter. The generic extension contains streams violating the terminal bounds. The array test rejects them even when the model's cofinalities have changed. Arbitrary seed coordinates in the finite products admit a substitution by functions on pointwise labels. A coordinate outside the pointwise image is tested explicitly below.

**Scope.** This is a further nonauthor mathematical reading of ChG and ChH and of the use of ChD in these calculations. I used the source and iteration results of ChA and the tableau, quotient and decision results of ChB, ChQ and ChF as inputs, checking their precise applicability. I do not give a separate verdict on the full proofs of those inputs. The assertions about simultaneous term tests below concern the finite component calculations.

## Texts examined

| File | SHA-256 |
|---|---|
| `ChG.tex` | `4fd8841d1044cf574428ba280be0e08357f82d3f6e34324a17ec87fe03d5434a` |
| `ChH.tex` | `21bba50d63acc8b0f2efe4eef708561740119813e5a842329c61ad74fa860d45` |
| `ChD.tex` | `882bca90672ac25af43b0df845c66a3862e6f0164b7e84e48a3376bb795cf689` |
| `ChA.tex` | `ed4efe6102ab30215711b2bdd101900be31c3fee75af5b88f126b115e63c96e4` |
| `ChB.tex` | `2f6539cb6d3b3c6d74a242d46f608bf186d71cd865a4cc9032c22884aad560d7` |
| `ChQ.tex` | `69b21ecf81009bd2e7dde1ef866e2be0e107df598e0b6502699e60b930126b65` |
| `ChF.tex` | `feaa0b4105beeff9a0e79fb90bf9bac5e3e58a67691cc8422bcdac79d36f91b1` |

## 1. The universe in which sequences are taken

**ChG 3–64, ChA 133–159 and ChQ 347–444.** Fix the ground choice universe $W$, its countably closed transitive set model $M$, the countable length $\zeta$ and the mixed schedule. Write $j_\gamma$ for the maps out of $M$, $j=j_\zeta$, $N$ for the transitive target and $\Lambda=j(\kappa)$. The schedule is an element of $M$. The supplied widths govern the permitted labels and the guides. All ordinary quotient calculations in $M$ use the preliminary profile.

For the auxiliary extension $W[K]$, the order of countable partial maps from $\omega_1$ to $M$ makes the family of dense subsets of $R$ in $M$ enumerable in length $\omega_1$. Every descending countable sequence has a union as lower bound. Deciding the entries of an ordinal sequence successively and taking that union proves there are no new countable ordinal sequences. A wellorder of any fixed set in $W$ yields the same conclusion for lists of members of that set. The original $M$ remains countably closed in $W[K]$. The old set iterations with their old source functions, maps and transitive collapses remain the same.

The collapse can genuinely change uncountable cofinalities. For instance an ordinal regular above $\omega_1$ in $W$ and contained in $M$ can have cofinality $\omega_1$ in $W[K]$. The dense-set construction uses only the unchanged countable lists and the closure of $R$ computed in $M$. At each countable limit the previous list belongs to $M$ and has a lower bound there. For an arbitrary countable list of elements of the resulting $H$, the list again belongs to $M$. In $M$ successively refine any guide to lie below the next listed guide or be incompatible with it. If incompatibility never occurs take a common lower bound. This gives the dense set in ChG 54–58. Incompatibility is ruled out by the filter, so the countable common refinement can be taken inside $H$. The argument works through a prescribed guide.

## 2. The actual points and the lift order

**ChG 66–146.** The relevant record is $w_\gamma$ from the initial principal record $T$. In its open column use $b_\gamma$ on the largest domain and its restrictions on every remaining row. The lower live columns still use the preliminary data of $T$. This distinction is necessary at a limit column. The earlier list, tables, lower assignments, domains, enumerations and explicit entries together have hereditary size at most $\Lambda_\gamma$ by ChB 52–91 and 136–151. The new open assignment in $M$ has at most $\kappa$ values and a bounded range below $d_\gamma$ since $\operatorname{cf}^M(d_\gamma)>\kappa$. Thus $w_\gamma\in H_{d_\gamma}^M$.

I checked why the open assignment can be changed without losing the test against $A_\gamma$. With the other data as one parameter $z$ of hereditary size at most $\Lambda_\gamma$, pull back the membership test through the operation assembling the record. The resulting test uses an $X\subseteq V_\kappa$ and the pair of the assignment and $z$. ChQ 33–63 and 95–115 compare exactly these tests, including at depth zero. The comparison extends to the actual support by ChA:capture. Thus the record is a member of the image of $A_\gamma$ in the one-step target of the actual width. Applying $j_\gamma$ to this bounded calculation and using ChA:retain gives $v_\gamma=j_\gamma(w_\gamma)$ in the image family with a representation on the one column. Its rank is below $\kappa_{\gamma+1}$ in the mixed iteration, so later maps fix it.

In a descending sequence of insertions the surviving lower candidates are precisely the ceiling projections of the original candidates below the successive critical cutoffs. The designated $v_\gamma$ passes each cutoff since its rank is below $\kappa_{\gamma+1}$. The current block with least tip $\tau$ has no earlier tip against which to normalize. Its principal record is $j_\tau((T\uparrow\tau)\downarrow\tau)$ since projection deletes every modified entry in the open column at $\tau$. For $\tau=\zeta$ one starts at $j(T)$. This proves eligibility at each step by ChB:T5. All data for the insertion and the quotient class therefore lie in the elementary subhull generated by the designated finite set $e$ and the ground images. This includes $e=\varnothing$.

**ChG 148–234, including inputs outside the ground image.** For a common cell write $D$ for its original assignment domain and $a$ for its enumeration. The lower enumeration is $j_\gamma(a)$ and the upper one $j_\tau(a)$. Each index of the lower enumeration is fixed by $j_{\gamma\tau}$, including when its length is exactly $\kappa_\gamma$. Thus the transfer is the inverse of $j_{\gamma\tau}$ on

$$
                    j_{\gamma\tau}''j_\gamma(D),
$$

undefined on the rest of $j_\tau(D)$. This can be a larger set than $j_\tau''D$. For example if $a$ bijects $\kappa$ with $D$ and $\gamma>0$, then $j_\gamma(a)(\kappa)$ lies in $j_\gamma(D)$ and outside $j_\gamma''D$ by injectivity of the enumeration. The transfer still handles this input. For $D\subseteq D'$ elementarity gives

$$
 j_{\gamma\tau}''j_\gamma(D')\cap j_\tau(D)
                  =j_{\gamma\tau}''j_\gamma(D).
$$

Consequently the old partial transfer agrees even on undefined arguments after extension and re-enumeration. This supplies the witness test of ChB 403–411.

For a pair established at $\xi$ in column $\alpha$, each preceding higher insertion at $\gamma$ changes the current input $j_\tau(\xi)$ into a reference at $j_\gamma(\xi)$. Nesting puts it in the needed lower assignment domain. At $\alpha$ the literal is $j_\alpha(b_\alpha(\xi))$. Normalization follows the decreasing references, so the top value is this literal. It persists by ChQ 314–345. Neither the input $\xi$ nor its successive images are assumed equal.

The direct step of the guide order extends the lower assignments and the fixed open data by inclusion. The preceding domain identity gives the required tests for the chosen new points over the chosen old points at every common ceiling. ChB:T7 applies successively to those very witnesses. For a change of representative the open data of the two chosen points are identical because the guide functions are held fixed. All earlier live columns have the prescribed finite-depth comparisons. The smaller profile and its code graphs occur below $j_\gamma(d_\gamma)$ in hereditary size in the earlier stage by ChQ 83–92 and the strict gaps in ChA. They survive in the full or shorter target used there. Projection retains the comparisons, since it removes upper rows and preserves each surviving largest assignment. In the upper block the transfers have identical domains, identical undefined inputs and identical literals or references. The normalizations therefore use the same entries. This yields the same quotient class along representative changes.

Finally enlarge $e$ to a finite $e'$. A surviving designated point after a split is the stated projection below that split or the conversion of the same original record above it. The critical points put all the selected records on the required sides of the cutoffs. ChB 331–391 gives equality after an adjacent swap with these labels, including the comparison of undefined and defined transfers through the intermediate row. Move the members of $e$ to the beginning in decreasing order. This proves the refinement assertion for the lifts. An arbitrary choice of fresh samples after the swaps would not suffice.

## 3. Genericity, the width test and the effect of cofinality

**ChG 238–372.** Upward closure of the designated quotient lifts is directed by the previous monotonicity and union of finite supports. If $p$ is in that filter, a single guide and finite $e$ witness this and continue to witness it with any finite enlargement of $e$. For a ground dense open set represented by $j(f)(z)$, alter $f$ off the intended tuple domain so that every value is dense open. Establish the finitely many pairs of $z$ first. In $M$, the raw set $X$ of ChG 276–279 is dense since a quotient refinement can decide the entire finite tuple of ordinal names, refine into the chosen value of $f$, and lift to a raw refinement by ChQ:projection. Both requirements persist.

ChF 322–356 supplies a direct refinement and a finite set sufficient for membership in $X$. Thus having such a representative is a direct dense requirement, which can be met below the establishing guide by ChQ:guides. The image lift with all the required tips belongs to $j(X)$, and the actual readings forced by this lift are the original mixed arguments. Hence the filter meets the specified dense open set. The countably many readings of a term list are obtained by the countable common-refinement argument in Section 1. All base functions, column indices and chosen inputs form countable lists in $M$, so their images provide one name for the list. This argument also handles repeated columns. With $\zeta=0$ no readings are needed and list closure follows already in $M$.

Upon increasing widths, the elementary map matching terms takes each $v_\gamma$ to its analog by ChA:maps on $w_\gamma\in H_{d_\gamma}^M$. The finite lift construction is consequently respected. The same guide is valid on both systems by ChQ 370–375. For ChD:width only a single sentence with countably many established arguments is needed per test. The decision refinement over $M$ preserves the arguments. The image of the deciding condition belongs to each corresponding filter by the empty insertion. This proves identical answers by the forcing theorem even if other statements receive different decisions.

**ChD 154–254 and 437–499.** An external cofinality change could affect a definition which recalculated which gaps have uncountable cofinality. The test uses the fixed subset of $\zeta+1$ of marked places as a ground check parameter. Smallness is the absolute boundedness test at those places. The support function on the checked quotient and the entire checked ground array set are also fixed. In the forward direction, the countable list of reading names is in $N$. The forcing graphs form one ground array. Every required finite tuple is decided below the establishing quotient condition upon adding its tips by ChQ:pending. In the reverse direction the one array has one finite support $f$. The witness $p$ in the filter provides one guide and one finite $e$ as just proved.

For every $n$ the lift at $e\cup e_n$ is in the filter below $p$, in the indicated elementary subhull, and has the required tips. The unique ordinal at that input in $R_n$ is absolute to $N$ and is in $N_{f\cup e\cup e_n}$ by elementarity. The support $f\cup e\cup\bigcup_n e_n$ is small. This rules out a spurious positive even when the filter sees cofinal sequences not present in its ground. It would be insufficient to allow arbitrary lists of individually old graphs with no ground array collecting them.

Here is a further obstruction to hiding cofinality through another representation. Let $c$ be any marked cut, including $\zeta$, and let $b$ be small. Adjoin the place $c$ if it is internal and any finite set of further places, still calling the result $b$. Then

$$
       N_b\cap\kappa_c\ \subseteq\ \kappa_{\eta+1}
                 \ <\ \kappa_c,\qquad \eta=\sup(b\cap c),
$$

where $\sup\varnothing=0$ and $\kappa_\zeta=\Lambda$. Indeed all marks are nonzero limit places. Under collapse of $N_b$ the preimage of $\kappa_c$ is the critical ordinal of the prefix of length $\operatorname{ot}(b\cap c)$ by ChA:maps, or the final critical image at the top. Every ordinal below that preimage is represented on the prefix alone by ChA:terms, since it belongs to the transitive prefix model and is fixed thereafter. Uncollapsing gives a term using only $b\cap c$, hence with output below $\kappa_{\eta+1}$. This also bounds outputs below $\kappa_c$ of any fixed ground function on finite tuples of entries of a permitted stream, by including a finite support for the function. A cofinal list of critical points approaching a mark can be in $N[G]$ by ChG:generic and nevertheless fails the test, even with later columns available.

## 4. Products, ranks and external cofinalities

**ChH 20–140.** All the bounded product orders and functions in this section are calculated in a single transitive choice model $D$. Enlarging the seed support gives the corresponding projection of finite products. If two representatives with different bounds are compared below an old term, every predecessor has values below the old bound on a large set, since this holds after pulling back to the union and its own support projects correctly. Use a default below the old bound elsewhere. For bound zero there are no predecessors. This verifies stability of positions under increasing the bound.

For internal wellfoundedness take cumulative supports of an alleged descent and assign the countably many positions in increasing order. At the current position the remaining nested tests for each relevant inequality give countably many large sets for its one extender. Internal simultaneous realization keeps all tests large. At limit steps every individual test has involved only finitely many earlier positions. All inequalities would then hold at actual values, a contradiction. The bounded quotient therefore has an ordinal order isomorphism in $D$, still an isomorphism externally. This last fact addresses a possible failure of external countable completeness. For example at a limit of countably many old critical points a later model can see a cardinal as inaccessible even though it has external cofinality $\omega$. The externally chosen tails witnessing this need not form a list in $D$. No realization of all such external lists was used.

For a lower block $L$ at $\mu$ and higher block $H$ at $\lambda$, there are fewer than $\lambda$ finite supports for $L$ because its length is below $\mu$ and its extender has rank below the next inaccessible above $\mu$, at most $\lambda$. Each finite $H$ product is $\lambda$-complete in $D$. In a term $f$ into $K_L(\beta)$, choose an $L$ representative for each $f(y)$ in $D$. Thin by completeness to one support $u$, obtaining functions $g_y$ on the same domain. This choice of a common support is justified even if the ordinal outputs vary without bound below $K_L(\beta)$.

For each lower argument intersect the higher-large sides of the desired equality or order comparison. There are fewer than $\lambda$ arguments. Hence high-then-low and low-then-high comparisons agree. Applying this to pairs of representatives after pullback to joint supports makes the map $x\mapsto[y\mapsto g_y(x)]_H$ an order embedding on terms, proving $K_H(K_L(\beta))\le K_L(K_H(\beta))$. If $\beta=0$ both sides are zero.

For disjoint parts $P,Q$ of a finite family one may group the $P$ coordinates outside the $Q$ coordinates by the same interchanges, never reversing two steps of a single block. For each joint term use the function of its $P$ inputs giving the ordinal position of the $Q$ section. This function is in $D$ by the bounded calculation. A $Q$ term of position $\alpha$ goes to the constant $\alpha$, so its new position is at most $K_P(\alpha)$. Inclusion gives the other bound $\alpha$. This argument groups fixed finite component tests. It requires no commutation theorem for infinite iterations.

**ChH 142–242.** If $\beta$ is least moved by infinitely many blocks at distinct criticals, omit the one possible critical equal to $\operatorname{cf}^D(\beta)$. For any remaining mover $L$ choose a term of position $\beta$ below the constant $\beta$. Its values are bounded by some $\xi<\beta$ modulo its product. Use the predecessor for a successor, completeness for smaller cofinality, and domain size for larger cofinality. Hence $K_L(\xi)\ge\beta$. For any sufficiently late higher mover $H$, minimality fixes $\xi$ and the first inequality gives

$$
 K_H(\beta)\le K_H(K_L(\xi))\le K_L(K_H(\xi))
            = K_L(\xi)<K_L(\beta).
$$

Iterating the choice of a sufficiently late mover gives an ordinal descent. The family of movers may be external. The only choices of functions and tests for each inequality were made inside $D$.

In the full old iterate $D_0=M_\zeta$ of ChH, $U_s=i_\gamma(F)$ for $\gamma=\gamma(s)$ is the retained earlier object. The $\Theta$ coverage includes the shorter extender, its component tests, all countable lists for internal simultaneous realization, and all witnesses to failure of inaccessibility through $\theta_*+\omega$ in the first target. This uses the first inaccessible choice in ChA 12–23 and capture and retention in ChA 200–247 and 322–358. The rank hypothesis for the short extender follows. Transport and retention give it at the pivot. A term for $F$ in the first full target transports to a one-position term for $U_s$.

Movement of an ordinal by a block is first order using the bounded quotient with parameters the ordinal, extender and length. If the ordinal uses only a finite group $a$ avoiding $s$, place the finitely many members of $a$ in a longer iterate leaving an interval of type at least $\omega$ for $s$, even at either end. Keeping the other positions fixed changes no finite term test when $s$ is placed anywhere in that interval. The block length is below $\kappa$, so needs no positions. A single move would give infinitely many distinct movers of one ordinal in that iterate. This contradiction proves fixation. The localized product estimate extends fixation to finite families off $a$. The empty old support contains the top $\Delta=i_\zeta(\kappa)$ as a ground image, so every such finite product fixes $\Delta$.

## 5. Arbitrary coordinates in an inserted block

**ChH 244–374.** For one slot the product over $D_0$ keeps the old ordinal arguments fixed and lets the short component arguments vary. In pulling back through the last used old pivot, the short component is literally available at the earlier stage. Its individual arguments are finite tuples below that pivot's critical, hence fixed by the full step. The test on the old seed therefore occurs inside the short test. If the long seed is empty this is just the constant test. Several short tests stay in their original order. Earlier pivot components are retained, while the newly obtained measure tests use images of ground parameters. Removing unused steps by elementarity and repeating gives the exact finite tests in expanded order.

Here is a coordinate test for surjectivity. At $\gamma=1$ put $\lambda=i_1(\kappa)$ and $\beta=\lambda+\kappa$. It is below $i_1(\theta_*)$ and outside the pointwise image of $\theta_*$. Indeed for $\xi<\kappa$ the values $i_1(\kappa+\xi)=\lambda+\xi$ are too small, and $i_1(\kappa+\kappa)=\lambda+\lambda$ is too large. Nevertheless the function $x\mapsto x+\kappa$ on $\lambda$ takes values below $\lambda$ and at the pointwise seed $\lambda=i_1(\kappa)$ has value $\beta$ in the short ultrapower, since the latter fixes $\kappa$.

The general calculation uses $\lambda=i_\gamma(\kappa)$, $d_s=i_\gamma(\theta_*)$ and the one-step map $j_s$ by the retained $U_s$ over $D_0$. For $\beta<d_s$ write $\beta=i_\gamma(g)(w)$ using the old model at $\gamma$, with $w$ a finite older tuple below $\lambda$. Truncate $g$ to values in $\theta_*$. Its domain has size at most $\kappa$, so $g\in H_{\theta_*}^M$ by the internal cofinality bound. Use ChA:capture to write $g=i_F^M(G)(c)$ with $G$ valued in $V_\kappa^M$ and $c$ finite.

In $M_\gamma$ this bounded calculation for the short extender uses at most $d_s\cdot 2^\lambda$ terms, counting all seeds and all functions into $V_\lambda$ from finite tuple domains. The bound is strictly below $i_\gamma(\Theta)$ there. The functions, relation and collapse have hereditary size below that length. Every predecessor can again be represented by such a function, since its values may be modified off the measuring set. Consequently the full step retains exactly that bounded evaluation and subsequent maps fix it. This verifies in $D_0$ the equality

$$
                i_\gamma(g)=j_s(i_\gamma(G))(i_\gamma(c)).
$$

Define $t(x)$ on the component for $i_\gamma(c)$ by evaluating $i_\gamma(G)(x)$ at $w$, using zero for undefined results and results outside $\lambda$. Then $j_s(w)=w$ and $\beta<d_s\le j_s(\lambda)$, so

$$
                         j_s(t)(i_\gamma(c))=\beta .
$$

To substitute several such coordinates, project from the union of the new supports and compare the resulting functions with the old coordinate projections on the union with the old support. The equalities hold on large sets by normalization of the singleton terms. Finite intersection enforces all equalities and tuple order at once, even when old and new supports overlap. Each local equality pulls back to the whole finite product. This handles a seed outside the pointwise image without altering any ordinal order comparisons.

After substitution, view the joint function as taking a tuple in the specified finite order of components. It belongs to $D_0$, so use ChA:terms to express it as $i_\zeta(H)(v)$ on old positions. Flattening the finite arguments and using a default outside the intended domain gives the required ground function into $\kappa$. Its transported version returns exactly the joint function values below $\Delta$. This proves surjectivity with all old positions available.

## 6. Finite groups and the complete expansion

**ChH 376–480.** A final concern is that representing a product function on old positions could require old positions outside the designated finite group $a$. The finite-group equality is obtained in the smaller source before uncollapsing. In $D[a]$ the finite list of block extenders and lengths is present, since each extender has a one-position representation and the lengths are below $\kappa$. Actual large indices outside $D_0$ are unnecessary as parameters. Use their order in the finite list. The smaller iteration on the order type of $a$ has all its old positions available for the preceding surjectivity proof. Its uncollapse preserves the construction of each designated product term, since it carries the old labels and functions to their corresponding labels and functions, fixes the within-block indices, and is elementary for bounded ordinal quotients. It need only fix indices below $\kappa$, even if $a$ omits the initial pivot.

All ordinals below the smaller top occur, so the designated positions in the larger product give precisely $D[a]\cap\Delta$. A term of position $\alpha$ there keeps that position when a disjoint finite family $P$ is added, by the bounds $\alpha$ and $K_P(\alpha)=\alpha$. Arbitrary finite supports compare in their union. Taking the union of these compatible identifications gives the whole ordinal trace and preserves every old term avoiding the pivots with nonempty blocks. This step needs no complete schedule of blocks in $D_0$.

Each old group used by a stream entry can now be kept on translating that entry in either direction. Countable choice in $W$ suffices to translate all the representations with the same projected support bounds. This is exactly the convention in ChD 154–167 and gives the identical stage calculation at each cut by ChD 256–302. No claim about stream families after arbitrary additional forcing is needed.
