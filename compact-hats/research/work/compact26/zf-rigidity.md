# Rigidity on two binary cubes

## A proof audit and a strengthening

The text examined is *Hat games on arbitrary stacks*, dated 18 December 2026, file **Hat-games-ZF.tex**, SHA-256 **81AD0AA065F9A5928BA5335687C4FA9FCDFC94F6B1137B88B9A0B09ED23BA904**. Line numbers below refer to that file. The main subject is the proof of Theorem 2 in §§2–4.

**Verdict.** The combinatorial induction proves the stated result in ZFC. One general assertion about pasting substitutions needs a uniformity qualification. Every pasting used in the proof satisfies it. The delicate point at a singular cardinal is a common bound on the sizes of *all* the obstruction sets used in a single stage. The extra rank provides precisely that bound.

The proof also gives the following improvement. Write $X=2^I$ and $Y=2^J$. A junta of width $d$ is a real function determined by at most $d$ input bits. Its mean is the fair average over any finite determining set. Centered means that this mean is zero.

**Theorem.** In ZFC suppose the $P_x:Y\to\mathbb R$ and $Q_y:X\to\mathbb R$ are centered juntas of uniformly bounded finite widths $d_Y,d_X$, respectively. Suppose
$$
                         P_x(y)\le Q_y(x)
            \qquad(x\in X,\ y\in Y).
$$
Assume **at least one** of the two sets
$$
       \bigcup_{x\in X}\operatorname{ran}P_x,\qquad
       \bigcup_{y\in Y}\operatorname{ran}Q_y
$$
is finite. There is then equality everywhere. The common function depends on at most $d_X2^{d_Y}$ bits of $I$ and at most $d_Y2^{d_X}$ bits of $J$ in total. The support bounds after equality hold in ZF.

The first four sections below justify the witness lemma independently of this improvement. The fifth proves the theorem. The final sections distinguish the logical assumptions and the precise ZF application.

## 1. Substitutions and the uniformity correction

For a finite partial assignment $v$ on a set of bits, $[v]$ is its cylinder. Use the definition of a substitution in lines 188–199. For $\psi:2^K\to2^J$ let $D_j\subseteq K$ determine output $j$, with $|D_j|\le h$ and at most $r$ sets $D_j$ containing each input, counting indices. We may take the integer bounds positive even when the output set is empty. Strength $b$ means that every set of at most $b$ distinct outputs has the fair product law. All calculations of laws below use only finitely many bits.

**Correction to lines 216–217.** For simultaneous pasting on disjoint blocks, require a common strength and common finite bounds $h,r$, and use disjoint fresh variables across the blocks. Then independence across blocks proves the strength assertion and taking the same bounds proves the incidence assertion. Without uniformity this blanket pasting assertion is false. One parity output on each of disjoint blocks of sizes $1,2,\ldots$ has no common bound on its determining sets. Conversely, on block $n$ use $n$ outputs $s_n+t_{n,i}$ modulo two with private bits $t_{n,i}$. They are jointly fair and independent, but the bit $s_n$ is essential for all $n$ outputs. These examples address the specified maps. The proof pastes identically bounded finite constructions, identities, and at most finitely many other substitutions in each step.

If the next substitution into the input cube has bounds $h',r'$ and strength $hb$, then the composite has bounds $hh',rr'$ and strength $b$ whenever the first substitution has strength $b$. Indeed the union of the determining sets for at most $b$ old outputs has size at most $hb$. It receives its full product law. Pasting before composition is justified by this same calculation even when an old output uses inputs from several blocks.

For a pattern $v$ fix the following convention about input patterns. Set $D(v)=\bigcup_{j\in\operatorname{dom}v}D_j$. Take *all* assignments to $D(v)$ that force $v$. Their cylinders cover precisely $\psi^{-1}[v]$. Each input pattern individually implies $v$ for every extension. This last direction is used when an inductive witness is lifted to the current cube. If $\psi^{-1}[v]$ is empty there are no such patterns.

If $b\ge2d$, then for any finite linear combination $f$ of $d$-juntas,
$$
                   \mathbb E[(f\circ\psi)^2]=\mathbb E[f^2].
$$
Every product in the expansion uses at most $2d$ original bits. A nonzero finite-coordinate function has strictly positive squared mean. Thus composition detects equality of any two $d$-juntas. The strength threshold in this argument is sharp. On $2d$ output bits make the first $2d-1$ independent and the last their parity. This has strength $2d-1$. The parity signs on two complementary sets of $d$ bits agree on the image and disagree on the full cube.

## 2. Finite blocks and the two selection arguments

Here and through §5 we work in ZFC. For fixed positive integers $b,w$, use $M=h^2$ and take $h$ large enough that
$$
 2^{-h}\sum_{j=1}^b\binom{wM}j<1,\qquad
 2^h(1-2^{-w})^M<1.
$$
Exponential decay beats a fixed polynomial in the first expression and the negative quadratic term dominates the logarithm of the second. Given $M$ nonempty patterns on pairwise disjoint domains of width at most $w$, choose independent uniform row vectors in $\mathbb F_2^h$, one per bit. Every specified nonempty sum is uniform. By the first estimate some list has every set of at most $b$ rows linearly independent. Keep that list fixed and choose independent shifts on the outputs. For a fixed input the $M$ hits depend on disjoint shifts, so the second estimate bounds the probability that any input misses all patterns. A successful affine map has strength $b$, determining size at most $h$ and incidence at most $wM$. These bounds are independent of the locations and values of the patterns. This verifies lines 335–356, including the uniformity needed for infinitely many blocks.

For families $\mathcal W_i$ of width at most $w$, the selection assertion in lines 358–407 has two forms. Selections always count the family index. If the same pattern belongs to several families it can require different witnesses.

* For finitely many families, retain a subcube image of strength $b$ and choose finitely many indexed patterns so that any hit on the image implies a selected hit in the same family.
* For at most $\tau$ families, $\tau$ infinite, use at most $\tau$ selected indexed patterns. One may leave a set $T$ of at most $\tau$ coordinates free, with the other coordinates using fresh variables independent of $T$. A match to the $T$-restriction of any member of a family already implies a full selected hit from that family on the image.

For the first assertion, separate families containing the empty pattern. For each family with infinitely many pairwise disjoint nonempty domains, take $M$ domains disjoint from all previously taken blocks. At each such choice only finitely many candidates in a fixed disjoint list can meet the forbidden set. Force a hit by the finite-block construction. In each remaining nonempty family a maximal disjoint subfamily is finite. Its domain union meets every member. Put these unions and the forced blocks into one finite set $F$. Group each remaining family by the exact partial assignment on $F$. Removing it lowers width in every group. Apply the induction on width to the finitely many groups together on the complement of $F$, and restore the fixed assignments. At width zero only the empty pattern is possible. These arguments apply also when some families are empty.

For the second assertion, start with $T_0=\varnothing$. For each $i$ and finite pattern $p$ on $T_k$, form a maximal disjoint collection of nonempty tails $r$ off $T_k$ with $p\cup r\in\mathcal W_i$. Add their domains to $T_{k+1}$ if the collection has size at most $\tau$, and retain $T_k$. Each step involves at most $\tau$ collections of size at most $\tau$ whose domains have finite size. Hence $T=\bigcup_{k<\omega}T_k$ has size at most $\tau$, also for singular $\tau$. Select the indexed patterns supported on $T$.

If $p$ on $T$ has a nonempty tail completely off $T$, choose $k$ with $\operatorname{dom}p\subseteq T_k$. At that step the tail was eligible. If the maximal collection had size at most $\tau$, the tail would meet one of its domains inside $T$, a contradiction. Thus there are more than $\tau$ disjoint alternatives, at most $\tau$ of which meet $T$. There are at most $\tau$ requests $(i,p)$. Recursively choose $M$ tails disjoint from $T$ and across requests. Even a forbidden set of size $\tau$ removes at most $\tau$ members of the disjoint collection. Select the full patterns and paste the finite-block maps on the tails. The remaining bits, including all of $T$, are independent identity outputs. This proves the stronger implication. The finite and infinite versions have different uses. A countable selection would give too many witnesses at the stage $\lambda=\aleph_0$.

## 3. The precise witness assertion and the reductions

Let $A$ be a finite product of infinite regular cardinals, coordinatewise ordered, allowing the one-point empty product. Fix finitely many relations
$$
 \mathcal D_\ell\subseteq 2^I\times\operatorname{Pat}_{\le d}(J)\times A .
$$
For given strength $b$, the witness assertion asks for substitutions into $2^I,2^J$ with images $X^*,Y^*$, a bound $a_*\in A$, and $S\subseteq I$ of size less than $|I|$ if $I$ is infinite. For every retained $x,y$, if some $(x,v,a)\in\mathcal D_\ell$ satisfies $v\subseteq y$, then every test $u$ on $I$ of width at most $d$ with $u|S\subseteq x$ has a witness
$$
        (x',v',a')\in\mathcal D_\ell,\qquad
        u\subseteq x',\quad v'\subseteq y,\quad a'\le a_* . \tag{1}
$$
The witness $x'$ can lie anywhere in the **original** cube. This is essential for persistence under further restrictions.

Induct on $\lambda=|I|$, simultaneously for all other parameters. Increase the requested strength to at least $d$. For finite $I$ leave it free, put $S=I$, and apply finite selection to the families of patterns admitting a triple extending $u$, indexed by $\ell,u$. Any required match is active because then $u\subseteq x$. Choose a witness for each selected indexed pattern and take coordinatewise maxima of finitely many ranks, using zero if the selection is empty.

For infinite $\lambda$ the reductions in lines 435–464 are valid in the following order.

1. Assume the assertion with $|J|\le\lambda$ and all factors at most $\lambda$. Keep the latter condition. For arbitrary $J$, there are at most $\lambda$ triples of indices $\ell,u,a$. Apply infinite selection with $\tau=\lambda$ to the families of $v$ admitting a triple extending $u$ with rank at most $a$. On the free set $T$, use the assumed assertion on the projected relations $(x,v|T,c)$. Paste its $T$-map independently of the map off $T$. The original selection implication continues to hold because the old image included every value on $T$ independently of the other coordinates. A projected witness at rank at most $a_*$ yields a matching restriction from the family indexed by $\ell,u,a_*$. The full selected match gives (1).
2. Now allow larger factors. Forget them and apply the result just proved. For each $\ell,u$, form the family of original patterns admitting an extension of $u$ within the bound on the kept factors. Select on the **current input cube** for $Y$ using all input patterns and sufficient strength for composition. This keeps at most $\lambda$ indexed patterns. Choose one original witnessing triple for each. In an omitted factor $\mu>\lambda$, at most $\lambda$ ordinals below $\mu$ have supremum below $\mu$ by regularity. This supplies the missing rank bounds. The first substitution and the set $S$ are unchanged.

In particular the first reduction uses the stronger, free-coordinate conclusion of selection. The second uses only ordinary selection on a possibly restricted image.

## 4. The induction at a singular cardinal

We are in the bounded case $|J|\le\lambda$ and $|A|\le\lambda$. Fix a stage starting with current substitutions
$$
 \phi:2^H\to 2^I,\qquad \psi:2^K\to 2^J
$$
of strength at least $b\ge d$ and a set $B\subseteq I$ of size less than $\lambda$. Keep the coordinates of these two input cubes fixed as names for the duration of the stage. Write $H_i$ for the determining sets at the start, $H(e)=\bigcup_{i\in\operatorname{dom}e}H_i$, and $L=\bigcup_{i\in B}H_i$. In particular $|L|<\lambda$.

The stage must give further restrictions, $B^+\supseteq B$ of size less than $\lambda$, and a bound $a_B$ for (1) whenever
$$
            u|B\subseteq x,\qquad
            \operatorname{dom}u\cap(B^+\setminus B)=\varnothing. \tag{2}
$$
All obligations concern the new retained points. There is no obligation to preserve the old retained points themselves.

### 4.1. The obstruction sets

Index a triple type by $q=(\ell,v,a)$ and a test on $B$ by $p$ of width at most $d$. An exceptional tail $e$ is a nonempty pattern off $B$ with $|p\cup e|\le d$, with $H(e)$ disjoint from $L$, realized by the starting $\phi$, for which no original triple $(x',v,c)$ in $\mathcal D_\ell$ has $p\cup e\subseteq x'$ and $c\le a$. Here $|p\cup e|$ counts assigned coordinates.

There are at most $\lambda$ types $q$. Well-order them in an initial ordinal, and finish every $p$ for one $q$ before proceeding to the next. The following dichotomy is enforced for each pair $p,q$.

* If possible choose $M$ exceptional tails whose determining sets $H(e)$ are disjoint from one another and from all reserved inputs. Choose a full assignment on each $H(e)$ forcing its tail. These assignments are nonempty by fairness. Reserve those inputs, and prescribe a finite-block map forcing at least one assignment. If the original determining sizes are bounded by $h$, use block width $hd$ and strength at least $hb$. Those choices are fixed for the entire stage. Every eventual output $x$ extending $p$ will realize one exceptional tail. Such an $x$ cannot occur in $(x,v,a)\in\mathcal D_\ell$ because that very triple would contradict exceptionality.
* If the choice fails, take a maximal disjoint collection of still available $H(e)$'s. There are fewer than $M$ of them. Their union with all inputs reserved so far is a set $F_{p,q}$ meeting **every** exceptional $H(e)$. Previously unavailable sets meet the reserved part and the others meet the maximal collection. The recorded set is never used as a new reservation.

The test for exceptionality is always against the stage-start map. Even assignments incompatible with blocks reserved later can participate in this test. The construction only needs disjointness when imposing the successful blocks. All reservations are pasted at once, using identities elsewhere, and the resulting image is denoted by $X_1$. The inputs on $L$ are still free. No transfinite composition of substitutions occurs.

### 4.2. Why one additional rank suffices

If $q$ has position $\xi$ and $\lambda>\aleph_0$, then through the entire group for $q$ there are at most
$$
                      \max(\aleph_0,|\xi|,|B|)
$$
requests, each reserving a bounded finite number of inputs. This cardinal is below $\lambda$, including when $\lambda$ is singular. It bounds all recorded sizes for that group, allowing the extra finite collection at any failure. For $\lambda=\aleph_0$, both $\xi$ and $B$ are finite, so there is a common *finite* bound in each group.

Choose a nondecreasing sequence $(\rho_i)_{i<\operatorname{cf}\lambda}$ of cardinals below $\lambda$ eventually bounding each smaller cardinal. Use the predecessor for a successor cardinal, increasing finite bounds for $\aleph_0$, and cardinalities of an increasing cofinal sequence for an uncountable limit cardinal. For each $q$ there is one index $i(q)$ bounding all recorded sizes for its group by $\rho_{i(q)}$. Use index zero in the absence of failures. The bound depends on the whole type, including the original rank.

### 4.3. The exact smaller relation

Define $\mathcal E_\ell$ on $2^L$ and $2^K$ with rank product $A\times\operatorname{cf}\lambda$. Include $(z,t,(a,i(q)))$ if some realization after the reservations has input $z$ on $L$ and output $x\in X_1$ with $(x,v,a)\in\mathcal D_\ell$, where $q=(\ell,v,a)$ and $t$ is an input pattern for $v$ under the stage-start $\psi$.

Take the width parameter at least $d\max(h,h_Y)$, where $h_Y$ bounds the determining sizes of $\psi$. This covers both $t$ and the assignments on $H(p)\subseteq L$. Use strength at least $b\max(h,h_Y)$ for composition. On $H\setminus L$ the reservation map already has the needed strength $bh$, independently of the new map on $L$. The inductive call is legal since $|L|<\lambda$ and $\operatorname{cf}\lambda$ is infinite regular. Only the part of its conclusion concerning tests **contained in** the retained input is needed. Let the rank bound obtained be $(a_B,i_*)$.

For any currently retained $x,y$ with an active triple, choose a realization giving $z,w$ on the smaller retained cubes. Choose $t\subseteq w$ for its active $v$. For any $p$ on $B$ contained in $x$, test $z|H(p)$. A witness in $\mathcal E_\ell$ lifts to
$$
 (x',v',a')\in\mathcal D_\ell,\qquad x'\in X_1,\qquad
 p\subseteq x',\quad v'\subseteq y,\quad
 a'\le a_B,\quad i(\ell,v',a')\le i_*. \tag{3}
$$
Indeed the smaller witness agrees on $H(p)$, which determines the outputs in $p$. Its input pattern is a subset of $w$ and therefore implies $v'\subseteq y$. No agreement on the reserved variables with the original realization is necessary. The smaller witness need not itself be retained. Its membership in the *defined relation* is what places its lifted output in $X_1$.

For $q'=(\ell,v',a')$, the pair $p,q'$ must have failed the reservation attempt, since success would rule out exactly this occurrence of $x'$ in $X_1$. Hence $F_{p,q'}$ exists, with size at most $\rho_{i_*}$.

### 4.4. Selecting before taking the union

For each $\ell,p$ take the family of patterns $v'$ with all the properties of (3) apart from $v'\subseteq y$. Apply selection to their input patterns on the **new** $Y$-input cube. There are finitely many families if $B$ is finite, otherwise at most $|B|$. Use the finite conclusion in the first case and the infinite conclusion with $\tau=|B|$ in the second. Keep one triple with the specified $\ell,p$ for each selected indexed input pattern. Whenever (3) is required on the resulting images, a selected triple works. This is a consequence of the full-cylinder implication for input patterns, even if several triples have the same pattern.

Now form $F$ from $L$ and the recorded sets of those selected triples. If there are $\gamma<\lambda$ selections, then
$$
                  |F|\le |L|+\gamma\cdot\rho_{i_*}<\lambda.
$$
The last inequality uses a product of two fixed smaller cardinals. It would be invalid to replace it by an unrestricted union of fewer than $\lambda$ sets of size less than $\lambda$. In particular one must keep the $i(q')\le i_*$ condition when selecting witnesses.

Let $B^+=B\cup\{i:H_i\cap F\ne\varnothing\}$. The reverse incidence bound at the start of the stage gives $|B^+|<\lambda$. For a test as in (2) write $p=u|B$ and $e=u\setminus p$. Take a selected witness in (3). If $e$ is empty it already works. Otherwise $H(e)$ avoids $L$ and $F_{p,q'}$. The original stage-start strength guarantees the realizability of $e$, even if no current retained point realizes it. Thus the only way $e$ can fail to be exceptional for $p,q'$ is that an original witness exists with this same $v'$ and with rank at most $a'$. It must fail to be exceptional because of the hitting property. This proves (1) at the stage.

Starting with $B=\varnothing$, repeat $d+1$ times. Let $S$ be the final set. The successive increments are disjoint. A test of width at most $d$ avoids one increment, and if compatible on $S$ it satisfies (2) there. All final points were retained at that stage and its original witness still works. Coordinatewise maxima of the finitely many rank bounds finish the proof. This verifies lines 466–638 even at countable cofinality.

## 5. From witnesses to rigidity

**An elementary support bound in ZF.** Suppose a single function $G(x,y)$ is a $d_Y$-junta of $y$ at each $x$ and a $d_X$-junta of $x$ at each $y$. This argument does not require centering or finite range. We prove the support bound in the theorem.

A nonzero multilinear polynomial of degree at most $d$ on finitely many Boolean bits is nonzero on a fraction at least $2^{-d}$ of the cube. Fix a nonzero monomial of maximum degree. After fixing the other bits arbitrarily its coefficient is unchanged. The restriction to the bits of the monomial is therefore nonzero somewhere, by uniqueness of the multilinear representation. That uniqueness follows by successively writing a function as $f_0+x_i(f_1-f_0)$.

Take any finite set $C$ of essential $I$-bits for $G$. For each $i\in C$ fix two $x$'s differing just at $i$ whose sections in $y$ differ. Their difference is a polynomial of degree at most $d_Y$, using the union of their two finite supports. Thus it is nonzero on a fraction at least $2^{-d_Y}$. Average the indicators of these events on the finite union of all the supports used. At each assignment at most $d_X$ events occur. Extend it by zeros to a common $y$. Each event makes the corresponding $i$ essential for $x\mapsto G(x,y)$. Consequently $|C|2^{-d_Y}\le d_X$. If the full union exceeded the bound one could take a finite subset exceeding it. Interchanging the two axes gives the other bound. Every section is determined by its essential bits, as is seen by changing one inessential bit at a time on a finite determining set. Thus the two finite unions determine $G$.

The finite support conclusion is stronger than the counting step in lines 319–327. For example the bound of two bits on each axis for $d_X=d_Y=1$ can be reached even with centering. For signs $s,t$ on the first cube and signs $a,b$ on the second, use $((s+t)a+(s-t)b)/2$. Each section is one signed coordinate.

**Proof of the theorem.** By transposing and negating if needed, assume $P$ has finite total range $V$. Put $d=\max(1,d_X,d_Y)$. Induct on $|I|$ for all widths, finite lower alphabets and second cubes. For finite $I$, averaging over $x$ gives $\mathbb E_x P_x(y)\le0$. This finite average is a centered function of finitely many $y$-bits, hence zero everywhere. Every summand of the nonnegative gap must vanish. There is no restriction on the total range of $Q$ in this argument.

For infinite $I$ use the witness lemma with empty rank product and strength $2d$. There is one relation per $r\in V$ consisting of $(x,v)$ with $P_x\ge r$ on $[v]$, $|v|\le d$. Write the substitutions as $\phi,\psi$. For retained $x,y$ and any $\tilde x$ agreeing with $x$ on $S$,
$$
                             P_x(y)\le Q_y(\tilde x). \tag{4}
$$
Use $r=P_x(y)$, the restriction of $y$ to the support of $P_x$, and the test given by restricting $\tilde x$ to the support of $Q_y$. The witness $x'$ has $P_{x'}(y)\ge r$ and $Q_y(x')=Q_y(\tilde x)$.

Let $H$ be the inputs of $\phi$ used by the outputs on $S$. Then $|H|<|I|$. Split the inputs as $z$ on $H$ and $t$ on the complement. With $R_y$ the fair average of $Q_y$ over the **original** $I$-bits off $S$, (4) gives for each fixed $t$
$$
 P_{\phi(z,t)}(\psi(w))\le R_{\psi(w)}(\phi_S(z)).
$$
The left sections are centered in $w$, the right in $z$. On the right the $S$-outputs used by $R_y$ depend only on $z$ and have their original product law. Both arities are uniformly bounded, and the lower values are still in $V$. Induction gives equality for all $z,w$. The right side is independent of $t$, so the squared-mean identity for $\psi$ gives a single function $L_z=P_{\phi(z,t)}$ on **all** of $Y$ for each $z$.

For every original $y$, the starting inequality now gives
$$
                   L_z(y)\le U_y(z)=\mathbb E_t Q_y(\phi(z,t)).
$$
Each $U_y$ is a uniformly bounded-width junta centered in $z$, since averaging also over $z$ returns the original mean of $Q_y$. The lower family is again centered and $V$-valued. Induction gives equality. For each fixed $z,y$ every term of the finite average is at least $L_z(y)$, so every term equals it. In particular
$$
                         G(z,y)=L_z(y)=Q_y(\phi(z,t))
                         \quad\text{for all }t.
$$
The function $G$ is separately a junta with uniform bounds. The elementary support argument just proved shows that only finitely many $y$-bits affect it. Thus there are only finitely many distinct $Q_y\circ\phi$. By the squared-mean identity for $\phi$, there are only finitely many original $Q_y$. Their support union $B$ is finite. Fix arbitrary values outside $B$ and apply the finite base case on $2^B\times Y$. This proves equality everywhere. Applying the support argument to the original common function gives the claimed bounds.

The effect on hypotheses is precise. The original use of a finite set of thresholds remains. The upper family and its two kinds of conditional averages need no common finite alphabet. Once equality holds, a common finite alphabet follows automatically. This proof gives no conclusion about the initial inequality when both families have infinite total range.

## 6. Which assumptions do work?

**Rank parameters.** Regularity of the original factors is used at lines 455–464 to bound a family of at most $\lambda$ ordinals in a larger factor. One can instead allow any finite product of nonzero ordinals. Drop successor factors and restore their top elements in the final bound. For a limit factor $\beta$ choose an increasing cofinal sequence in $\beta$ indexed by $\operatorname{cf}\beta$. Replace a rank by the least index whose sequence value dominates it. Apply the regular-factor lemma and translate the bound back. This reduction takes place in ZFC. In the induction itself the new coordinate $\operatorname{cf}\lambda$ controls a cardinal bound even for singular $\lambda$.

Mere directedness of an arbitrary rank order does not suffice. Take $I=\omega$, $J=\varnothing$, rank order $[2^\omega]^{<\omega}$ under inclusion and the single relation $(x,\varnothing,\{x\})$ for all $x$. A bound gives only finitely many possible witnesses. Outside the finite $S$, two columns of this finite array must coincide. The width-two test assigning them different bits is impossible.

**Incidence.** The proof as a proof of the *stated* lemma supplies uniform bounds in both directions. For the smallness of $B^+$ alone, local finiteness of the reverse incidences would suffice. A finite union of finite sets is finite, and in ZFC an infinite union indexed by a set of size $\gamma$ of finite sets has size at most $\gamma$. Only the $I$-side reverse incidence is used at this step. The uniform forward bound is used repeatedly for widths, the preservation of strength and the induction on arities.

**Number of relations.** Countably many relations can fail even for $I=\omega$, $J=\varnothing$ and no rank coordinates. For relation $i$ take all $(x,\varnothing)$ with $x(i)=1$. For $i\notin S$, strength one retains some such $x$, but the test fixing $i$ to zero has no witness. This explains why simply replacing the finite thresholds by all rational thresholds would require another argument.

**Widths.** The uniform bound on the $J$-patterns is substantive even if the test widths on $I$ are kept fixed. Here is a counterexample to dropping that bound from the witness lemma. Choose primes $q_n>2^{n+14}$ for $n\ge0$. Take disjoint blocks of output bits indexed by the points of the affine spaces $\mathbb F_{q_n}^3$. In block $n$ use the pattern requiring all bits on one affine line to be one, with rank $n$ in $\omega$. Take $I=\varnothing$, put every such pattern in one relation with the unique $x$, and use the empty test. Take required strength ten.

For any proposed substitution, the chance that a fixed line of length $q$ is all ones is at most $945/q^5$. Indeed, for the sum $Z$ of the associated signs, ten-wise independence gives $\mathbb E Z^{10}\le945q^5$. Only terms with every index appearing evenly survive, and the $945$ pairings of ten positions cover all such terms. A line of ones has $|Z|=q$. There are $q^2(q^2+q+1)<2q^4$ lines. For any finite rank bound the union bound over the initial blocks is less than $\sum_n1890/q_n<1$. Some input therefore avoids every pattern at or below that bound.

The determining sets of the initial blocks meet those of only finitely many outputs, by the reverse incidence bound. Take a sufficiently late block avoiding them. Join two of its outputs if their determining sets intersect. This graph has maximum degree at most $h(r-1)$ for the substitution bounds of §1, hence at most $h(r-1)q^3/2$ edges. Each edge spoils only one affine line, whereas there are at least $q^4$ lines. For large $q$ a line has pairwise disjoint determining sets. Fairness allows its bits to be made simultaneously one without disturbing the earlier avoidance. This retained point activates the relation but has no bounded-rank witness. All probability estimates here concern finite collections of bits.

## 7. Application and the boundary of the choice argument

In the odd-team reduction at lines 106–132, fix the original stacks outside $A,B$. For $n=2k+1$, put $L=2^{n-2}$. Complement any subset of the stacks other than $A$'s. Each outside player scores at most once in each of $L$ complementary pairs. The assumed guarantee therefore implies $N_A+N_B\ge L$. At fixed $x$ the $2L$ predictions of $A$ are fixed two-bit tests on $y$, giving mean $L/2$ in total. At fixed $y$ the $L$ pairs for $B$ give $L$ parity tests on $x$, each of mean $1/2$. Thus $L/2-N_A$ and $N_B-L/2$ satisfy rigidity with width at most $4L$. No independence between different predictions is used. Equality forces every outside player to hit the maximum $L$ for every deal. With the other stacks fixed, setting that player's two announced bits to have the wrong parity defeats both orientations on the uncomplemented view. This contradicts the maximum. The outside player exists also for $n=3$.

Sections 2–4 of the manuscript work in **ZFC**. They use well-orderings, maximal disjoint subfamilies, simultaneous choices of witnesses and arithmetic of infinite cardinals. The ZF application at lines 645–701 is an internal use of this theorem. For clarity, let $s$ be the single parameter coding the problem data, $D$ the sets ordinal-definable from $s$, and $M$ the sets hereditarily in $D$. The usual ordinal definition codes can be taken over rank segments containing $s$, using reflection. Minimal codes well-order $D$ definably from $s$. The transitive class $M$ contains the ordinals. Relativizing formulas to $M$ gives its Separation and Replacement, since the resulting sets are definable from $s$ and ordinals and have elements in $M$. The same observation applies to $\mathcal P(a)\cap M$ for $a\in M$ and to the restriction of the code well-order to any such $a$. Thus $M$ satisfies ZFC. The argument never assumes $s\in M$ or $D$ transitive.

For ordered hats each entry of a prediction on a definable view lies in $D$ by evaluation at its finite index. Enumerate the positions in $D$ by an ordinal and lift internal stacks by zero elsewhere. Pull the predictions back to ordinal indices. Their graphs are in $M$, and scores agree deal by deal. This is sufficient even when some definable positions are not hereditarily definable.

For rigidity itself the same transfer works under the simultaneous support enumerations of lines 725–753, including for the one-sided finite-range theorem above. Include a strict pair in $s$ and extend internal stacks by its two fixed backgrounds. On these views the enumerations place every support position in $D$. Each evaluated real has an ordinal-definable rational cut from $s$ and hence an internal code, including on the unrestricted-range side. Use those cuts for real arithmetic. Centering of the finite tables and strict comparison are absolute. The internal families therefore contradict the theorem in $M$. Linearly orderable position sets supply the required enumerations by sorting.

This transfer does not establish unrestricted rigidity in ZF. Given disjoint pairs $(B_j)_{j<\omega}$ with no choice function on any infinite subfamily, each stack splits only finitely many pairs. Let $r(z)$ be zero if none split, otherwise one plus the greatest split index. Let $f_j(z)$ be $1$ for a split and $-1$ otherwise. Each $f_j$ is centered on two bits. The functions $P_x(y)=f_{r(x)}(y)$ and $Q_y(x)=-f_{r(y)}(x)$ satisfy the inequality because a violation would force each rank to exceed the other. It is strict at the zero pair. This verifies the conditional obstruction in the manuscript directly. The existence of the specified family in a particular symmetric model is a separate model-theoretic assertion and is not needed for the audit.
