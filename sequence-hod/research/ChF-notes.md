# Prikry decisions on finite supports

These notes expand [the manuscript](../manuscript/sequence-hod.pdf), section ChF. The [claim ledger](ChF-ledger.md) lists the dependencies. We use the notation of [the tableau forcing](ChB-notes.md), writing T1–T8 for its results ChB:T1–ChB:T8, and (B), (C), (D) for the coherence, insertion and direct comparison formulas there.

The proof separates a product argument from a simultaneous choice of sampled records. F1 gives the precise inputs to the product argument. F2 uses them to prove ChF:uniform and ChF:prikry. F3 and F4 supply those inputs by proving ChF:closure and ChF:fusion.

## F1. Orders and splitting

Work in the choice model computing the forcing. Write $d(s)$ for the finite support, including the top of the interval. Direct extensions $t\leq^*s$ strengthen $s$ without changing $d(s)$. Ordinary extensions $t\leq s$ may add support points. Call a set open if closed under strengthening in the indicated order. The **stratum** $P_b(s)$ at $b$ below $s$ consists of the $t\leq s$ with $d(t)=b$. Write $k(s)$ for the critical cardinal at the smallest selected tip. Each interval has fewer than $k(s)$ positions. These are the precise uses of the block calculations. They apply on any interval, allowing formal references to positions below the interval.

1. **Exposure.** Any position can be added below any condition omitting it. The immediate extensions of a single tip $s$ adding $\gamma$ are $s+v$ for $v\in A_\gamma(s)$. Any extension with $\gamma$ in its support is below such an $s+v$. More generally if $d(s)\subseteq b\subseteq d(t)$ and $t\leq s$, there is a $u$ of support $b$ with $t\leq u\leq s$. To get this, order the finitely many added positions with those in $b$ first, using the one-step exchanges and projections through direct extensions.
2. **Split.** At an already selected nontop position the lower and upper blocks, below the two displayed parts of $s$, give a product with map $\pi$ to the full cone by normalizing crossing references. The map preserves extension, direct extension and the union of supports. Every strengthening of a projected condition lifts below that product pair with exactly its new support and the given image. In particular this is direct when the support is unchanged. The upper block treats references to earlier positions as formal. Thus the two blocks constructed by insertion can be taken as the initial pair before normalization across the new cut. For a split starting with pair $(p,q)$ the entire lower cone has cardinality $<k(q)$, where $k(q)$ is the smallest selected upper critical cardinal. Indeed the lower data are bounded below the next measurable above the lower critical point, which is strictly below the upper critical point since the latter is a limit of measurables. All possible lower conditions have a common rank bound below the upper inaccessible since the lower extenders and the interval are fixed, and all sampled data in each lower block are below its tip. Each factor has at least one selected position.

F2 uses only these two items, closure for direct chains of length $<k(s)$ and the next assertion. F3–F4 verify the latter two inputs using bare tableaux.

**One-point assertion.** Suppose $s$ has one tip, $\gamma$ is unselected and $D$ is direct-open and direct-dense on the stratum $d(s)\cup\{\gamma\}$ below $s$. There is a direct $s'\leq^*s$ with $s'+w\in D$ for all $w\in A_\gamma(s')$. If $D$ is the union of fewer than $k(s)$ direct-open sets, a further direct refinement makes one of them work for every immediate $\gamma$-extension. For the last step, select a large fiber of the coloring of $A_\gamma$ by the first working index in a fixed wellorder. Such a fiber exists since the seed ultrafilter is $k(s)$-complete. Thin to that fiber and thin later sets in order by T4 to retain coherence. The remaining immediate extensions are unchanged or directly strengthened.

## F2. Homogeneity on an exact finite support

Fix $s$ and a finite target support $b\supseteq d(s)$. Let $(D_i:i\in I)$ be direct-open subsets of the stratum $b$ below $s$ with direct-dense union, where $|I|<k(s)$. Then

$$
 \exists s'\leq^*s\ \exists i\in I\quad
 \forall t\leq s'\ \bigl(d(t)=b\ \Longrightarrow\ t\in D_i\bigr).
 \tag{H}
$$

No disjointness is required. Induct on the number of points in $b$. If $b=d(s)$, use direct density and then direct openness. At a fixed size of $b$ first treat all $s$ with at least two selected positions.

**At least two selected positions.** Split at an existing nontop tip. Write $(p,q)$ for the lower and upper parts, $b_L,b_R$ for the respective target supports. Both have strictly smaller size than $b$. Pull the $D_i$ back by $\pi$ on the product stratum. Direct density follows by lifting a same-support extension, and direct openness by monotonicity. We keep the same letters for these pullbacks.

Enumerate all lower $x\leq p$ of support $b_L$. There are fewer than $k(q)$ of them. Starting at $q$, construct a descending direct sequence on the right, taking direct lower bounds at limits and at the end. At the stage for $x$, let $q_x$ be the current right condition. Use as colors the pairs $(i,y)$ with $i\in I$ and $y\leq^*x$. The corresponding subsets of the right stratum are

$$
               \{z\leq q_x:d(z)=b_R,\ (y,z)\in D_i\}.
$$

They are direct-open. Their union is direct-dense, by applying product density to $(x,z)$. There are fewer than $k(q)$ colors. The induction hypothesis on the right gives a direct refinement of $q_x$ on whose entire target stratum a single pair $(i_x,y_x)$ works. Continue with that refinement. At the final lower bound $q^*$ all these conclusions persist.

For each $i$ the set of lower $y$ of support $b_L$ below $p$ such that

$$
                  (y,z)\in D_i
        \quad\text{for every }z\leq q^*\text{ of support }b_R
$$

is direct-open. The union is direct-dense by the choices $y_x\leq^*x$. The number of colors is below the smallest selected lower critical cardinal. Apply the induction hypothesis on the left, obtaining $p^*$ and a single color. Lifting arbitrary extensions of $\pi(p^*,q^*)$ to the product proves (H).

**One selected position.** Pick $\gamma\in b\setminus d(s)$. First directly thin $s$ to retain at $\gamma$ only records $v$ with $\lambda_v>|I|$. This holds at the seed because $k(s)>|I|$. Use T4 for later sets. Call the resulting condition $s_0$. By exposure and T7 every $u\leq s_0$ with support $d(s)\cup\{\gamma\}$ has $k(u)>|I|$.

On this two-point stratum let $E_i$ consist of the conditions $u$ such that every extension of $u$ of exact support $b$ is in $D_i$. These sets are direct-open. Their union is direct-dense by the case with at least two selected positions at this very size of $b$. Indeed restriction of the tests to any such cone retains direct density on its target stratum and the number of colors is now admissible. The one-point assertion gives $s'\leq^*s_0$ and $i$ such that all immediate $\gamma$-extensions of $s'$ lie in $E_i$. By exposure every extension of $s'$ of support $b$ is below one of them. This proves (H).

**Open dense sets.** Let $D$ be open dense in the ordinary order. On each finite stratum take the two direct-open sets given by restricting

$$
               D,\qquad \{t:\text{no }u\leq^*t\text{ lies in }D\}.
$$

Their union is direct-dense. Apply (H) successively to every finite target support, always strengthening directly, and take a final direct lower bound $s^*$. The number of supports is less than $k(s)$ and all previous conclusions persist. Choose $t\leq s^*$ in $D$. At $b=d(t)$ the failure color is impossible. Consequently

$$
     \forall r\leq s^*\ \bigl(b\subseteq d(r)\ \Longrightarrow\ r\in D\bigr).
     \tag{S}
$$

Indeed expose an intermediate extension of exact support $b$ and use ordinary openness. In particular (S) holds for every canonical descending exposure of $b$ and of any finite larger support. For an arbitrary dense set take its downward closure. The conclusion then supplies a weaker member of that dense set.

**Decisions.** For a sentence use three colors, forcing it, forcing its negation and admitting no direct extension deciding it. Exactly the same construction gives a finite support whose entire stratum decides with one sign. Every condition below $s^*$ can be extended to include this support, so this sign is forced by $s^*$. This proves the ordinary Prikry property as well.

## F3. Direct limits in a block

The interval is $[g,t]$, with one current tip $t$ and critical cardinal $\lambda$. Write $T$ for the tableau including its local profile and $A_\eta$ for the set of sampled bare records at $\eta\in[g,t)$. The relevant measure is evaluated by

$$
              X\text{ is large at }\eta
          \quad\Longleftrightarrow\quad T\uparrow\eta\in j_\eta(X).
$$

The seed has critical cardinal $\lambda$, the full lower rows through $\eta$ and the crossing assignment tags from all higher rows. There are no lower measure-one lists inside the record. They are provided by restricting the actual earlier $A$ sets below the sampled critical cardinal and truncating the surplus rows. For $v$ of critical cardinal $\lambda_v<\lambda$, the whole record and all its allowed refinements at that critical point have rank below the next measurable above $\lambda_v$, hence belong to $V_\lambda$.

We use the following details of testing a direct extension. When $T'$ extends $T$ by enlarging the graphs and preserving the old assignment values, require each new record $v'$ at $\eta$ to match some old $v$ there with the same critical cardinal and profile, corresponding row extensions and agreement of the parent-to-record transitions on old domains. This is the local projection test of the block construction. It includes inputs where the transition is undefined and conversion gives zero. It is transitive by restriction of transitions. At the new seed $T'\uparrow\eta$, in the $j_\eta$-image of this test, a witness is the old seed $T\uparrow\eta$. In fact, for the domain $D$ of any common assignment cell in $T$ the transition at the old seed on $j_\eta(D)$ takes $j_\eta(\xi)$ to $\xi$ on the pointwise image and is undefined elsewhere. This follows by evaluating the image enumeration at the old ordinal indices. For $D'\supseteq D$,

$$
                   j_\eta[D']\cap j_\eta(D)=j_\eta[D] .
$$

Thus the transition at the larger seed restricts to the old one for any choice of the new enumeration. On the crossing cells this calculation preserves both the input of a reference and the choice between a reference, a literal and the default. A literal uses the sample value at the transferred input, retained by the extension of the sample graph.

Record sets subject to these tests are chosen in increasing order of their positions. Intersect at each step with the coherence tests against all previously chosen lower records of smaller critical cardinal. The latter tests at the seed see just the actual previously chosen records, since every record with critical cardinal below $\lambda$ has rank below $\lambda$ also in the target. Restricting the lower sets at the seed returns their actual truncations. They are large by the lower profile tests and the agreement of the higher target on those tests. This is the same verification as for ordinary record thinning. In particular the procedure can add a prescribed membership or projection test whenever the current seed satisfies it.

For a direct chain of positive length $\beta<\lambda$, take the unions of the assignment and function graphs. The one tip has no selected internal lower tips, so the outside references remain formal throughout. The union domains have size at most $\lambda$. Each column $\nu$ has a fixed bound $\theta_\nu$ of cofinality $\lambda^+$, so the union assignments are still bounded there. The inclusions along a column persist, as does disjointness from the explicit function at each cell. Rechoose the enumerations of the union domains. Require projection to every earlier condition at each record and take the coherent sets as above. At a seed the indices $i<\beta$ are all fixed and the old seeds give the projections individually. This gives a direct lower bound.

For several selected tips and $\beta<k(s)$, take the blocks in increasing order. Once a lower bound of the earlier blocks is chosen, normalize the crossing references in **every** term of the current block chain against that same lower condition, including entries on sampled records. The normalized terms form a direct chain in this one block. Indeed a comparison after resolving a pointer against a lower condition persists after resolving against a stronger one. The assignment domains, enumerations and their transition tests are unchanged by this resolution. The projected record comparisons persist for the same reason. Apply the one-block construction, requiring each new sample to be normal against the chosen prefix. This holds at the seed because the prefix is fixed and the explicit entries are already normal. This gives the required bound by induction on the number of tips.

For a one-tip chain of length $\lambda$ the same union of principal graphs still works. It gives the disjointness and inclusion tests within the table, with ranges bounded in the prescribed lengths. The argument for the samples below uses fresh tests at that length. Only the principal graphs must include the unions.

## F4. Fusion at one position

Let $s$ have its one tip at $t$ and choose $g\le\gamma<t$. Keep the raw split product at $\gamma$ throughout the construction, applying its projection whenever a genuine condition is tested. Write $T_0,A^0$ for the original data and $V=A^0_\gamma$. The following three parts of a tableau specify precisely what is kept in this fusion.

* The lower rows through $\gamma$ form the principal record $(T_0\uparrow\gamma)\downarrow\gamma$.
* The cells in rows $r>\gamma$ and columns $g\le\nu\le\gamma$ retain their old assignments and enumerations throughout. Call these the crossing assignments. In the contraction by $v\in V$ they yield the new explicit entries on these assignment domains. This uses only the crossing tags of $v$ and the crossing assignments of the parent. The old explicit entries outside those domains are retained.
* In all rows $r>\gamma$ the remaining assignment cells have columns $\nu>\gamma$. They can be extended, as can all the explicit functions outside the crossing assignment domains. Columns below $g$ have only explicit functions.

We first freeze $T_0\uparrow\gamma$ and all the actual sets $A^0_\eta$ for $\eta\le\gamma$. This freezes every lower block $p_v$ of $s+v$. The unnormalized upper block is denoted by $q_v$. Let $D$ be as in the one-point assertion. Enumerate $V$ without repetitions in length $\lambda$. Indeed $V\subseteq V_\lambda$ and the measure concentrates on arbitrarily large critical points below $\lambda$. Form a direct chain $(s_i:i<\lambda)$ starting with $s_0=s$ and preserving the frozen data. Direct bounds at limits below $\lambda$ can retain those data exactly. The lower sets are unchanged with identity match there, and only higher sets require thinning by F3.

**The stage for $v$.** Let $T_i$ be current. The condition adding $v$ is the projection of $(p_v,q^i_v)$ with right principal tableau $T_i/v$. Use direct density of $D$ and the support-preserving split lift to take

$$
             p'_v\leq^*p_v,\qquad r_v\leq^*q^i_v,\qquad
                        \pi(p'_v,r_v)\in D.
$$

The old converted values in $r_v$ are still formal entries on the fixed crossing domains. The product has yet to resolve them against $p'_v$.

Define $T_{i+1}$ by keeping the frozen data, copying the assignments and enumerations of $r_v$ in the upper rows at columns $>\gamma$ and copying its explicit functions outside the crossing assignment domains. This is a tableau. The crossing assignments have not changed and are disjoint from the retained explicit entries. All inclusions in the remaining assignment columns hold in $r_v$. Its contraction by $v$ has exactly the principal data of $r_v$.

Take the sets above $\gamma$ by imposing projection to the old condition and coherence over the frozen sets as in F3. For a sampled record $y$ of height $\eta>\gamma$ and critical point $>\lambda_v$, one can further require $y/v$ to be in the $\eta$-set of $r_v$. Indeed in the $\eta$th seed test $v$ is fixed, and

$$
         (T_{i+1}\uparrow\eta)/v=(T_{i+1}/v)\uparrow\eta .
$$

The right side is the seed of $r_v$ there. This verifies the additional requirement. Only the principal extension and preservation of the frozen data are needed to continue to the next index.

**The new lower block.** At the $\gamma$th seed take

$$
    p^*= j_\gamma(v\mapsto p'_v)(T_0\uparrow\gamma).
$$

This is a direct extension of the lower block consisting of the rows through $\gamma$ of $T_0$ and the sets

$$
               \{u\downarrow\gamma:u\in A^0_\nu\},
                       \qquad g\le\nu<\gamma.
$$

Indeed at that seed the critical point is $\lambda$ and $j_\gamma(A^0_\nu)\cap V_\lambda=A^0_\nu$. The local profiles and the projections through the earlier rows are the actual ones by the bounded agreement in T1. All data of this lower condition, including $p^*$, are in the original model. To check the direct comparison back there, each lower test uses the earlier seed tables, functions, records and sets in $H_{\theta_\gamma}$. The lower profile is bounded strictly below $\theta_\gamma$, and the point sets are subsets of $V_\lambda$. The bound also applies to the new domains and enumerations of size at most $\lambda$. For $\gamma=g$ there are only explicit lower entries.

**Joining the principal data.** Use the new lower rows from $p^*$ and the original frozen crossing assignments and enumerations. For the other upper cells take the unions along the chain of length $\lambda$. Use new enumerations on union assignment domains. These unions are legitimate by F3. In each column $\nu<\gamma$ with assignments the old crossing maps were included in the old assignment at row $\gamma$, hence remain included in that row after the lower extension. This verifies the inclusion across the cut. Call the resulting principal record $T^*$.

For each $v\in V$ write $\sigma(v)$ for the bare record obtained by replacing the rows through $\gamma$ of $v$ by the principal data of $p'_v$ and retaining the original upper tags of $v$. The same row inclusion check applies inside this record. We have

$$
 j_\gamma(\sigma)(T_0\uparrow\gamma)=T^*\uparrow\gamma .
 \tag{W}
$$

We will choose a preimage separately for each retained record, so injectivity of $\sigma$ is unnecessary. For every $v$ retained in the test below, $T^*/\sigma(v)$ extends the principal graphs of $r_v$. The converted entries in rows $>\gamma$ are exactly those formed at the stage for $v$, since both crossing tags and crossing assignments were fixed. Every other required upper entry was copied at that stage.

**Choosing the new sets.** Construct $A^*_\eta$ for $T^*$ in increasing order of $\eta$. Always impose T4 and the direct projection test T7(D) to the original $s$ as in F3. The following additional tests also hold at their seeds.

1. At $\nu<\gamma$ require

   $$
          u\downarrow\gamma\in A_\nu(p^*)
                       \qquad (u\in A^*_\nu).
   $$

   At the $\nu$th seed $(T^*\uparrow\nu)\downarrow\gamma$ is precisely the seed of $p^*$ there. This proves largeness. These are requirements on the point sets and leave the surplus higher tags available.
2. At $\gamma$ require $w=\sigma(v)$ with $v\in V$ and use this same $v$ as witness of T7(D) to $s$. Require for every $g\le\nu<\gamma$

   $$
      \{u\downarrow\gamma:u\in A^*_\nu\cap V_{\lambda_w}\}
                           \subseteq A_\nu(p'_v).
   $$

   In the $\gamma$th ultrapower use $v=T_0\uparrow\gamma$ and $w=T^*\uparrow\gamma$. These satisfy the graph and transition tests by (W) and the old-domain calculation in F3. At this seed the critical cutoff is $\lambda$, so the left side is the projection of the actual $A^*_\nu$. The right side is $A_\nu(p^*)$. Thus the inclusions follow from the preceding step. For each retained $w$ choose one such $v=h(w)$. The lower block of $s^*+w$ now has the identical principal data as $p'_{h(w)}$, and its lower sets have only been shrunk. This gives direct extension there.
3. At $\eta>\gamma$ require for each $w\in A^*_\gamma$ with $\lambda_w<\lambda_y$ that the contracted bare record $y/w$ of the candidate $y$ match some $z\in A_\eta(r_{h(w)})$ as in T7. This includes the transition restriction (D) with parents $T^*/w$ and the principal tableau of $r_{h(w)}$. Work before normalization. In the $\eta$th ultrapower at $y=T^*\uparrow\eta$, every $w$ quantified here belongs to $V_\lambda$ by T1, so is an actual old point with $j_\eta(h)(w)=h(w)$. We have

   $$
           y/w=(T^*/w)\uparrow\eta .
   $$

   Write $R$ for the principal tableau of $r_{h(w)}$. We have verified already that $T^*/w$ extends its graphs. The corresponding old seed $R\uparrow\eta$ belongs to $j_\eta(A_\eta(r_{h(w)}))$ and witnesses the comparison at this $w$ by F3. This proves the simultaneous test. It avoids an intersection of $\lambda$ many independent large sets.

The final condition $s^*=(T^*,\vec A^*)$ is a direct extension of $s$. By T5 the actual unnormalized higher sets after adding $w$ consist exactly of the contractions in step 3. Accordingly the raw right block directly extends $r_{h(w)}$. The split projection is monotone for direct extensions, so

$$
           s^*+w\leq^*\pi(p'_{h(w)},r_{h(w)})\in D .
$$

Direct openness proves the one-point assertion and completes the proof of (H)–(S).

## F5. Applying the support conclusion

Let $P^\circ$ be the set of conditions having only the original top tip. For an ordinary open dense $D\subseteq P$, the family

$$
       \{s\in P^\circ:\exists b\in[\zeta]^{<\omega}\quad
            \forall r\le s\ (b\subseteq d(r)\ \Longrightarrow\ r\in D)\}
$$

is direct-open and direct-dense in $P^\circ$. Density is (S) with the obligatory tip $\zeta$ deleted from the test. Openness follows because if $s'$ directly strengthens $s$, the quantifier over $r\le s'$ ranges over a smaller cone. Thus all the old supports witnessing the conclusion still work. In particular any finite list of additional positions can be exposed in any order together with $b$, and the same membership conclusion holds for every result. A countable list of these direct-open dense requirements can be met by successively extending and using ChF:closure, with a separate finite support for each test.

Ordinary openness is essential. For example take two positions $0,1$ with $1$ always selected. Require both selected and $\operatorname{dom}f_{10}$ to have a maximum which is a limit ordinal. This set is dense. After both positions have been selected, the explicit domain is bounded in $[\lambda,\lambda^+)$ since its size is at most $\lambda$, so we can assign zero at a larger limit. We can then assign zero at a still larger successor by direct extension. The latter condition has full support and violates the requirement. This also illustrates why the argument for truth uses the two persistent forcing signs.
