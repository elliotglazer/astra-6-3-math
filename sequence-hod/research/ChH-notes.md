# Inserting blocks of positions · Working derivations

These derivations accompany [the manuscript](../manuscript/sequence-hod.pdf) and its [claim ledger](ChH-ledger.md). The main comparison identifies the ordinal order and the permitted streams when a block of positions with short labels is placed before an old position with long labels. The family of blocks can be external to the collapsed model. The two products used in each comparison have only finitely many blocks, even though the individual blocks can be uncountable.

## ChH01–02. The bounded product relation

Work in a transitive choice model $D$ of ZFC. A block at an inaccessible $\lambda$ uses one short extender $U$ on $\lambda$ and length $\ell<\lambda$. Its extender has rank below the next inaccessible above $\lambda$. A finite family of blocks uses distinct critical points and the order of the critical points. For a finite support $u$ let $u(p)$ be the finite increasing tuple of seed indices at the used position $p$. Either omit empty tuples or use the one-point component there. The domain and the product test, for the positions $p_0<\cdots<p_{m-1}$, are

$$
 X_u=\prod_{r<m}[\lambda_{p_r}]^{|u(p_r)|},
 \qquad
 X\in W_u\quad\Longleftrightarrow\quad
 (\forall^{U_{p_0,u(p_0)}}x_0)\cdots
 (\forall^{U_{p_{m-1},u(p_{m-1})}}x_{m-1})\
          (x_0,\ldots,x_{m-1})\in X.
$$

Here $U_{p,c}$ is the component at seed $c$ of the extender used at $p$, and $\forall^V x$ means that the indicated condition holds on a member of $V$. The empty product is a singleton. The finite product is at least as complete as the least completeness bound of its factors. For example, for a list of positive two-factor tests of smaller length, intersect the large outer sets on which the inner sections are large. For each surviving outer argument the intersection of the inner sections is still large. Induction gives the finite assertion.

At a position where two supports differ, project from the increasing enumeration of the union of the labels. At a newly added position omit the corresponding variable. Each projection carries the refined product to the old one by the component projection laws, one position at a time. To check any finite collection of comparisons use the union of all involved supports. On that domain the usual linear order laws follow by intersecting the large sets for the given comparisons.

For a family $P$ and a bound $\beta$ use functions into $\beta$. If there is a descending chain in $D$, the supports may grow along it. Pull the $n$th term back to the cumulative union of the supports up to $n$. For each adjacent pair the inequality now uses the later support. At any one position, the outstanding requirements are large sets for possibly different finite seeds of one extender. They say that the assigned arguments leave all the corresponding finite remaining tests large. Simultaneous realization in $D$ gives a single assignment for that position, so projections at the position agree across the whole chain. Traverse the countable ordered union of used positions this way. Since an individual inequality has finite support it becomes true after finitely many of its own requirements are dealt with. This would realize an actual descending sequence.

The quotient order type $K_P(\beta)$ therefore exists in $D$. An ordinal ranking in $D$ witnesses wellfoundedness in every ambient universe under consideration. Changing the bound to a larger one gives an initial-segment inclusion. If a larger-bound term is below an old term, compare on the union of their supports. On a large set its value is below $\beta$, so this also holds on its own support by projection. For $\beta>0$ use zero elsewhere. For $\beta=0$ there is no old term. The predecessors of the constant $\beta$ are exactly the classes with representatives into $\beta$. Thus positions $[u,f]_P$ computed at any sufficient bound are absolute and the constant $\beta$ has position $K_P(\beta)$.

## ChH03–05. Interchanging the two tests

Suppose a test $R(x,y)$ has lower domain $X$ and higher domain $Y$. Write $V$ for the higher ultrafilter and assume $|X|$ is below its completeness. Put

$$
                 S=\{x\in X : \{y:R(x,y)\}\in V\}.
$$

For each $x$ choose the $V$-large side of its section. On the intersection of those sides, the set of $x$ passing the test is exactly $S$. This gives the same truth value for either ordering of the two ultrafilter quantifiers. The argument also works inside any of the outer tests by first holding their arguments fixed.

For one lower block $L$ at $\mu$ and a higher one $H$ at $\lambda$, we compare $K_H(K_L(\beta))$ and $K_L(K_H(\beta))$. Take $\beta>0$. For each $y$ on a high support $v$, represent $f(y)<K_L(\beta)$ by some low term. The low block positions number less than $\mu$, and all seed labels for the low block lie in a set of size below $\lambda$ by the rank bound. Therefore the set of possible finite low supports has size below $\lambda$. One support $u$ occurs on a high large set. On that set write $f(y)=[u,g_y]_L$ with values of $g_y$ below $\beta$. Use a default function into $\beta$ for other $y$.

For a second term use $v',u'$ and $g'_{y'}$. Compare on the respective unions and suppress the projections. The comparison on the left below is equivalent to the one on the right by the preceding argument.

$$
 (\forall^{W_{v\cup v'}} y)(\forall^{W_{u\cup u'}} x)\
       g_y(x)<g'_y(x)
 \quad\Longleftrightarrow\quad
 (\forall^{W_{u\cup u'}} x)(\forall^{W_{v\cup v'}} y)\
       g_y(x)<g'_y(x).
$$

The identical calculation for equality removes dependence on the representatives. The resulting order embedding sends $[v,f]_H$ to

$$
               \bigl[u,\ x\mapsto[v,\ y\mapsto g_y(x)]_H\bigr]_L .
$$

This proves $K_H(K_L(\beta))\le K_L(K_H(\beta))$. The zero case is immediate.

For disjoint families $P,Q$ the variables of each finite joint term already include the two finite supports, one on each family. Bring the $P$ variables outside the $Q$ variables by adjacent swaps. Every swapped pair has unequal criticals. No interchange occurs between two places of a single block. Sending the term on the joint domain to

$$
                      \bigl[u,\ x\mapsto[v,\ y\mapsto h(x,y)]_Q\bigr]_P
$$

gives an order embedding below $K_P(K_Q(\beta))$ when $h$ takes values in $\beta$. Every $Q$ term of position $\alpha$ goes to the constant $\alpha$. Including the old $Q$ terms in the joint order also gives a lower bound. Thus, for the position of that same term $t$,

$$
          [t]_Q=\alpha
           \quad\Longrightarrow\quad
          \alpha\le [t]_{P\cup Q}\le K_P(\alpha).
$$

## ChH06–08. Moving ordinals and moving positions

For a family of blocks at distinct criticals choose, if possible, the least ordinal $\beta$ moved by infinitely many. Choose a strictly increasing sequence of their critical points, omitting the possible one at $\operatorname{cf}^D(\beta)$. A block $L$ on this sequence admits a term of position $\beta$ below the constant $\beta$. At a successor of $\xi$ its value is at most $\xi$ on a large set. At a limit of cofinality below the critical, use a cofinal sequence in $D$. If every corresponding bound failed on a large set, intersect those sets by completeness to obtain a value outside $\beta$. At a limit of larger cofinality the finite domain size suffices. This proves that for some $\xi<\beta$, $K_L(\xi)\ge\beta$.

All sufficiently late $H$ fix this $\xi$. Thus

$$
 K_H(\beta)\le K_H(K_L(\xi))\le K_L(K_H(\xi))
                  =K_L(\xi)<K_L(\beta).
$$

From any block on the sequence one can move sufficiently far out to decrease its image of $\beta$ strictly. This contradicts wellfoundedness. The family and the choice of later blocks can be made outside $D$, since each individual quotient is computed in $D$.

Now use the long iteration from [the extender construction](ChA-notes.md). For a countable list $B$ of positions with order type $\zeta$ and $s\in B$, let $\gamma=\gamma(s)$ be its place in the list. Work in $D_0=M_\zeta$ with top $\Delta=\kappa_\zeta$. The old subhull $D[a]$ for finite $a\subseteq B$ consists of terms using only those places. At $s$ one has the retained objects

$$
        \lambda_s=i_\gamma(\kappa),\qquad
        d_s=i_\gamma(\theta_*),\qquad U_s=i_\gamma(F).
$$

These are literal earlier values. For example, $F$ has hereditary size at most $\theta_*$ in $M$, since its component tests use subsets of finite powers of $\kappa$, and $2^\kappa<\theta_*$. All countable component data and assignments for these tests lie in $H_\Theta^M$, as do the requisite tests of completeness. Witnesses to failure of inaccessibility through $\theta_*+\omega$ have hereditary size below $\Theta$ since ChA:local excludes any inaccessible in $(\kappa,\Theta]$ in $M$ and $\Theta$ is strong limit. The rank and completeness assumptions of the product proof therefore hold already for $F$ in the first full target.

Represent $F$ by a finite long seed in that target and transfer the bounded representation to stage $\gamma$. Later maps retain the value $U_s$, so this is a term at just $s$. The image in the long iteration of every ordinal below $\kappa$ is the original ordinal. Thus a movement assertion about $\alpha\in D[a]$, a block length $\ell<\kappa$, and a pivot $s\notin a$ uses, respectively, the positions in $a$, no positions, and only $s$. The assertion is expressed by a set quotient of terms with values below $\alpha$.

To stretch this pattern, let $j$ be the number of members of $a$ preceding $s$. Place those $j$ members first in order, then leave an interval of type $\omega$ for the moving pivot, and place the rest of $a$ in order after the interval. This includes the cases $j=0$ and $j=|a|$. Take a full iteration containing this list. All choices of a pivot in the interval give the same truth value to the movement assertion, by the finite product tests for the old terms. A positive answer gives infinitely many movers of one ordinal in the longer model. Therefore every block avoiding $a$ fixes $\alpha$. For a finite family use the composition bound on disjoint parts successively. Taking $a$ empty shows that the top $\Delta$ is fixed.

## ChH09–11. The expanded product dictionary

Take an internal finite family $Q$ of the given blocks at old positions. For each inserted place at $s$ with label tuple $c$, the corresponding support of the product uses $i_\gamma(c)$ at that place. For a base function $f$ and old seed tuple $v$ the product function is $i_\zeta(f)$ evaluated with $v$ in the old coordinates and variables for the inserted coordinates. All arguments are below $\Delta$.

To check the order, remove the largest used old position first. When a short argument $u$ is chosen at that pivot it is a tuple from $\lambda_s$. The old embedding with critical $\lambda_s$ fixes $u$ and every earlier argument. Its component test is therefore performed with those arguments held fixed. The short component is present in the target with exactly the earlier domain and membership test. Thus the outer test on $u$ uses that component, and the inner one uses the long component at the pivot. Multiple short arguments at the same pivot keep their original order. The resulting assertion over the preceding stage has the same form at the next earlier pivot, with the already removed tests incorporated into its formula. Unused stretches are removed by elementary pullback. This proves the forward calculation with all parameters.

For the converse, a component of $U_s$ may use any ordinal $\beta<d_s$. The pointwise labels available in a displayed expanded term must come from the old ground $M$. First use the old iteration up to $\gamma$ to write

$$
                \beta=i_\gamma(g)(w),\qquad
                g:\kappa^n\longrightarrow\theta_*
$$

for old seed arguments $w$ below $\lambda_s$. If needed replace values outside the displayed bound by zero. Since $\operatorname{cf}^M(\theta_*)>\kappa$, the range of $g$ is bounded there. It belongs to $H_{\theta_*}^M$ and can be represented as $i_F^M(G)(c)$ for a finite tuple $c$ of short labels and a ground function $G$ into $V_\kappa^M$.

The bounded evaluation of this last equation, transferred to $M_\gamma$, is the same in $D_0$. Indeed, in $M_\gamma$ the terms using the short support and functions into $V_{\lambda_s}$ number at most $d_s\cdot 2^{\lambda_s}$. The functions, supports and term relation, together with their bounded quotient, have hereditary size below $i_\gamma(\Theta)$. This gives the same data in the long successor by hereditary coverage. Subsequent steps have critical above all this bounded data and fix it. Consequently the one-step map $j_s$ for $U_s$ over $D_0$ satisfies

$$
                i_\gamma(g)=j_s(i_\gamma(G))(i_\gamma(c)).
$$

For an explicit representative on the component with seed $i_\gamma(c)$, take the function sending $x$ to $i_\gamma(G)(x)(w)$, with zero as default if the value is undefined or outside $\lambda_s$. This works because $j_s(w)=w$ and the desired ordinal $\beta$ is below $j_s(\lambda_s)$. The component for the union of this seed and $\{\beta\}$ therefore makes the representative equal almost everywhere to the projection at $\beta$.

For finitely many coordinates take the union of the new pointwise labels. On the union with the original seed all the coordinate equalities hold together. The new tuple has the prescribed order almost everywhere, so one may substitute it in the original function, with a default on failure. Making these substitutions in every used position gives the same value modulo the product. The resulting function $h$ in $D_0$ has the form $i_\zeta(H)(v)$ for old seed arguments $v$. At the base level apply $H$ to its old arguments and then apply the result to the new argument tuple. Use zero if the second application is undefined or outside $\kappa$. After transport this gives $h$ on the whole product domain. This proves surjectivity onto the quotient, including terms using non-pointwise seeds.

## ChH12–15. Compatibility and streams

Let $Q$ contain just the attachments to a finite $a\subseteq B$. Work first with all old positions still present. The product order has length $K_Q(\Delta)=\Delta$. For $e:\bar D\to D_0$ the uncollapse of $D[a]$, set $e(\bar\Delta)=\Delta$. The ordered list of extenders and lengths of $Q$ lies in the range of $e$. A block length given by a countable arrangement of singleton and $\omega_1$ parts is computed in $M$ from its countable pattern and the true $\omega_1$. The length is below $\kappa$, as is every index of an individual place in the block. The uncollapse therefore fixes all these indices.

The finite product in $\bar D$ has its own ordinal top $\bar\Delta$. For a term computed in $\bar D$ the transported ground functions and ordinary long seed arguments are the corresponding ones at $a$ in $D_0$. At each short position, its pointwise seed tuple is itself an old seed tuple at the pivot. Consequently leaving the corresponding arguments variable in the transported function gives the image of the smaller product function by $e$. A comparison and the order position of each term are computed by the bounded quotient, so the larger ordinal value is the image of the smaller one by $e$. Conversely every term supported on $a$ and its attachments has this form, from the dictionary in the smaller model. The exact set of positions reached is

$$
                     e\,''\bar\Delta=D[a]\cap\Delta.
$$

For $a\subseteq c\subseteq B$ finite, add the family $P$ of blocks at the positions in $c\setminus a$. A term with position $\alpha$ in the preceding display has its new position between $\alpha$ and $K_P(\alpha)$. The two endpoints agree by the finite movement argument. This proves compatibility with enlargement of the finite family while leaving every old position available. The argument does not require that all members of an infinite family be simultaneously coded in $D_0$.

Take the union over finite groups of old positions. Comparisons between any two terms occur in the part given by the union of their finite group supports. Every old ordinal belongs to some such part. This proves the identification after undoing the collapse of $B$. In particular an old term supported away from every pivot with a nonempty block has its original ordinal value, since the finite family on its own support is empty.

For a limit suitable $B$ use one pivot per terminal tail. Give each inserted position the group of its pivot. For a permitted stream in either order, choose for each entry a representation on the other side within the same finite group support. The union of these projected supports remains inside one suitable sublist. This is precisely the traversal criterion of [the supported-stream construction](ChD-notes.md). Hence the admitted streams coincide in original ordinal coordinates. Their entries can be arbitrarily high in the trace. In particular, when predicates from these streams are used over a smaller cut, both structures use the same restrictions to that cut. The defining recursion now gives equality of the stage calculations with all inserted positions included.
