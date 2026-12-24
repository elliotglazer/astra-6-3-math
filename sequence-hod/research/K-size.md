# The size of a full Chang rank with one measurable

This note uses the stage and appearance lemmas K:stages and K:hull of the [manuscript](../manuscript/sequence-hod.pdf). It gives a direct proof using an ultrapower in the choice model supplied by the full rank. All constructions in the proof are set constructions in the indicated universes.

## Result

Let $U\models\mathsf{ZFC}$, let $C^U=L(\mathrm{Ord}^\omega)^U$, and suppose $W=V_\lambda^{C^U}\models\mathsf{ZFC}$. If $\kappa$ is measurable in $W$, then
$$
 |\lambda|^U=\big|(\kappa^+)^W\big|^U
             =\big|(2^\kappa)^W\big|^U .
$$
In particular the ambient size of $\lambda$ is either $|\kappa|^U$ or its immediate successor. In the second case
$$
 W\models 2^\kappa=\kappa^+,\qquad
 (\kappa^+)^W=(|\kappa|^U)^{+U}=|\lambda|^U .
$$
The hypothesis concerns just one measurable of $W$. The argument uses Choice in $U$ and $W$.

Write $C_\alpha^D$ for the construction stage of the Chang model in a choice universe $D$. For an infinite cardinal $\eta$ of $D$, write $H_{\eta^+}^D$ for the elements with transitive closure, including the element itself, of size at most $\eta$ there. This notation for hereditary size is separate from sequence HOD.

## A size calculation for stages

In any choice universe $D$, if $\eta^\omega=\eta$, then
$$
 C_{\eta^+}^D=H_{\eta^+}^D\cap C^D .
$$
Indeed K:hull gives the inclusion from right to left. Conversely each stage at $\alpha<\eta^+$ has size at most $\eta$. At a successor, there are at most $\eta$ formulas with finite tuples from the preceding stage, and the transitive closure added from the stream space $\alpha^\omega$ has size at most $\eta$. At a limit below $\eta^+$ the union has at most $\eta$ terms. Transitivity now gives the other inclusion. The full stage $C_{\eta^+}^D$ has size at most $\eta^+$.

For each $\alpha<\eta^+$ the history of stages through $\alpha$, together with the set satisfaction relations for those stages, also has hereditary size at most $\eta$. The assignments are finite tuples and there are countably many formula codes. All streams into any ordinal below $\eta^+$ are individually in $H_{\eta^+}^D$, as is each of these stream spaces. Thus $H_{\eta^+}^D$ satisfies the first-order assertion that the stage recursion with the indicated satisfaction data exists through every ordinal. The assertion uses the operations of K:stages on the displayed sets, so no global power-set axiom inside $H_{\eta^+}^D$ is needed.

## Comparing the two universes

Let $\eta$ be an infinite cardinal of $W$ such that $W\models\eta^\omega=\eta$. Put $t=|\eta|^U$. All countable lists from $\eta$ in $U$ belong to $W$ by K:stages. Consequently an enumeration in $W$ of the streams into $\eta$ witnesses $t^\omega=t$ in $U$. Suppose that $t<|\lambda|^U$. Then $(t^+)^U\le\lambda$.

For any $x\in H_{\eta^+}^W$ we have $x\in C^U$, and the bound in $W$ on the size of its pointed transitive closure gives the bound $t$ in $U$. K:hull in $U$ places $x$ in $C_{(t^+)^U}^U$. Since the index is a limit ordinal, $x$ appears strictly before $\lambda$ even if $(t^+)^U=\lambda$. K:stages gives $C_\alpha^U=C_\alpha^W$ for $\alpha<\lambda$, so $x\in C^W$. Applying the preceding calculation **in $W$** gives
$$
 H_{\eta^+}^W=C_{\eta^+}^W
 \qquad\text{if}\qquad |\eta|^U<|\lambda|^U. \tag{1}
$$
The two applications of the appearance bound use their respective successor cardinals. They require no agreement on those cardinals.

## The obstruction at the power of a measurable

Work inside $W$ for this entire step. Put $\nu=2^\kappa$, $\Theta=\nu^+$ and $B=H_\Theta$. Then $\nu^\kappa=\nu$, by coding subsets of $\kappa\times\kappa$. We show
$$
 B\ne C_\Theta^W . \tag{2}
$$

Let $c$ be the least measurable in $W$, so $c\le\kappa$. A nonprincipal $c$-complete ultrafilter $\mu$ on $c$ has hereditary size at most $\nu$ and belongs to $B$. For each ordinal $\xi\le\kappa$ all subsets of $\xi$, sequences of such subsets of length at most $\xi$, and cardinality tests on $\xi$ are present in $B$. All candidate ultrafilters on $\xi$ in $W$ have hereditary size at most $\nu$. Thus $B$ recognizes $c$ as its least measurable, a definition without parameters.

Take the ultrapower of the set structure $(B,\in)$ in $W$ by $\mu$ using all functions $c\to B$ in $W$. Every such function itself belongs to $B$, by regularity of $\Theta$ and $c<\Theta$. The membership and equality tests are taken modulo $\mu$. For the existential step of the formula induction, Choice in $W$ gives representatives by selecting witnesses in $B$ at each successful index, with a default elsewhere. A descending membership sequence would give a descending sequence of sets at an index in the intersection of countably many large sets. Thus the ultrapower has a transitive collapse and the map by constant functions is elementary. Denote it by $j:B\to M$.

We verify $M\subseteq B$. For a fixed function $f:c\to B$ take a transitive set $X$ containing its range as a subset and containing a default element, of size at most $\nu$. Such $X$ exists by the hereditary bound on the values and $c\le\nu$. The terms represented by functions into $X$ have transitive image in the collapse. Indeed if $[h]\in[g]$ and $g$ takes values in $X$, then $h$ takes values in $X$ on a large set and can be changed to the default elsewhere. The image contains $[f]$ and has size at most $\nu^c=\nu$. Thus the pointed transitive closure of each collapsed term has size at most $\nu$, proving the inclusion.

Ordinal images dominate their arguments, so $M$ has height $\Theta$. It contains every stream of ordinals below $\Theta$ in $W$. For such a stream choose in $W$ a representative $f_n$ for each entry in $M$. The function $i\mapsto\langle f_n(i):n<\omega\rangle$ takes values in $B$ by regularity. Its term is the given stream, since $j$ fixes $\omega$ and each natural number. By elementarity $M$ has histories of Chang stages through every ordinal of $M$, using the assertion verified in the size calculation with $\eta=\nu$. Each such history is genuine. At successors the stream space is full by the preceding argument, and satisfaction for the preceding set structure agrees by induction on formulas. At limits all smaller indices occur. Transitivity therefore gives $C_\Theta^W\subseteq M$.

If $B=C_\Theta^W$, we obtain $M=B$ and $j$ must fix the parameter-free least measurable $c$ of $B$. But every final segment of $c$ is large by nonprincipality and $c$-completeness, so the collapsed identity term is strictly above every $j(\xi)$ for $\xi<c$ and strictly below $j(c)$. Hence $j(c)>c$. This proves (2).

## Finishing the calculation in the ambient universe

Put $\nu=(2^\kappa)^W$. Since $\nu^\omega=\nu$ in $W$, (1) and (2) give $|\lambda|^U\le|\nu|^U$. The reverse inequality follows from $\nu<\lambda$.

If $|\kappa|^U=|\lambda|^U$, the ordinal $(\kappa^+)^W$ lies between $\kappa$ and $\lambda$, giving the desired equality. Otherwise $W\models\kappa^\omega=\kappa$. Indeed in $W$ the measurable $\kappa$ is regular and strong limit. Regularity follows since no partition into fewer than $\kappa$ bounded pieces can cover $\kappa$ by completeness. For $\xi<\kappa$ an injection of $\kappa$ into $\mathcal P(\xi)$ would yield a large set of constant images by intersecting the $\xi$ large sides deciding each bit. This proves the strong limit assertion. Streams are therefore bounded, and below each bound their number is smaller than $\kappa$.

Now apply (1) at $\eta=\kappa$. Every $W$-subset of $\kappa$ belongs to $H_{\kappa^+}^W=C_{\kappa^+}^W$. Stage counting in $W$ bounds their number by $\kappa^+$, and Cantor's theorem gives equality. Hence $|\lambda|^U=|(\kappa^+)^W|^U$. In this strict case $(\kappa^+)^W\ge(|\kappa|^U)^{+U}$ by size. The latter ordinal is then below $\lambda$, so is a cardinal also in $W$ above $\kappa$. By minimality of the successor in $W$ the two ordinals are equal, proving the remaining assertions.
