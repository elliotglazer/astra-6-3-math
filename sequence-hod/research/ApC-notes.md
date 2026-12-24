# Recovering a rank from finite tests · Working derivations

This is an original calculation for the appendix on finite tests in [the paper](../manuscript/sequence-hod.pdf). The construction comes from *Coding a rank into the Chang model*, December 14 draft, §§1, 3.1 and 5, particularly the tests of Definition 1.1 and the recovery problem of Proposition 5.4. The proofs here and in the paper are independent of any assertion of that draft. [The ledger](ApC-ledger.md) records the interfaces with the tower and the upper bound.

## ApC01–ApC02. A finite family of readings

Use the common-ordinal models $N\subseteq E\subseteq V$ and $C=C^V$. The ordered position set $T$ is in $N$ and has $E$-size below $a$. An allowed support has finite rows, with $o(n^{d(z)})$ positions in the block $I_z$ of row $n$ for each fixed label $z$. The charts $S_i$ in the tower dominate all such supports of $N$ modulo finite, and each assignment $v_i$ is given by an increasing cofinal stream $q_i$ in $a$. Write
$$
    D_i(t)=B(v_i(t))\qquad(t\in S_i).
$$
For every $i$ there is a row $n_i$ after which
$$
   |D_i(t)|=b,\qquad
   v_i(t)\le\min D_i(t)\le\max D_i(t)<v_i(t')
$$
whenever $t'$ immediately succeeds $t$ in $S_i$. Thus the order of the whole blocks is read from the order of their positions in this chart. Every block at a late interior position is strictly between the last point of the left endpoint block and the first point of the right endpoint block. These two bounds agree on a tail for any two charts by eventual agreement on endpoints. In particular the intervals from the first chart are separated and move cofinally through $a$.

Fix once and for all a tail of positive integers on which the first chart gives the bounds $L_n,R_n$ in the paper. For a family of finitely many selectors or fillings, put the domains, values and the two bounds into a single ordinal stream. For example, code a filling with row set $A$ by an indicator for $n\in A$, a length, and the entries in increasing order padded by zeros. Use integer pairing to code the resulting countably many coordinates. All these objects lie in $C$. The test for eventual inclusion in each $H\in\mathcal H$ has the form
$$
    (\forall H\in\mathcal H)(\exists j<\omega)
    (\forall n\in A)\ [n\ge j\ \Longrightarrow\ Y_n\subseteq H].
$$
The parameters of this definition and the evaluated countable objects agree in $C$ and $V$.

The combined stream is in some $E[q_i]$. In that universe, where $B$ is available, set
$$
               D=\bigcup_{t\in S_i}D_i(t).
$$
After dropping the finitely many exceptions to $Y_n\subseteq (L_n,R_n)$, the map $n\mapsto\min(Y_n\setminus D)$ on the nonempty differences is strictly increasing. If its domain is infinite, enumerating the rows in increasing order gives a cofinal stream in $a$ in $E[q_i]$. Each test above holds for its entries, and none is in $D$. The third finite test forbids this. This step would fail if the exceptional points were chosen from an object unavailable in the individual extension $E[q_i]$. The capture of the whole filling supplies the object. Selectors give the same argument with singleton rows.

Any finite collection of early blocks of $q_i$ is bounded. Thus after discarding further initial rows all the retained positions have unique readings. Their positions can themselves be padded into an $\omega$-list from $T$ with a list of lengths. By ApA:capture both lists are in $N$. This argument applies to arbitrary row-finite selections made in $V$, including choices from intervals defined using other readings. The rate tests are absolute since all the labels are checked in one fixed set $L\in N$ and each rate is a comparison of sequences of integers. No wellorder of $L$ in $N$ is required.

Conversely, for an allowed support take a chart covering it on a tail, using whole blocks at its positions for a filling or a single point at its one position per row for a selector. The second finite test applies to the one chart supporting all these choices. When comparing finitely many such objects we may increase the chart index. Indeed for $i<j$, on all sufficiently late rows $S_i\subseteq S_j$ and $D_i(t)=D_j(t)$ for positions of $S_i$ on those rows. Thus each old reading persists. A second reading on another chart has to agree on a tail by uniqueness on a common later chart.

## ApC03. The exact endpoint contribution

Fix a row with two selectors $x(n)<y(n)$, at positions $u_n,v_n$ on one chart. Write $P_n$ for the open interval of positions between them in the full column. For a position $t$, enumerate the $b$ points of its representing block from index $0$. Suppose the two selected points have indices $i_n,j_n$ in their blocks. If $u_n<v_n$, the two boundary positions contribute at most
$$
                    (b-1-i_n)+j_n
$$
points strictly between the selectors. If $u_n=v_n$ they contribute at most $j_n-i_n-1$. In either case the remaining contribution of any filling with underlying positions $s_n$ is at most $b|s_n\cap P_n|$. A coarser upper bound including endpoints is $b(|s_n\cap P_n|+2)$.

Suppose on an infinite set of rows the $P_n$ are finite and their union is allowed. Take all positions there together with the endpoints $u_n,v_n$. The union is still allowed, since each fixed restricted block receives at most two additional points per row and all exponents are positive. Realize the union by whole blocks. Its count is exactly $b|P_n|$ plus the appropriate boundary contribution on late rows. For any competitor, move to a later common chart. It cannot insert any position between these selectors beyond the full interval of positions already used. The quantified conclusion is
$$
  \exists Y\ \forall Z\ \exists n_Z\ \forall n\ge n_Z
           \quad h_Z(x,y;n)\le h_Y(x,y;n)
$$
along the specified rows. A bound independent of the competitor would require further justification and is unnecessary.

## ApC04–ApC05. Checking the two growth thresholds

The vertex tests of degree $d$ require $h_Y=o(n^d)$ for every filling $Y$, and improvement over each $Y$ by at least $n^{d-1}$ eventually by some $Z$. They persist on every infinite restriction. To see the second assertion extend the input by empty rows, apply the original condition, then restrict the output. The column number in the powers is unchanged.

For the pair of first and last positions in $I_z=\omega+1$, the intermediate positions are infinite. If $e=d(z)$, then for a given competitor $Y$ the number $k_n$ of its intermediate positions is $o(n^e)$. Use
$$
                   k_n+2+\left\lceil n^{e-1}/b\right\rceil
$$
such positions and their whole blocks. The ratio to $n^e$ is at most $k_n/n^e+3/n^e+1/(bn)$, tending to zero even for $e=1$. The count gains the required $n^{e-1}$ after covering all possible endpoint effects. The upper estimate of ApC03 proves the other vertex test.

Conversely, in an arbitrary degree-$d$ vertex, choose $\min(n^d,r_n)$ unrestricted positions in each $P_n$, where $r_n$ is the number available, possibly infinite. This selection is automatically allowed. Using all copies gives the lower bound $b\min(n^d,r_n)$ for an admissible count. Hence $r_n<n^d$ eventually and $r_n=o(n^d)$. Two restricted blocks in $P_n$ would put a whole intervening $\omega$ of unrestricted positions there. If no restricted block occurred on infinitely many rows then saturation as in ApC03 on those rows would exclude improvement. In particular coincident endpoint positions cannot persist.

There is now exactly one label on each late row. A useful common argument works whenever we restrict to rows on which *every* selection from $P_n$ of at most $n^d$ positions per row is allowed. On those rows, selecting $\min(n^d,|P_n|)$ positions shows $|P_n|<n^d$ eventually by the first test. The unions of the whole remaining intervals are then allowed by the restriction hypothesis and saturation excludes the second test. There are two cases in which this argument applies.

1. Infinitely many different labels allow restriction to an infinite subsequence of distinct labels. Any one fixed restricted block then occurs in at most one row in the selection, so its rate tends to zero.
2. A recurrent label of color $e>d$ allows restriction to the rows of that one label. Its rate is at most $n^{d-e}$.

This uses exactly the pointwise ideal bound. A bound uniform in $z$ would change the first case. Finally on rows of a recurrent label of color $e<d$, put every unrestricted position in the filling, obtaining at least $br_n$ points. The possible further gain is bounded by $2b+b\,o(n^e)$. Dividing by $n^{d-1}$ gives a quantity tending to zero since $d\ge 2$ and $e\le d-1$. Hence the only possible recurrent color is $d$, and each vertex has a unique color.

The lower threshold matters. Replacing the improvement by just one point for all $d$ would let the constant vertex of any smaller color pass both tests at $d$. Its counts are already $o(n^d)$ and its true improvement requirement is at least one. The selected power excludes this ambiguity while the preceding construction realizes the requirement at the intended color.

## ApC06–ApC07. Marker ranks under all restrictions

On late rows the left position of a vertex is in its restricted block. Starting in any earlier separator leaves an infinite tail of that separator before this block. Starting in an earlier restricted block leaves its whole following separator. The right position may be in the same block or its following separator. Consequently increasing distinct labels leave infinitely many free positions between the right selector of the first vertex and the left selector of the second. Using $n^m$ of them for $m$ the larger color realizes the required filling. In the reverse order the selector inequality fails. If the labels agree infinitely often, restrict to a recurrent common label. With the selector inequality the only intervening positions are in this fixed block of color $m$. The rate and ApC03 exclude the $n^m$ count on this subsequence. Thus the comparison is exactly strict eventual order of labels.

For a fixed marker color, its side and length $k$ are fixed. The index of $u=(u_0,\ldots,u_{k-1})$ in lexicographic order is the ordinal sum
$$
             \sum_{i<k}(J')^{k-1-i}\cdot u_i .
$$
Here the powers and products are ordinal operations. All earlier words split according to their first coordinate of disagreement. At coordinate $i$ there are $u_i$ successive choices, each with the remaining tail of order type $(J')^{k-1-i}$. These classes occur in increasing order of $i$, and the empty sum is zero. This gives the same indexing in $C$ and $V$.

For a vertex $w$ let $\beta$ be the least index of a recurrent label. Any predecessor has a recurrent label below $\beta$, by restricting to infinitely many rows of that least label of $w$. Conversely every label of smaller index gives a constant-label predecessor since only finitely many rows can have nonrecurrent labels. The comparison is well founded and its rank therefore satisfies
$$
        \operatorname{rk}(w)=
        \sup_{\alpha<\beta}(\alpha+1)=\beta.
$$
The rank of this set relation also agrees in $C$ and $V$. No illfounded subset in $C$ is possible, and each rank recursion there remains the rank recursion in $V$ because the vertex and predecessor sets agree.

As a check on purity, when $k=1$ take the two markers of one side at the letters $0,1$ and alternate their constant vertices by parity of the row. This is a vertex of the same color. Restricting a filling to its even and odd parts and combining the two improved fillings proves the second test, and a finite union preserves the upper rate. Its rank is zero overall and on the even rows if the lesser letter is used there, but one on the odd rows. The all-restrictions test discards it. In general the minimum recurrent index persists under every infinite restriction precisely for an eventually constant label. Every recurrent label is isolated by its own infinite row set, and finite range leaves only finitely many exceptions to the unique recurrent value.

## ApC08–ApC10. Quantifier order in decoding and closure under preimages

First fix the proposed word $z\in(J')^\omega$, then one degree-one vertex $v$ on the whole tail. For each $k<\omega$ seek some two pure markers for the two sides of $z\upharpoonright k$, bracketing $v$. A recurrent label of $v$ belongs to $X$ by its color. At any fixed $k$ arbitrarily late occurrences of that label remain after both marker labels and both comparisons have stabilized. Hence the label agrees with the proposed word on $k$ letters. The same recurrent label works in this argument at every $k$. We never intersect countably many tails. Reversing the first two witness quantifiers could permit approximation by different words for successive lengths. Every actual $z\in X$ has the constant vertex and markers needed. The decoding uses $\mathcal H$, the two endpoint streams and ordinals inside $C$. In particular there is no need to identify the class of ground generics there.

The two integer tags and alternating letters recover the preimage relations of equality and membership for $e$ on $J^\omega$, common to $C,N,V$ by ApB:upper. Form the quotient in $C$. Each of its classes is the full class in $V$, because the domain and the relations agree. The original surjection identifies this quotient with $(V_\kappa^N,\in)$ in $V$. For the collapse in $C$, set the value at a class equal to the set of values of predecessor classes, by wellfounded recursion. This agrees in $V$ with the original value of $e$ at every representative, by induction and transitivity of its range. In particular $e$ itself belongs to $C$.

Now a subset $Y$ of the range belonging to $C$ has a preimage on $J^\omega$ in $C$. By ApB:upper this preimage belongs to $N$, and so does $Y$ by applying $e$ in $N$. For the rank equality, induct on actual rank below $\kappa$ for sets of $C$. Assuming the assertion at all lower ranks puts every member of the current set in $V_\kappa^N$. The subset argument places the set in $N$ and the rank bound places it in $V_\kappa^N$. The reverse inclusion follows directly from the collapse and absoluteness of rank. The assumption $J>0$ licenses the upper bound even when $J=1$, and the marker alphabet $J'=\max(J,2)$ still carries both tags.
