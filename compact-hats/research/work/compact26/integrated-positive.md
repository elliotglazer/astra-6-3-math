# Hat guessing under strong and almost strong compactness

**Proof checks for §§1–5, version 1.0.0.** The source SHA-256 is
AC66E34840F5B2DB83EAFFAE9E9FB55FD419D5942036B8094102E21334E5909B.
I found no gap in the positive argument. The equality in Theorem 1.1 uses the ordered two-position upper bound. The consistency and choiceless upper bounds announced in §1 have separate proofs outside Part I.

## Rows and freeness

* In Lemma 2.1, deleting a surviving seat from the visible data leaves both winners of the successive tie-broken comparisons unchanged. After the first removal the row is the same, so the second comparison really is among the same thresholds with only that surviving seat omitted. Exactly one member of each remaining pair scores. Ties and repeated stacks cause no exception. In Lemma 2.2, $2^{|B|}m<\lambda$ uses only a product of two fixed smaller cardinals, even at singular $\lambda$. The CH variant takes the least real coding each countable order type, so it uses no sequence of arbitrary choices.
* In Lemma 3.1, a union of cofinal representatives over all ultrafilters has size at most $\delta$ since $2^{2^\theta}<\lambda<\delta$. Closing under finite maxima makes failure of pointwise cofinality give a single ultrafilter defeating its own representatives. The refinement tree has at most $\delta$ **finite nodes**. For each captured set, the pairs consisting of a level of finiteness and a finite size take countably many values on $\theta$. Since $\operatorname{cf}\theta>\omega$, one pair occurs unboundedly often. The corresponding node captures only finitely many sets. This counts nodes without bounding the number of branches.
* In Lemma 3.2 the recursion can involve $\delta$ requirements even at an early stage. Strict cofinality above $\delta$ supplies a strict upper bound because the quotient is linear. Regularity of each active factor puts the club supremum in that factor. For a set $w$ of size **at most** $\lambda$ without a last point, $\beta=\sup w<\delta$ by regularity of $\delta$, and $\operatorname{cf}\beta<\lambda$ since this cofinality is regular and $\lambda$ is singular. Each bounded piece of $w$ lies in a proper initial segment, so induction on order type applies even when a piece still has cardinality $\lambda$. For pieces $\xi<\eta$, the middle comparison between $c_{\xi+1}$ and $c_\eta$ is equality at adjacent endpoints and follows from the single set $G_{\beta,c_\eta}$ otherwise. Only finite intersections are taken in the product ultrafilter. The graph coordinates then prevent collisions. This proves the inclusive bound directly.

## Internal enumeration and reflection

In Proposition 4.1 the external successor $\delta=(\lambda^+)^V$ remains a regular cardinal in $M$. An injection from $\lambda$ into any smaller power set in $M$ would persist in $V$, so $\lambda$ remains strong limit. Closure at $\theta<\nu$ preserves its cofinality and gives the same function space $\lambda^\theta$ in both models.

If $(2^\lambda)^M>\delta$, apply Lemma 3.2 **inside** $M$. Hypothesis (2) gives a transversal in $V$ for each external set of fewer than $\kappa$ indices by restriction. Apply $j$ to this assertion in $V$, with the internal family now a ground parameter. The transversal on $b$ pulls back along $j$ because each member of the family has an enumeration of length $\theta$, fixed index by index. This contradicts $\delta>\lambda$. In the reverse direction an internal enumeration of the common function space shorter than $\delta$ would have external size at most $\lambda$, contradicting Cantor. Individual rows are built externally, transferred using closure at $m$ and $\theta$ separately, and assembled by choice in $M$. The proof never needs $(\lambda^+)^M=\delta$ or closure under $\lambda$-sequences.

For Corollary 4.2 the seed bound $|a|^M<j(\kappa)$ implies $|a|^\theta<j(\kappa)$ in $M$ by the strong limit property there. Fixing all of $\theta$ puts each $j(\alpha)$ in the coded cover. Taking $\lambda=\beth_\theta(\kappa)$ gives exactly cofinality $\theta$ by continuity and strict increase. The reflected witnesses can exceed every prescribed $\gamma<\kappa$ for fixed $m,\theta$.

## Smaller completeness degrees

In Theorem 5.1, $|x|^\theta<\kappa$ follows from strong limit and $|x|\cdot\theta<\kappa$. The image measure on $\mathcal P_\kappa(\delta)$ uses source completeness strictly above $\theta$. For fixed $m,\theta,\gamma$, choose $\nu$ above all three and below the limit cardinal $\kappa$. The first ultrapower on $\mathcal P_\kappa(\kappa)$ gives
\[
 \kappa\le\tau=|a|^N<i(\kappa)<\lambda .
\]
The last inequality follows from $|i(\kappa)|^V\le 2^{2^\kappa}<\lambda$ and initiality of $\lambda$. The second completeness degree is $(\tau^+)^N<i(\kappa)$ by **internal** limit cardinality. Thus $k(\tau)=\tau$. Closure below $\nu$ in the first target makes the second ultrapower externally wellfounded and transfers closure below $\nu$ to the composite target.

The two seeds have distinct functions. The second seed $b$ contains $j''\delta$ and has size below $j(\kappa)$. The smaller $k(a)$ contains $j''\kappa$ and has internal size $\tau<\lambda$. Every desired ordinal in $w$ has a representation $j(f)(k(a))(b)$. Evaluating the image of a padded ground list of representatives at indices in $k(a)$ and intersecting with $\delta$ yields the required internal cover. This avoids assuming $w\in M$.

In Proposition 5.2 one needs $\chi>\max(\operatorname{cf}\kappa,\theta)$ to select a single layer and then a constant representative for each index. Cofinal critical points below singular $\kappa$ supply regular strong limits for unboundedness. The countable iteration in Corollary 5.3 stays below one such regular strong limit. Closure of the conclusion uses **scores** by restriction to an earlier board. It asserts neither SCH at the countable-cofinality supremum nor upward preservation of the row property.

## Independent arithmetic check

Already one fine $\chi$-complete ultrafilter on $\mathcal P_\kappa(\lambda)$, with $\omega<\theta=\operatorname{cf}\lambda<\chi\le\kappa<\lambda$ and $\lambda$ strong limit, gives $2^\lambda=\lambda^+$ in $V$. Otherwise use Lemma 3.2 at $\delta=\lambda^+$ and fix an injection $e:\delta\to\lambda^\theta$. Each $x$ supports a transversal on
\[
   w_x=\{\alpha<\delta:\operatorname{ran}e(\alpha)\subseteq x\},
   \qquad |w_x|\le |x|^\theta<\lambda .
\]
Each index occurs on a large set by fineness and $\theta<\chi$. Its representatives have at most $\theta$ possible values, so exactly one occurs on a large set. Intersecting two such large sets proves injectivity of the resulting global transversal, a contradiction. This checks the external arithmetic independently. The internal ordinal equality and reflected rows require the additional argument in §§4–5.
