# Two-stage witnesses at a first singular cardinal

Fix a finite integer \(m\ge 2\). A two-stage witness is as in §1 of the December 17 notes. Each binary coloring of the position set is monochromatic on a tail of each row on a tail of rows. This note concerns that sufficient condition alone.

## Normal form

If the least cardinal \(K\) supporting such a witness is singular of cofinality \(\rho\), there is a witness whose row lengths are all \(\rho\) and whose outer length is regular \(\lambda\) with
\[
 K<\lambda\le 2^K.
\]
For every \(A\subset K\) of size less than \(K\), all sufficiently late rows have a tail consisting of tuples not contained in \(A\).

Here are the details. Replace limit lengths by cofinal sequences of regular length, and successor lengths by a final entry. Every single row has a coloring splitting cofinally many of its tuples. Indeed take two distinct positions per tuple. A repeated vertex on cofinally many pairs gives a star, which can be split by one coloring. Otherwise greedily extract disjoint pairs cofinally often, using regularity at each step. This also proves a relative fact. Given an existing coloring on \(A\), any row having a tail of tuples not contained in \(A\) can be split cofinally often by extending this coloring to its support. Choose pairs whose first entry is outside \(A\). If cofinally many pairs have both entries outside, use the previous argument. Otherwise color the first entries opposite a color that occurs cofinally often on the second entries.

The outer length cannot reduce to one. Nor can cofinally many rows reduce to one tuple or have regular length \(>K\), since in the latter case one tuple recurs cofinally. A single sequence of tuples would then have to be eventually monochromatic for every coloring. Thus we may restrict to rows of infinite regular lengths \(<K\). For every small \(A\), cofinally many rows with cofinally many tuples contained in \(A\) would restrict to a witness there. Minimality proves the tail claim.

Suppose that \(\lambda\le K\), hence \(\lambda<K\) by regularity. If \(\lambda>\rho\), thin cofinally so the row lengths have a common bound \(<K\). If \(\lambda\le\rho\), no thinning is needed. Recursively choose \(\lambda\) strictly increasing rows, extending a partial coloring each time to split cofinally many tuples of the new row. At each proper stage the union of the earlier supports has size \(<K\), so the tail claim and the relative fact give this extension. The final coloring contradicts the witness. Thus \(\lambda>K\). If \(\lambda>2^K\), then a common threshold for all colorings would exist, contradicting the single-row argument.

By regularity of \(\lambda\) we can thin to one common row length \(\tau\). Express \(K\) as the increasing union of \(\rho\) bounded initial segments. If \(\tau<\rho\), each whole row is supported in one initial segment. If \(\tau>\rho\), cofinally many tuples of each row are contained in one initial segment. In either case cofinally many rows share this segment, which contradicts minimality. This proves the normal form.

## A density test

On \(2^K\) use the topology whose basic neighborhoods prescribe values on at most \(\rho\) positions, and let \(d\) be its density. The preceding normal form forces \(\lambda\le d\). Each row has support of size at most \(\rho\), so its splitting coloring agrees there with some member of any dense set. A dense set of size \(<\lambda\) would have a common outer threshold, a contradiction.

Conversely suppose \(K\) is singular strong limit. If \(2^K\) is an increasing union of subspaces \(X_\alpha\), each of density at most \(K\) in this topology, then a two-stage witness exists. For each \(\alpha\) write a dense set as an increasing union of \(\rho\) pieces of size \(<K\). At step \(\xi<\rho\) choose \(m\) positions with equal column vectors over the current piece, possible since \(K\) is strong limit. Each \(x\in X_\alpha\) agrees on the entire row support with one dense-set member and is therefore eventually monochromatic in the row. This also applies if \(X_\alpha\) is contained in the closure of a set of size at most \(K\), by using that set in the construction.

This criterion requires the indicated increasing cover. Merely having a dense set of size \(K^+\) does not supply the required coverage by closures of its initial segments in this argument.

## Fixed disjoint blocks

Suppose the rows choose one \(m\)-tuple in each of \(\rho\) disjoint blocks, with positions \(p^j_\xi(\alpha)\) for \(j<m\) in block \(\xi\). Assume \(\lambda>2^\rho\) is regular. A necessary and sufficient condition is that for each \(A\in[\lambda]^\lambda\) and each distinct \(j,k<m\), eventually in \(\xi\)
\[
 p^j_\xi[A]\cap p^k_\xi[A]\ne\varnothing.
\]
Indeed if the intersection vanishes cofinally often, color the two projections oppositely in all those disjoint blocks. Conversely, if one coloring splits cofinally many tuples in cofinally many rows, choose an ordered pair of positions with values \(0,1\) on an unbounded set of columns in each such row. Thin to \(\lambda\) rows with the same pair and the same unbounded set, using \(\lambda>2^\rho\). Their projections are disjoint on that set.
