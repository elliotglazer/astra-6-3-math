from pathlib import Path
import re
base = Path(__file__).resolve().parent
def load(src):
    return (base/(src+'.tex')).read_text(encoding='utf-8-sig').replace('\ufeff','')
def swap(s, a, b):
    if s.count(a)!=1:
        raise ValueError(f'Expected a single occurrence of {a!r}, got {s.count(a)}')
    return s.replace(a,b)
chunks=[]
def put(s):
    s=re.sub(r'^%.*\n','',s,flags=re.M).strip()
    chunks.append(s)
def include(name):
    put(load(name))
def coding(name):
    include('run_coding_'+name)
def portfolio(name):
    include('portfolio/'+name)
coding('intro')
put(r'\part{Nominations and the different types of actors}')
join=load('run_coding_join')
a=join.index('Then repeated labels')
b=join.index('On $S$ in a given block',a)
join=join[:a]+r"""For each repeated label mark
its first two occurrences in seat order. Put these pairs
next in label order, then all remaining seats in seat
order. Write $I_{-v}$ for the inversion count of this
visible list relative to seat order. With one-based
seat ranks nominate $v+I_{-v}$ modulo two.

Write $I$ for the full inversion count and $r_v$ for the
full sorted rank. Unless the omitted seat is a marker,
the observed list is precisely the full one with $v$
deleted. The parity of inversions removed is $v+r_v$
modulo two by counting the larger seats before $v$
and smaller seats after $v$. Thus the nomination is
$I+r_v$ modulo two. For each marker pair, after deleting
one of its two members, the surviving member moves to
the same place whichever was deleted. For a doubleton
this is its singleton position, and for higher multiplicity
the same third seat is promoted as the new second marker.
Consequently the extra permutation relative to the full
list with one member deleted has the same parity at both
deletions. The two nominations are opposite. The signed
sums on $S$ and $F$ each have absolute value at most one.
"""+join[b:]
put(join)
for name in ['first_low','run_priority','run_forcing','b1_octets']:
    portfolio(name)
sels=load('portfolio/k2_b1_select')
strong_marker=r'\section{A stronger finite endpoint}'
strong=''
if strong_marker in sels:
    a=sels.index(strong_marker)
    strong=sels[a:]
    sels=sels[:a]
if 'The first record $K(X)$' in sels:
    a=sels.index('The first record $K(X)$')
    b=sels.index(r'\section{A reserve using the matching threshold}',a)
    sels=sels[:a]+sels[b:]
    sels=swap(sels,r"""Use $e,h$ for the numbers of repeated and absent labels, and
write $j=e+h$. Write $X-v$ for the graph obtained by replacing
the tag at $v$ by a blank, leaving the position in place.
Let $j_v$ denote the value on this graph.

\section{A reserve using the matching threshold}""",r"""Use $e,h$ for the numbers of repeated and absent labels.
Write $X-v$ for the graph obtained by replacing the tag at
$v$ by a blank, leaving the position in place.

\subsection{A reserve using the matching threshold}""")
    sels=swap(sels,r"""greedy matches and $h$ counts missing labels. The same notation for
actor types is used as in Section~\ref{sec:repeat-reserve}.""",r"""greedy matches and $h$ counts missing labels.""")
ia=sels.find(r'\section{',sels.find(r'\section{A reserve using the matching threshold}')+2)
if ia>=0:
    integration=sels[ia:]
    sels=sels[:ia]
else: integration=''
put(sels)
coding('selector')
portfolio('b0_sparse')
if (base/'portfolio/b0_bridge.tex').exists():
    portfolio('b0_bridge')
if integration: put(integration)

put(r'\part{Controlling the scores on the private rows}')
for name in ['grid','variance','aggregate','binary']:
    coding(name)
degree=load('run_coding_degree').split(r'\begin{lemma}\label{lem:private-coordinate-transfer}')[0]
put(degree.replace('Bounded degree and a finite approximation to independent bits','Tests of bounded degree'))
coding('interface')
include('run_high_flow')
coding('hall')

put(r'\part{Matching columns and encoding the finite information}')
put(load('run_transfer_new_matching').split(r'\section{Using the matched rows in a grid}')[0])
include('run_transfer_new_many')
mask=load('run_transfer_new_common_masks')
mask=swap(mask,'an exceptional\nsingleton in $[n]$, outside which','a set of at most two exceptional\nsingletons in $[n]$, outside which')
mask=swap(mask,'its singleton exception','its singleton exceptions')
mask=swap(mask,'the exceptional singleton.','one of the exceptional singletons.')
mask=swap(mask,'$2/(nw_i)$. These estimates','$4/(nw_i)$ allowing both exceptions. These estimates')
mask=swap(mask,r'4p+\frac{2}{n\min_i w_i}',r'4p+\frac{4}{n\min_i w_i}')
put(mask)
if (base/'run_coding_synthesis.tex').exists(): coding('synthesis')

put(r'\part{The forcing extension}')
lift=load('K2-lifting')
lift=swap(lift,r"""for the bits of every vertex and for the following readings.""",r"""for the bits of every vertex and for the following readings.
For a vertex of rank \(\beta\), choose its bit antichains
already in \(P_\beta\).""")
lift=swap(lift,r"""In this application permit up to two excluded singletons
per position. The proof of Theorem~\ref{t:private-masks}
is unchanged, with twice the singleton estimate after (P5).""",r"""We use the allowance of up to two excluded singletons
per position in Theorem~\ref{t:private-masks}.""")
lift=swap(lift,r"""Taking $m=5(r+1)+2$ gives $r+1$ consecutive
least thresholds as asserted. The model may depend on $r$.""",r"""Taking $m=5(R+1)+2$ gives $R+1$ consecutive
least thresholds as asserted in Theorem~\ref{thm:k2main}.
The model may depend on $R$.""")
lift=swap(lift,'pair them in seat order.','pair the first '+r'\(2w\)'+' of them in seat order.')
lift=swap(lift,'Complete its new positions by the stated fair splits.',r"""First pad the prescribed position on all the remaining
slots of its chosen mask, retaining any existing entries.
These additions on unused Cohen coordinates are legal.
Complete its new positions by the stated fair splits.""")
lift=swap(lift,'In the first clause use fresh\nindependent fair bits off a single mask for each new',r"""In the first clause first pad
the new positions in the prescribed box on every slot
of their chosen mask, preserving assigned values. Use fresh
independent fair bits off that mask for each new""")
lift=swap(lift,r"""Run a sequence of finite passes, one for each successive
stack position after the initial two.""",r"""Run a sequence of finite passes, one for each successive
stack position above the initial two and all previously used
column indices and frozen positions in the current record.""")

lift=swap(lift,r"""First copy the entire old diagram over the retained descendants.
Prescribe everywhere the new designated bits of the star,
using fresh fair seeds off the single center masks at
center labels.""",r"""At each center label collect the new designated positions
used at its chosen mask. In the retained star itself first
fill them on all slots of that mask, retaining existing
entries and filling any gaps arbitrarily. Copy the old full
diagram and the padded star over the same descendants.
In the full record install exactly the padded values on
that mask and fresh fair seeds on all its other masks,
with dummy seeds at the chosen one. Install the outside
words of the retained star at their singleton faces.""")
lift=swap(lift,r"""slots on success of a later batch.""",r"""slots on success of a later batch.
Explicitly, the enlarged law at a mask $x$ has the form
\[
       \lambda_x(ds,dR_{\rm old})\,\pi_x(dt,dU,dV)
\]
with the old slot and ideal row distributed according to
$\lambda_x$. In the second factor take independent fallback
coins $V$ and at the resulting pattern sample the path $t$
coupled with the new ideal sources $U$. These sources have
the same product law at every pattern, so they are independent
of $V$. The law of this second factor is common to all
old slots at $x$. Matching is simultaneous for their color
components and no coupling between distinct masks is needed.""")
put(lift)
if strong:
    put(r'\clearpage\appendix')
    put(strong)
    coding('corollary')
put(r'\end{document}')
doc='\n\n'.join(chunks)+'\n'
labels=re.findall(r'\\label\{([^}]+)\}',doc)
refs=re.findall(r'\\(?:eq)?ref\{([^}]+)\}',doc)
print('labels',len(labels),'references',len(refs),'unknown references',set(refs).difference(labels))
print('duplicates',[a for a in set(labels) if labels.count(a)>1])
print('chars',len(doc),'lines',doc.count('\n'))
(base/'run_coding_K2.tex').write_text(doc,encoding='utf-8')

