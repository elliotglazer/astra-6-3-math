> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Independent analytic check of the order-27 example

This is a cross-check of the algebraic result in [the reciprocal-twist note](xu-descent.tex). Run `python -I -B verify_order_27.py` with Python 3.10 or later. The bounds below explain the integer calculation.

The analytic quotient lies in $(80.99329,81.01798)$. **If one invokes the exact rank-one BSD formula**, the full Tate-Shafarevich group has order $81$. The algebraic proof of its $3$-primary structure in the main note is independent of that formula. This supplement neither audits nor requires acceptance of the recent preprints for the main result.

## Model and local factors

Let $p=1783,\ q=31,\ D=pq^2$. Use
$$
 A:\ Y^2=X^3+16D^2,\quad
 M:\ y^2+y=x^3+(D^2-1)/4,\quad (X,Y)=(4x,8y+4).
$$
The model $M$ is integral and minimal, since its discriminant $-27D^4$ has every valuation less than $12$. It has good reduction outside $3,p,q$. The three bad primes are additive. At $p,q$ the discriminant valuations $4,8$ and $j=0$ give types IV and IV* respectively. The rational point $T=(0,4D)$ on $A$ has order three and specializes into the singular locus at both places. Hence both local component indices are three. At three use $X=u-1$ on $A$. The new $a_6=16D^2-1$ is divisible by nine, and $b_8=-12a_6-9$ has valuation two. This gives type III, index two and conductor exponent two by [Tate's algorithm, as set out by Cremona](https://johncremona.github.io/book/fulltext/chapter3.pdf). Thus
$$
 N=(3pq)^2=165819^2,\qquad \prod_{\ell} c_\ell=18.
$$
The group of the reduction at two has order three, bounding prime-to-two torsion. The equation for rational two-torsion $X^3=-16D^2$ is impossible, so the rational torsion is exactly $\langle T\rangle$.

The point $P=(56q^2,8q^4+4D)$ on $A$ becomes $(14q^2,q^4+(D-1)/2)$ on $M$. It is nontorsion, as its abscissa is nonzero. The algebraic argument gives rank one independently, and the analytic calculation below also gives analytic rank one.

## Normalization and the index of the point

Use the [height and regulator normalization of the exact low-corank preprint](https://github.com/openai/math/blob/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex). In particular
$$
 H(B)=\lim_{n\to\infty}4^{-n}h_x(2^nB).
$$
The same limit results if the height of a reduced coordinate $u/v$ is replaced by $h_t=\log\max(|u|,t|v|)$, with $t=D^{2/3}$, since the difference is bounded. On $M$, the unreduced pair for duplication is
$$
 F=u(u^3-2D^2v^3),\qquad G=v(4u^3+D^2v^3).
$$
After dividing the weighted maximum $\max(|F|,t|G|)$ by $t^4|v|^4$, we have $\max(|s(s^3-2)|,|4s^3+1|)$ with $s=u/(tv)$. It lies between $\tfrac12\max(1,|s|)^4$ and $5\max(1,|s|)^4$. For the lower bound use the second term for $|s|\le 1/2$, the first for $1/2\le|s|\le1$, the second for $1\le|s|\le 4^{1/3}$, and the first thereafter.

For coprime $u,v$, the common divisor of $F,G$ divides $9D^4$. It is coprime to $v$, and with $z=u/v$ modulo this divisor the two equations imply $9D^2z=0$ and $4z^3=-D^2$. Multiplying and substituting gives the bound. Consequently the error after seven duplications is between
$-\log(18D^4)/(3\cdot4^7)$ and $\log(5)/(3\cdot4^7)$. The code allows the larger interval $[-21,1]/4^7$, which also covers the logarithm rounding.

If $B$ has nonsingular reduction at all primes, the duplication common divisor is $1$ at every step. Indeed, the only possible common zeros at the odd bad primes give $2y+1=0$ and $3x^2=0$ on the reduced equation. At two, $D$ is odd and the homogeneous pair has no common zero. Thus $H(B)\ge\log t-(\log2)/3>9.3$ for a nontorsion point with this property.

For a generator $G_0$ modulo torsion, $6G_0$ has nonsingular reduction everywhere by the local indices. If $P=mG_0+kT$, then $m^2\le36H(P)/9.3<19$, using the verified $H(P)<4.9$. The reduction of $P$ at three is singular while that of $T$ is smooth, excluding even $m$. At $p$ the reduction of $P$ is smooth and at $q$ singular, whereas $T$ is singular at both. Thus $3\nmid m$ because a multiple of three has trivial component at both primes. This proves $|m|=1$ and $\operatorname{Reg}(M)=H(P)$.

## Real period

With differential $dx/(2y+1)$ on $M$ there is a single real component. The absolute integral is
$$
 \Omega=(2/D)^{1/3}\int_{-1}^\infty (1+s^3)^{-1/2}\,ds.
$$
Split at $0,1$ and substitute $s=-1+u^2$ and $s=u^{-2}$ on the outer pieces. The sum of the three integrals on $[0,1]$ has integrands
$$
 \frac{2}{\sqrt{3-3u^2+u^4}},\quad
 \frac{1}{\sqrt{1+u^3}},\quad
 \frac{2}{\sqrt{1+u^6}} .
$$
The first increases, and the others decrease. Endpoint sums on $16\,384$ intervals enclose the integral. Integer square roots round each integrand down at scale $S=10^{32}$. Four extra units on the upper sum cover all three roundings and the final division. Bisection encloses the cube root at the same scale.

## The analytic derivative

Write $c=2\pi/\sqrt N$, $G(u)=\sum_{n\ge1}(a_n/n)e^{-cnu}$, and $E_1(t)=\int_t^\infty e^{-v}dv/v$ in this section. The coefficient sieve is adapted from [the original integer rank certificate](../historical-programs/alderliefste-mixed-check.py.txt). For its proof see [the accompanying mathematical note, section 3](alderliefste-mixed-example.md). In brief, at good split primes $\ell$ write $\ell=a^2+3b^2$, use the trace $\pm 2a$ of $Y^2=X^3+1$ with sign determined modulo three by the rational three-torsion, and multiply the trace by $(16D^2)^{(\ell-1)/6}$ modulo $\ell$. Hasse's bound fixes the lift for $\ell>16$ and the small primes are counted directly. The trace formula for the base curve follows from its cubic-quadratic Jacobi sum of norm $\ell$ in the Eisenstein integers, of even trace by rational two-torsion. The traces at good inert primes vanish by bijectivity of cubing. The three additive Euler factors are trivial. The rest follows by Hecke multiplicativity.

Splitting the modular Mellin integral at one, as in the original rank certificate, gives $L(A,1)=2G(1)$ if the root number is $+1$. This is excluded by $G(1)>0$ and the theorem that a nonzero central value implies rank zero, since $P$ is nontorsion. For sign $-1$ the same integral, differentiated and integrated by parts, gives
$$
 L'(A,1)=2\int_1^\infty G(u)\frac{du}{u}
 =2\sum_{n=1}^\infty\frac{a_n}{n}E_1(cn).
$$
The lower endpoint is positive. Modularity, Gross–Zagier and Kolyvagin give the independent rank-one and finiteness check.

### Error budget

All numerical endpoints are rounded outwards. The code uses integers at scale $S$, positive denominators, and floor division. In the script the symbol `c` is the scaled lower approximation to $c$. The Machin identity for $\pi$ and alternating series for arctangents bound its error by $2/S$. Set $M=655360$. The script confirms
$$
 1/30000<c<1/25000,\quad 24<cM<25,\quad
 e^{24}>26\cdot10^9,\quad 70\cdot10^9< e^{25}<80\cdot10^9.
$$

* The universal bound $|a_n|\le\tau(n)\sqrt n\le 2n$ follows from the Euler factors. The tail of $G(1)$ is at most $2e^{-cM}/c$ and the derivative tail at most $4e^{-cM}/(24c)$, by the integral test and $E_1(x)\le e^{-x}/x$.
* In the Horner evaluation of $G(1)$ the approximation of $e^{-c}$ through degree four errs by less than $10^{-23}$ including all rounding. Over $M$ terms the perturbation is at most $M(M+1)10^{-23}$ by the bound on $|a_n/n|$. The integer roundings add at most $(2M+1)/S$. The total error including the tail is less than $10^{-5}$.
* To compute $E_1(t)$ with $0<t\le25$, use
$$
 E_1(t)=\log(25/t)+T(t)-T(25)+E_1(25),
 \qquad T(t)=\sum_{k\ge1}\frac{(-1)^{k+1}t^k}{k\,k!}.
$$
  The omitted $E_1(25)$ is at most $1/(25\cdot70\cdot10^9)$. Truncation after degree 120 costs at most $25^{121}/(121\cdot121!)<10^{-30}$ by the alternating tail. For $T(t)$ the backward recurrence is $B_j=1/j-t B_{j+1}/(j+1)$, with output $t B_1$. Two roundings per step, each costing at most $1/S$, yield a total error at most $(2e^{25}+1)/S$ after summing the factorial weights. Replacing $c$ by its lower approximation in $E_1(cn)$ costs less than $10^{-26}$ by integrating $1/t$ over the relative change.
* For a positive rational logarithm write $x=2^k u$, $1\le u\le2$. Use $z=(u-1)/(u+1)$ and sum $2\sum_{j=0}^{27}z^{2j+1}/(2j+1)$. Its tail is bounded by $2/(57\cdot 3^{57}(1-1/9))<10^{-27}$. The fixed-point computation of $z$ and $z^2$ costs at most $1/S$ and $2/S$ respectively, as $z\le1/3$. Every intermediate backward sum has magnitude below two and each step contracts previous errors by at least a factor of nine. The total rounding error is below $20/S$ before adding $k\log 2$. The bound $|k|\le10^6$ in the code leaves the logarithm error below $10^{-19}$.
* The absolute error per $E_1$ evaluation is therefore below $10^{-12}$. Including the tail and rounding of the final terms gives a derivative error below $4M\cdot10^{-12}+4e^{-24}/(24c)+M/S<10^{-5}$.

## Interpretation

The computed bounds give
$$
 80.99329 <\frac{L'(A,1)}{2\Omega H(P)}<81.01798 .
$$
The factor $2$ is $18/3^2$. This is the BSD quotient for the full group, including all prime factors. [Wan, Xiang and Ruichen Xu, Theorem 1.1](https://arxiv.org/pdf/2611.29641#page=2) states the exact formula for analytic-rank-one CM elliptic curves over $\mathbb Q$. Our curve has $j=0$. The [OpenAI low-Selmer-corank manuscript](https://github.com/openai/math/tree/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026) also states it under the corank-one hypothesis, supplied here by rank one and finiteness. Either input identifies the quotient with the integer $\#\mathrm{Sha}(A/\mathbb Q)$, necessarily $81$.

The primary argument in the PDF determines $\mathrm{Sha}(A/\mathbb Q)[3^\infty]$ using neither preprint. It is that argument which rules out order $27$ algebraically.
