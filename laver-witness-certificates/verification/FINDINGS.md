# Findings and review requests

The proof tracks the actual final maximum. A strategy in the relaxed interval game could merely nominate a larger compatible cutoff. The lower bound needs only the implication from actual to relaxed play. The sharpness construction maintains the actual maximum as the left endpoint and is checked for actual play.

The external application uses $q(k)-2$ because all answers are strictly below $q(k)-1$. The earlier crossing is strictly below the certifying level, giving $q(k)-2\le m-3$. The first budget has $f(f(1))=8$ and tower height $250$.

Open checks include independent review of the interpretation behind W, the match to the intended proof calculus and bibliographic priority of the game observation. The example establishes sharpness for finite games. Whether the second alternative is necessary for an interesting family of short proofs at the indicated budgets remains open here.

## W4 · Author check of the strategy interpretation, 0.2.0

In [0.1.0](https://github.com/cameronfreer/astra-6-3-math/tree/5e07ea303dc615d1ee39bab34f47605e954da4c9/laver-witness-certificates) Lean allowed a covering list of cutoffs. Padding that list could invalidate an inference about the number of attained maxima. The original paper used the exact set. The new formal proof establishes both directions of membership and strict order for the enumerating sequence, even if the outcome set has gaps. It obtains one reachable common cutoff or the lower bound. For sharpness the same proof forces every point of the allowed interval to be attained.

Compared the [pinned input W](SOURCES.md) with the game in §3. Theorem 1 of W permits stopping, so the questioner can in particular play all $X$ rounds. Its input bound is the current maximum, which never drops below the initial $X$. A fixed menu of instances with all input coordinates at most $X$ is legal at every node. Final tests are coordinatewise and downward closed. The empty reply costs zero. The strict bound on each reply and $X<q(k)-1$ give the common ceiling $q(k)-2$. These facts are incorporated in the Lean transfer. The exponent defining $X$ and the implication from proof lengths still come from the explicitly assumed W. This author check does not verify that interpretation.
