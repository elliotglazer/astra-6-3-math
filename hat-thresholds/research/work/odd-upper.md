# A uniform ZFC upper bound for large announcements

Use the notation and partial-assignment claim of the rigidity appendix. Let \(n\ge 2\). For every set of at least \(m\) positions, the number of fully correct players a strategy can guarantee is at most \(\lfloor(n-2)/2\rfloor\) in the following ranges.

* \(n\) even, \(m\ge 2\).
* \(n\) odd, \(m\ge n-1\).

In both ranges this bound is attained at \(\omega\) under CH. Use the visible maxima from the positive argument and pair off the other \(n-2\) seats in their fixed order. Each such pair agrees on the two maxima. Both stacks are constant on the associated \(m\)-tuple. Exactly one of the two guesses is entirely correct, using equality and inequality respectively.

For even \(n\), fix the stacks at all but seat \(A\) up to complementation. Consider the \(2^{n-1}\) independent choices of those orientations. For every fixed \(A\)-stack, each other player is successful on at most half the choices, by pairing the two orientations of that player's own stack. Seat \(A\)'s average success probability, integrated over its fair stack, is \(2^{-m}\). At some \(A\)-stack the average number of successes is at most \((n-1)/2+2^{-m}<n/2\). This proves the even case.

For \(n=3\) use the rigidity theorem. Suppose \(n=2k+1\ge 5\) and truncate to \(m=n-1\). Write \(L=2^{n-2}\). Suppose a strategy guarantees \(k\) successes. Name two seats \(A,B\) with stacks \(a,x\). Fix the remaining \(n-2\) stacks arbitrarily. Count successes \(N_A,N_B\) over the \(2L\) deals obtained by complementing any subset of all seats except \(A\). Each of the remaining \(n-2\) players has at most \(L\) successes. Hence
\[
   N_A+N_B\ge 2kL-(n-2)L=L .
\]

For each \(x\), \(H_x(a)=1-N_A\) is centered and continuous, since \(2L\,2^{-m}=1\). For each \(a\), each of the \(L\) orientations of the remaining \(n-2\) stacks determines one announcement by \(B\). Pairing the orientations of \(B\) gives one indicator that \(x\) matches the prescribed word on the chosen positions up to bitwise complement. Thus \(N_B\) is the sum of \(L\) such indicators and
\[
     H_x(a)\le U_a(x)=N_B-(L-1),\qquad
     \int U_a\,d\nu=L\,2^{1-m}-(L-1)=2-L<0.
\]

Apply the first part of the rigidity proof to the distinct functions \(U_a\), retaining one representation for each. The partial-assignment claim applies unchanged. In fact the functions are uniformly bounded and determined by a finite tuple of positions and words. On a set of \(\beta\) previously assigned positions, for infinite \(\beta\), there are at most \(\beta\) such representations supported there. If a chosen representation uses a fresh position, select an indicator containing it. With the other bits fixed, at most one setting of that bit can match the word up to complement, since there are at least two positions. Force the indicator to fail, giving \(U_a\le0\).

In the notation of that proof the claim now gives \(\sum_j p_j F_{t_j}(x)\ge 0\) for every \(x\). Integration gives \(0\le (1-r)(2-L)\), so \(r=1\). The residual support \(Z\) is then the full cube. Fix any \(a\), prescribe finitely many bits giving \(U_a(x)<0\), possible by its negative mean, and extend the assignment by the claim. This gives \(H_x\le0\) everywhere and \(H_x(a)<0\), contradicting continuity, full support and centering.
