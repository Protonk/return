# What a match lets you do next

At $N=7{,}433$, the square at $F_{40}$ asks for $104\bmod15=14$. The key-15 writes, in order, have residues $4,14,1,11$. Exact lookup consumes through 14. Keeping only the upper-half bit modulo 5 matches 4 first and leaves 14. Both say “skip.” The position of the match determines what survives for the next lookup. [Queue example](../TWO-BITS.md#preserve-the-first-match) · [Checked suffixes](../formal/Return/FirstMatch.lean#L138)

## Which Newton iterate starts the continued fraction?

BRIMOR’s Step A requires $g=\lfloor\sqrt{kN}\rfloor$. In §3.4 the update is $x_{n+1}=\lfloor(x_n^2+kN)/(2x_n)\rfloor$, starting above the root. The authors stop when $x_{n+1}\ge x_n$ and return $x_{n+1}$. Take $k=1$ and $x_0=6$ on two odd composites. [Step A, p. 184](papers/1975-morrison-brillhart-factoring-f7.pdf#page=2) · [Printed stopping rule, p. 186](papers/1975-morrison-brillhart-factoring-f7.pdf#page=4)

| $N$ | First update | Stopping update | Printed return | $\lfloor\sqrt N\rfloor$ |
| --- | --- | --- | ---: | ---: |
| $33=3\cdot11$ | $\lfloor69/12\rfloor=5$ | $\lfloor58/10\rfloor=5$ | 5 | 5 |
| $35=5\cdot7$ | $\lfloor71/12\rfloor=5$ | $\lfloor60/10\rfloor=6$ | 6 | 5 |

Write $M=kN$ and $m=\lfloor\sqrt M\rfloor$. For $x>\sqrt M$, the Newton average $(x+M/x)/2$ lies in $[\sqrt M,x)$, so the integer iterates decrease to $m$. The next iterate is $m+\lfloor(M-m^2)/(2m)\rfloor$. It rises to $m+1$ exactly at $M=(m+1)^2-1$. Every odd $m\ge3$ gives such a composite $N=m(m+2)$ with $k=1$.

For $k=1$, BRIMOR’s Step A and Shanks’s (3)–(4) both initialize $Q_1=N-g^2$. At 35 the older iterate gives $Q_1=35-5^2=10$, the first denominator in the project’s walk. Using §3.4’s returned 6 in the paper’s formula gives $35-6^2=-1$, outside the required range $0<Q_1<2\sqrt N$. [BRIMOR’s recurrence and bound, p. 185](papers/1975-morrison-brillhart-factoring-f7.pdf#page=3) · [Shanks’s initializer for both algorithms, p. 2](papers/1982-shanks-squfof.pdf#page=2) · [Return.initial](../formal/Return/Walk.lean#L18)

## Two visits to one reduced form

In Lenstra’s HP-67 table for $\Delta=40{,}919{,}537$, rows 9 and 40 have identical coefficients $(a,b)=(86,6371)$. The last column gives their accumulated distances from the unit form. Subtracting the printed entries gives

$$
10027.06848-14.65578=10012.41270=R^\#.
$$

Equality of the forms puts the two distances at the same point modulo the strict regulator $R$. Retaining both distances gives a positive multiple of $R$ to divide and test. Discard them and the match still identifies the form, but supplies no length for the next search. Lenstra looks near $R^\#/2$ for an inverse match and near $5R^\#/6$ for another. His tests give $R^\#/R=6$ and $R\simeq1668.73545$. That 6 counts circuits. A separate calculation with an order-three class proves $6\mid h^+$ for the strict class number. [Lenstra, p. 144](papers/1982-lenstra-regulators-class-numbers.pdf#page=22) · [Table 1 and its use, pp. 146–147](papers/1982-lenstra-regulators-class-numbers.pdf#page=24)

## What would have finished the HP-67 argument?

The squarefree $\Delta=5003\cdot8179\equiv1\bmod4$ is a fundamental discriminant. Put $K=\mathbb Q(\sqrt\Delta)$ and let $\chi(n)=(\Delta/n)$ be its primitive quadratic Dirichlet character. The strict formula is $h^+R=\sqrt\Delta\,L(1,\chi)$. Divisibility by 6 makes **$L(1,\chi)<12R/\sqrt\Delta\simeq3.130426$ sufficient**. Lenstra also observes that the prime factors $5003,8179$ give $h^+\equiv2\bmod4$, so the next candidate is 18. For $P_{100}=\prod_{p\le100}(1-\chi(p)/p)^{-1}=1.538138335\ldots$, that would require $L(1,\chi)/P_{100}\ge18R/(\sqrt\Delta P_{100})\simeq3.052806$. That accounts for the 3.05 on p. 147. [Lenstra, §6](papers/1982-lenstra-regulators-class-numbers.pdf#page=10) · [Last paragraph of p. 147](papers/1982-lenstra-regulators-class-numbers.pdf#page=25)

Lenstra’s (6.1) estimates the **reciprocal** tail $\prod_{p\ge x}(1-\chi(p)/p)=1+O((\log|\Delta|+\log x)/\sqrt x)$ for $x\ge2$. Its constant is absolute and effectively computable, with no numerical value printed. Its hypothesis concerns $\zeta_K(s)=\zeta(s)L(s,\chi)$. Dirichlet GRH supplies the zero-free half-plane for both factors. Belabas–Friedman’s Theorem 1 applies to $\zeta_K$ and $\zeta$. For every $X\ge69$, its weighted prime-power sum $f_K(X)$ approximates $\log L(1,\chi)$ with error at most

$$
\frac{2.324\log\Delta}{\sqrt X\log(3X)}
\left[\left(1+\frac{3.88}{\log(X/9)}\right)
\left(1+\frac{2}{\sqrt{\log\Delta}}\right)^2+
\frac{4.26}{\sqrt X\log\Delta}\right].
$$

At $X=1800$ the replay sums rational prime powers $p^m<X$ with sign $\chi(p)^m$, including the second sum at $X/9=200$. Outward rounding gives $f_K<0.451560$, error $<0.423229$, hence **$L(1,\chi)<2.40$ and $h^+=6$**. Lenstra had already certified $R$. On p. 144 the hypothesis bounds the work of finding it. On p. 134 he takes up a different task, choosing class-group generators among $O((\log|\Delta|)^2)$ forms. His cited bound assumes that $\zeta_K(s)L(s,\psi,K)$ is zero-free in $1/2<\Re s<1$ for the relevant Hecke characters $\psi$ of $K$. Those class-group $L$-functions require an additional hypothesis beyond Dirichlet GRH over $\mathbb Q$. [Lenstra, (6.1)](papers/1982-lenstra-regulators-class-numbers.pdf#page=11) · [Explicit bound, p. 358](papers/2015-belabas-friedman-dedekind-residue.pdf#page=2) · [Generator selection, p. 134](papers/1982-lenstra-regulators-class-numbers.pdf#page=12) · [Corollary 1.3](papers/1979-lagarias-montgomery-odlyzko-least-prime-ideal.pdf#page=3)

**Before 2026**, Bian and coauthors had certified the ordinary ideal class groups of every real quadratic field through $\Delta=10^{11}$ using the Selberg trace formula. A unit of norm $-1$ here would give $u^2-\Delta v^2=-4$, impossible modulo $5003\equiv3\bmod4$. Thus the ordinary regulator equals $R$ and $h^+=2h_{\rm ordinary}$, giving **ordinary class number 3**. The replay checks this independently by enumerating signed $a\mid(\Delta-b^2)/4$ with $\bigl|\sqrt\Delta-2|a|\bigr|<b<\sqrt\Delta$ and following Lenstra’s reduction permutation. Its 8,420 forms split into four cycles of length 1,394 and two of length 1,422. Each cycle is one strict class. Dirichlet GRH now justifies the short analytic certificate for a class number already known unconditionally. [Bian et al., pp. 1–2](papers/2024-bian-et-al-real-quadratic-class-groups.pdf#page=1) · [Lenstra’s cycle theorem, p. 130](papers/1982-lenstra-regulators-class-numbers.pdf#page=8) · [Ordinary and strict conventions, p. 145](papers/1982-lenstra-regulators-class-numbers.pdf#page=23)

## Can the older algorithm use the twist estimate directly?

Rubinstein’s Theorem 4.1 fixes $Q=18480$ and writes $\chi_d(n)=(n/d)$. For each $\beta>1/2$ and height $H\ge0$, there **exists** a prime $d\equiv9239\bmod Q$ such that **every** twist $L(s,\xi\chi_d)$, for characters $\xi\bmod Q$, has no zero in $\Re s\ge\beta$, $|\Im s|\le H$. With $\beta=1/2+9\delta$ the bound on exceptional primes $d\le X$ is $K(Q,\delta,H)X^{1-\delta/2}$. A hypothetical zero fixes the box. The proof chooses a good $d$ for that box and uses (2.9), the one-sided bound for the smoothed inert-prime sum in $\mathbb Q(\sqrt{-d})$. Together they exclude the hypothetical zero of the untwisted character. In §15 the modulus becomes $Qq_\chi$ to include a prescribed character. [Rubinstein, (2.9)](papers/2026-rubinstein-shortened-proof.pdf#page=8) · [Corollary 3.3 and Theorem 4.1](papers/2026-rubinstein-shortened-proof.pdf#page=10) · [§15](papers/2026-rubinstein-shortened-proof.pdf#page=41)

Lenstra fixes a **positive** discriminant first and needs a numerical tail bound for **that** character at a finite cutoff. Counting exceptional auxiliary primes allows any named prime to be exceptional. Equation (2.9) itself holds only for sufficiently large arguments with a threshold depending on the auxiliary prime and the exponent. Neither intermediate estimate gives him a cutoff of 100. The completed Dirichlet theorem and the explicit residue inequality do give him the bound at 1800.

## Who chooses the continuation?

For Gower and Wagstaff’s $N=22{,}117{,}019$, the outward infrastructure distance is 27.449888 and the return distance is 13.724944. The ratio is exact in the infrastructure. Half the *number of forms* is only an estimate. Fast Return uses it to compose into the neighborhood and then searches in both directions for symmetry. The queue has already justified turning. [Gower and Wagstaff, Tables 1–2](papers/2008-gower-wagstaff-square-form-factorization.pdf#page=12) · [§7, item 4](papers/2008-gower-wagstaff-square-form-factorization.pdf#page=37)

In the project, two adjacent public forms give $D=P_{i+1}^2+Q_iQ_{i+1}$, hence $N=D$ for odd $D$ and $N=D/2$ for even $D$. For allowance $T$, the selector tries $d$ advances followed by $c$ checks with $d+c\le T$. That gives $(T+1)(T+2)/2$ candidates. For the published binary prefix **10** take $T=11$ and grid index $j=999406$. In one selection at the restored handoff, charge each simulated call to `Serial.pay`, including a failed call.

| Input | First winning $(d,c)$ | Candidates tested | Simulated transitions | Paid ticks on selected route |
| --- | ---: | ---: | ---: | ---: |
| First completion | $(0,11)$ | 12 | 66 | 11 |
| Second completion | $(2,9)$ | 33 | 152 | 11 |

On the second input the $d=0$ trials cost 66 calls. At $d=1$, the eleven trials cost $1+10\cdot2=21$ because a check at $F_{21}$ fails immediately. At $d=2$ the ten trials cost $2+3+\cdots+11=65$. The walker also pays one tick to obtain its second observation. The table prices one search in calls to the walk arithmetic. List construction, integer bit costs, and repeated selection by the history-based controller are separate costs. [Why one tick is the ceiling](../PREFIX-DEADLINE.md#why-one-tick-is-the-ceiling) · [Selector](../formal/Return/Advice.lean#L64) · [Counting replay](RouteCount.lean)

On Fontein’s circle an exact position determines the last reduced point at or before it and an offset. On a higher-dimensional torus the geometry singles out no forward direction. Whoever specifies the infrastructure supplies a **reduction map**, which determines the representations and the giant steps. In examples from global fields even the $n+1$ available baby-step functions can miss some minima. **For SQUFOF, what certificate, carried through composition and reduction, would guarantee that a jump lands within the remaining search allowance of a proper symmetry point?** Finding and checking that certificate could be timed against the 66 and 152 simulated transitions above. [Fontein, Proposition 3.4 and Remark 3.5](papers/2010-fontein-infrastructure.pdf#page=8) · [§4, pp. 11–12](papers/2010-fontein-infrastructure.pdf#page=11)

At 473 two such products reduce to the same proper symmetry. Keeping the quadratic multiplier recovers three earlier reduction digits for one source and five for the other. Including the outgoing equality gives four checks and six. Against a scan that shares its prefixes, producing and verifying these certificates cost more on the tested ordinary composites. [The two products and the measured costs](../ROUTE-SELECTION.md#what-to-keep-through-composition)

Run the arithmetic and then the selector replay from the repository root. The latter uses the project’s pinned Lean toolchain.

~~~sh
python3 reading-room/check.py
cd formal
lake build
lake env lean ../reading-room/RouteCount.lean
~~~
