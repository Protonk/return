# What it costs to choose the square

**At $N=13{,}207=47\cdot281$, a 32-tick deadline forces the walker to pass a square that returns 47.** From the ordinary handoff at $F_6$, the shared scan spends 48 simulated advances and checks finding the winning route. Given only the winning forward distance, a verifier spends 32. On the board the walker takes 32 ticks to return the divisor. [Kernel-checked sources, route and forced trace](formal/Return/RouteSearch.lean)

| Source | Queue lookup on arrival | Advances from handoff | Checks to first symmetry | Divisor | Total ticks |
| --- | --- | ---: | ---: | ---: | ---: |
| $F_6$ | $(9,7)$, hit | 0 | 2 | 1 | 2 |
| $F_{24}$ | $(3,2)$, miss | 18 | 16 | 47 | 34 |
| $F_{28}$ | $(3,1)$, miss | 22 | 10 | 47 | **32** |

The queue recommends turning at $F_{24}$. At that moment 14 checks remain. Passing four more forms leaves exactly ten. The scan spends 22 advances and $2+14+10$ checks. At allowance 34 the same scan can accept $F_{24}$. At 32, `forced13207` proves that every successful serial controller pays the 22 advances and ten checks in order, even with checkpoints. [Ordinary queue rule](formal/Return/Records.lean) · [Serial game](formal/Return/Serial.lean)

## The handoff and the three measurements

Take the first eligible square reached from $F_1$. Dido sees the public form and records. On every census input she can save, pay one advance, recover $D=P_{i+1}^2+Q_iQ_{i+1}$ and hence the odd $N$, then restore. At 13,207 the two readings give $83^2+81\cdot78=13{,}207$. All planners start at this restored point. $T$ is the allowance for the route there. A player who needed the probe pays **one additional tick, one save and one restore**. [Public observations and recovery](formal/Return/Advice.lean)

- **Find.** Pass each eligible source in increasing forward distance $d<T$. Try its reversal once for up to $T-d$ checks. Stop at the first proper hit or when the period, forward bound or deadline prevents further search. A period square can itself be tried. Count one simulated `Serial.pay` per advance or check. Cache the selected route.
- **Verify a supplied source.** Receive only $d$. Advance $d$ times from the same handoff and check until the first symmetry or the allowance expires. The verifier reads the divisor there and tests it against $N$. A successful verification costs $d+c$ simulated calls.
- **Execute.** From the restored board, pay $d$ advances and $c$ checks. The successful equality is check $c$. The win occurs when the walker returns a proper divisor. The certificate and the query to the planner are off-board work.

On the published **10** pair at $T=11$, the restarting enumerator spends 66 and 152 simulated calls. Sharing the forward and reverse prefixes cuts these to **11 and 22**. Given the source, verification and execution each cost eleven on either input. On every lift, one paid probe exposes $Q_{21}\bmod8=2$ or $6$, selecting the known route with one residue test and zero simulated walk calls. The inputs themselves are respectively 3 and 7 modulo 8. At $12{,}031=53\cdot227$, the ordinary $F_{20}$ has $(P,Q)=(104,9)$ and $Q_{21}=158\equiv6\pmod8$. Here $F_{20}$ alone wins by eleven, yielding 53. The other source in the window, $F_{24}$, returns 1 on check ten. [Restart counts](reading-room/RouteCount.lean) · [Shared counts, probe identity, winning routes and off-family control](formal/Return/RouteSearch.lean)

The word-read experiment charges for access to the fresh coefficient. A fixed machine-word address can miss the route even with free arithmetic on every observed value. [Two-bit and 64-bit comparisons](WORD-PROBES.md)

## What to keep through composition

Gower and Wagstaff's Fast Return starts once a proper square is known. They propose composing into a neighborhood and searching both ways for an ambiguous form. To test this idea as a **route selector**, take one specified product at each eligible $F_i$. Compose its reduced inverse root with the principal form at $F_{i/2}$. Rebuild that principal walk once, as far as requested, from $F_1$ after the probe. Reduce the product, then test the landing, its left neighbor and its right neighbor in that order until one exhibits an outgoing proper symmetry. If these proposals yield no verified win, try the deferred sources from cached forward forms. The fallback makes a missed proposal cost time without losing a winning input. [Gower–Wagstaff, composition and reduction, pp. 3–5](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=3) · [Fast Return, p. 37](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=37) · [Producer and verifier](route_search.py)

**At 473, both products land exactly on the same symmetry.** Write $(a,p,c)$ for the signed form $(a,2p,c)$, so $p^2-ac=D=946$. Each raw product below takes one right reduction to $(21,22,-22)$. Its outgoing check gives 11. The multiplier $U$ retained along the way distinguishes the two trips.

| Source | Raw product | $U$ | Digits before the outgoing equality | Route ticks from $F_6$ |
| --- | --- | --- | --- | ---: |
| $F_6$ | $(-45,-1,21)$ | $(61+2\sqrt{946})/21$ | $1,1,2$ | $0+4=4$ |
| $F_{12}$ | $(150,-64,21)$ | $(1261+41\sqrt{946})/21$ | $1,19,1,1,2$ | $6+6=12$ |

For the arithmetic, attach the ideal $I(f)=\langle a,p+\sqrt D\rangle$ to a form. Carry $U$ such that the landing ideal is $I(G_0)/U$, where $G_0$ is the initialized reverse form. Overall sign is immaterial. A right reduction replaces $I(f)$ by $(\sqrt D-p)I(f)/a$, so multiply $U$ by $(p+\sqrt D)/(-c)$. For a left step use the inverse multiplier of the right step back. In Gauss composition the primitive product divides the ideal product by $g=\gcd(a_1,p_1+p_2,a_2)$, so multiply the principal form's $U$ by $g$. All three coefficients of the quadratic number are kept as integers with a common denominator. [Ideal correspondence, pp. 7–8](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=7)

For registers $(\widehat Q,P,Q)$ put $\xi=(\sqrt D-P)/\widehat Q=Q/(\sqrt D+P)$. Express $U$ and $U\xi_{\rm start}$ in the basis $(1,\xi_{\rm end})$. Their coordinates must form an integral matrix of determinant $\pm1$, up to overall sign. On the first row at 473 the matrix is $\left(\begin{smallmatrix}5&2\\3&1\end{smallmatrix}\right)$, on the second $\left(\begin{smallmatrix}103&41\\98&39\end{smallmatrix}\right)$. Factor it from the left into digit matrices $\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. Each digit represents one earlier reduction, since $1/\xi_i=a_i+\xi_{i+1}$. The verifier checks its floor inequalities, the register invariant, and the absence of equality before advancing. It then checks the endpoint, its outgoing equality, the divisor and the allowance. Lean's `firstHit` proves the elapsed check count for **any** accepted digit word. Python constructs the products, multipliers and matrices. Lean also checks both words and the two actual returns at 473. [Digit theorem and concrete matrices](formal/Return/RouteCertificate.lean) · [Ordinary sources](formal/Return/RouteSearch.lean)

The first-hit test matters even with an exact multiplier. At 77 the unrestricted reductions from $F_8$ have a unit symmetry on check three and a symmetry giving 11 on check seven. The multiplier $(3847+310\sqrt{154})/3$ leads to the latter with six digits $1,4,12,4,1,7$. The verifier rejects at the third digit. The serial walker has already finished with 1. On the paper's $22{,}117{,}019$ example the product from $F_{18}$ lands on the printed $G_7$. Seven digits and the outgoing equality certify 4,451 on check eight. [First hit at 77](formal/Return/RouteSearch.lean) · [Paper's Tables 1–2](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=13) · [Both replays](route_search.py)

## Bounded census

Start with all 5,842 odd squarefree composites through 20,000. Keep those with at least two distinct eligible sources reachable by legal forward moves from the ordinary handoff at $0\le d<32$. This fixes **3,798 inputs and 14,052 source occurrences before testing any reversal**. The factors used to form the cohort stay with the enumerator. Use this same cohort at all six allowances. The scan chooses the earliest timely source. The composition planner can choose a different timely source.

| $T$ | Winnable inputs | Wins requiring a later source | Scan calls, all inputs | Scan calls, winners only | Supplied-source checks and advances, winners only | Wins certified by composition before fallback |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1,981 | 1 | 15,966 | 4,173 | 4,172 | 1,906 |
| 8 | 2,542 | 124 | 24,113 | 7,955 | 7,716 | 2,402 |
| 11 | 2,805 | 266 | 28,111 | 10,948 | 10,333 | 2,637 |
| 16 | 3,038 | 450 | 33,501 | 14,874 | 13,544 | 2,849 |
| 24 | 3,261 | 664 | 40,113 | 20,501 | 18,056 | 3,069 |
| 32 | 3,410 | 813 | 44,130 | 25,896 | 22,269 | 3,231 |

Among the 813 later-source wins at 32, only **13,207** requires passing an earlier source whose first symmetry gives a proper divisor. The other 812 can use their first proper source. At the five smaller allowances every winnable input can use its first proper source. All 14,052 first hits occurred within the independent audit's 64-check cap. Whenever a proposed endpoint coincided with a timely first hit, its carried multiplier verified. At $T=11$ the fallback found the remaining 168 wins.

**The exact certificates recovered the timing. Producing and checking them cost more here.** At $T=11$ the composition planner used 12,334 forward advances, 8,370 fallback reverse checks and 14,160 advances rebuilding the principal forms. Those three counts alone sum to **34,864** against the shared scan's **28,111**. It also made 5,033 Gauss products, 22,859 quadratic-number multiplications and checked 7,534 quotient digits. Across the 2,805 wins, executing its chosen routes cost 10,552 board ticks versus 10,333 for the shared scan's choices.

The replay prints the operation counts separately, including extended-gcd quotient iterations, product reductions, endpoint probes, exact coordinate divisions and digit divisions. Give each listed event one unit, including nested events, and the composition planner was cheaper in **zero of 22,788** input–allowance pairs. Coprime normalization is included in a quadratic product. Across the census its largest stored multiplier coefficient needed 61 bits. These figures price this half-index producer, radius-one search and digit verifier under the stated accounting. The open cost is whether one can certify a *block* of reductions, including absence of an earlier symmetry, more cheaply than checking its digits individually.

From the repository root, run

```sh
python3 route_search.py --trace 13207 32
python3 route_search.py --trace 473 12
(cd formal && lake build)
python3 route_search.py --lean
```

The last command independently enumerates the cohort in Lean, compares every source's first hit, executes its advances and checks in `Serial.linear`, and checks the shared scan's route and simulated call count at each allowance. The aggregate counts are executable census results. The forced board trace at 13,207 and the digit-word implication are kernel theorems. [Lean census](formal/RouteCensus.lean) · [Audit](formal/Audit.lean)
