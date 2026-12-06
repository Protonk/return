# The two nines of 259

**Worth turning back** means that reversing at this occurrence gives a divisor $1<d<N$ of the input. On the private inputs 259 and 403, exactly one bit saved after $F_1$ lets Dido make that decision at either of the first two squares. [Handoff.oneBitHandoff](formal/Return/Handoff.lean#L53) · [Proper divisor test](formal/Return/Walk.lean#L115)

## One bit, with the handoff fixed

Choose $N$ privately from $\{259,403\}$. After reading $F_1$, the walker sends a fixed-length message. Both histories have $Q_1=3$. A driver may extend either prefix to either of its first two squares, three or five advances later. Dido gets **only the message and the selected $(P,Q)$**. The driver hides $N$, $\widehat Q$, the clock, the square ordinal, and the intervening forms. [Handoff.Correct](formal/Return/Handoff.lean#L40) · [Handoff.initialForms](formal/Return/Handoff.lean#L102)

| Prefix | Earlier $P_1\bmod3$ | Query $(13,9)$ | Query $(14,9)$ |
| --- | --- | --- | --- |
| $N=259$, $F_1=(1,16,3)$ | 1 | $F_4$ gives 1. Skip. | $F_6$ gives 7. Turn. |
| $N=403$, $F_1=(1,20,3)$ | 2 | $F_6$ gives 13. Turn. | $F_4$ gives 1. Skip. |

The common query $(14,9)$ requires opposite answers. If the two messages agreed, a deterministic decoder would receive identical arguments there. Thus every correct encoder must attain two distinct message states. One bit suffices for **either** later query. Send $b=(P_1\bmod3)-1$ at $F_1$. Turn exactly when $P\bmod3\ne 1+b$. Each cell follows from the selected square, the reverse equality $P'=P$, and the divisor extracted there. [Four square returns](formal/Return/Handoff.lean#L73) · [Sender and decoder](formal/Return/Handoff.lean#L44) · [Fixed-length lower bound](formal/Return/Handoff.lean#L96)

Give Dido the **square ordinal** on these same inputs. The first square always returns 1 and the second always returns a proper divisor. She can skip the first and turn on the second with a single `Unit` message state, or **zero historical bits**. [Handoff.ordinalNeedsNoHistory](formal/Return/Handoff.lean#L85)

## Where the decision falls

Shanks keeps $(53,5)$ and later recognizes $5093\equiv5\pmod{53}$. For the executable test we use Gower and Wagstaff’s continued-fraction version. [Shanks’s return, (32)–(42)](https://homes.cerias.purdue.edu/~ssw/shanks.pdf#page=9) · [His queue, (74)–(78)](https://homes.cerias.purdue.edu/~ssw/shanks.pdf#page=25) · [Gower and Wagstaff, §§3.2–3.5](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=10)

Use multiplier one, including §3.3’s initialization $D=2N$ for $N\equiv1\pmod4$ and $D=N$ otherwise. Write $F_j$ as the unsigned registers $(\widehat Q,P,Q)$, with $P^2+\widehat Q Q=D$. Use $L=\lfloor(64D)^{1/4}\rfloor$ and $B=2L$. The loop starts at $i=0$ on $F_1$. Its first advance tests $F_2$, and its last possible test is $F_{B+2}$. The forward update computes the correction involving $P-P'$ in the integers. [Initialization](formal/Return/Walk.lean#L16) · [Advance](formal/Return/Walk.lean#L27) · [Bounded walk](formal/Return/Walk.lean#L45)

On departure from **each form**, the walker commits its update before the next form arrives. The snapshot at a square therefore contains the records just before lookup. [Snapshot calculation](formal/Return/Records.lean#L48)

- **Exact queue (§3.3).** Set $g=Q/2$ for even $Q$ and $g=Q$ for odd $Q$. If $2g\le L$, enqueue $(g,P\bmod g)$. At an even-indexed square $Q=r^2$, look up $(r,P\bmod r)$. Turn on a miss. On a hit, discard through the first match and continue, or stop at a period match if $r=1$. [queueEntry?](formal/Return/Records.lean#L7) · [consume](formal/Return/Records.lean#L37) · [queueAction](formal/Return/Records.lean#L70)
- **Sufficient list (§3.5).** Append the raw $Q$ when $Q<L$ for even $Q$ or $2Q<L$ for odd $Q$, using the integer $L$ above. Turn if $r$ is absent. Keep the list on a hit and apply the same period stop. The distinction between raw and halved even coefficients matters. If one instead saves only the normalized §3.3 keys, the first missed turn is already at $N=115$. There $Q=6$ gives key 3, and reversing at $F_4$ gives 5. [ListRule.coefficient?](formal/Return/Records.lean#L18) · [listAction](formal/Return/Records.lean#L73) · [normalizedFirstMiss](formal/Return/Census.lean#L39) · [normalized115](formal/Return/Examples.lean#L57)

In the ordinary queue/list comparison each receiver gets $N,j,\widehat Q,P,Q$ and its own record. It can take integer square roots and remainders, compare, and look up entries. The audit actually reverses every common square, including skips. It walks from the reduced inverse square root until $P'=P$, then takes $d=Q$ for odd $Q$ or $Q/2$ for even $Q$ and checks $d\mid N$. One step is a forward advance or a reverse equality test, including the successful test. Setup and record operations are outside this clock. The Lean evaluator allows 64 checks per reversal. It reports exhaustion separately, and each certified return reaches equality within that allowance. [Inverse square root](formal/Return/Walk.lean#L72) · [Reverse checks](formal/Return/Walk.lean#L94) · [Step count](formal/Return/Examples.lean#L12)

## When both clocks agree

Give Dido the form index, square ordinal, $(P,Q)$, literal list, and exact queue **keys**. The whole observation is $(4,1,(23,9),[6],[3])$ on both inputs below. $N$, the initialization branch and $\widehat Q$ remain hidden. [Clocked.Observation](formal/Return/Clocked.lean#L16) · [Clocked.sameObservation](formal/Return/Clocked.lean#L38)

| Private $N$ | Earlier departure with $Q=6$ | Exact queue at the first square | Actual reversal at $F_4$ |
| --- | --- | --- | --- |
| 341 | $P=26$ at $F_1$ | `[(3,2)]` | 1 in one check. Skip. |
| 583 | $P=19$ at $F_3$ | `[(3,1)]` | 11 in four checks. Turn. |

The queried residue is $23\bmod3=2$ in both runs. At 341 the earlier 2 matches. At 583 the earlier 1 gives a miss. Saving this distinction at the departure with key 3 gives the correct decision on both inputs, and every correct deterministic decoder needs the two messages to differ. The literal list elects to turn on both because 3 is absent from $[6]$. [Clocked.earlierDeparture](formal/Return/Clocked.lean#L54) · [Clocked.firstSquarePair](formal/Return/Clocked.lean#L33) · [Clocked.clockedHandoff](formal/Return/Clocked.lean#L68)

## What the walks returned

For $N=22{,}117{,}019$, $F_{18}=(6314,1737,3025)$ has $3025=55^2$ and an empty queue. The reduced inverse square root is $(55,4652,8653)$. On reverse check 8, $P'=P=4451$ and $Q=4451$, giving $4451\cdot4969=N$. [calibration](formal/Return/Examples.lean#L49) · [Gower and Wagstaff, §3.4, Tables 1–2](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=13)

On all **403 odd squarefree inputs from 3 through 1,000**, including primes, compare squares until either observer turns or reaches its period or bound. Of 472 common occurrences, the literal list skips five proper turns accepted by the queue. In $(N,j)$ order these are $(259,6),(403,6),(671,4),(703,4),(781,6)$. The smallest input is **259**. [Common-prefix stopping rule](formal/Return/Census.lean#L13) · [literalCensus](formal/Return/Census.lean#L35)

| Form at 259 | Exact queue | Sufficient list | Divisor on actual reversal |
| --- | --- | --- | --- |
| $F_4=(10,13,9)$ | $F_1$ stored $(3,16\bmod3)=(3,1)$. Since $13\bmod3=1$, consume the match. | 3 occurs in $[3,10]$. Skip. | 1 in 1 step |
| $F_6=(7,14,9)$ | $14\bmod3=2$. Only $(5,2)$ remains. Turn. | The same 3 remains. Skip. | **7 in 4 steps** |
| $F_{10}=(3,16,1)$ | Finished at $F_6$. | 1 is absent. Turn. | **7 in 5 steps** |

Both factor $259=7\cdot37$. From the second 9 the list spends four forward steps and five reverse ones. Turning immediately costs four. The skip costs **five extra steps to a factor**. [records259](formal/Return/Examples.lean#L28) · [delay259](formal/Return/Examples.lean#L32)

At **671** the decisive residue is still in the queue. At $F_2$, $Q=5$ and $P=21$ leave $(5,1)$. At $F_4=(19,14,25)$ the query is $(5,4)$. The queue can compare $4\ne1$ and turn. The list reads $[5]$ and skips. In three reverse checks $P'=P=11$, $Q=22$, and $d=11$. The list reaches $F_{10}$ six forward steps later and gets 11 in five reverse checks. Both split $671=11\cdot61$, eight steps apart. [records671](formal/Return/Examples.lean#L37) · [delay671](formal/Return/Examples.lean#L44)

## Storage in the ordinary walk

The handoff minimum counts the private message on the 259 and 403 histories. For the ordinary receiver, $N$ and the current form already suffice to try the return with zero historical bits. Rebuilding the queue from $N$ at $F_j$ costs $j-1$ forward advances plus the intervening record operations. In this search range a fixed-width encoding of $(N,j,\widehat Q,P,Q)$ takes $10+6+7+6+7$ bits. A queue pair fits in $4+4$ bits, a raw list entry in 5, and a record length in 6. Running the walk also needs the derived constants and arithmetic temporaries. The audit’s saved snapshots serve to print and check the experiment. [Reproduce the Python and Lean results](README.md#reproduce-the-first-investigation)
