# The two nines of 259

**Worth turning back** means that reversing at this occurrence gives a divisor $1<d<N$ of the input. At $N=259$, the first 9 gives 1 and the second gives 7. Replay from this directory with Python 3.8 or later.

```sh
python3 replay.py
```

## Where the decision falls

Shanks keeps $(53,5)$ and later recognizes $5093\equiv5\pmod{53}$. For the executable test we use Gower and Wagstaff’s continued-fraction version. [Shanks’s return, (32)–(42)](https://homes.cerias.purdue.edu/~ssw/shanks.pdf#page=9) · [His queue, (74)–(78)](https://homes.cerias.purdue.edu/~ssw/shanks.pdf#page=25) · [Gower and Wagstaff, §§3.2–3.5](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=10)

Use multiplier one, including §3.3’s initialization $D=2N$ for $N\equiv1\pmod4$ and $D=N$ otherwise. Write $F_j$ as the unsigned registers $(\widehat Q,P,Q)$, with $P^2+\widehat Q Q=D$. Use $L=\lfloor(64D)^{1/4}\rfloor$ and $B=2L$. The loop starts at $i=0$ on $F_1$. Its first advance tests $F_2$, and its last possible test is $F_{B+2}$.

On departure from **each form**, the walker commits its update before the next form arrives.

- **Exact queue (§3.3).** Set $g=Q/2$ for even $Q$ and $g=Q$ for odd $Q$. If $2g\le L$, enqueue $(g,P\bmod g)$. At an even-indexed square $Q=r^2$, look up $(r,P\bmod r)$. Turn on a miss. On a hit, discard through the first match and continue, or stop at a period match if $r=1$.
- **Sufficient list (§3.5).** Append the raw $Q$ when $Q<L$ for even $Q$ or $2Q<L$ for odd $Q$, using the integer $L$ above. Turn if $r$ is absent. Keep the list on a hit and apply the same period stop. The distinction between raw and halved even coefficients matters. If one instead saves only the normalized §3.3 keys, the first missed turn is already at $N=115$. There $Q=6$ gives key 3, and reversing at $F_4$ gives 5.

At the query each receiver gets $N,j,\widehat Q,P,Q$ and its own record. It can take integer square roots and remainders, compare, and look up entries. The audit actually reverses every common square, including skips. It walks from the reduced inverse square root until $P'=P$, then takes $d=Q$ for odd $Q$ or $Q/2$ for even $Q$. One step is a forward advance or a reverse equality test, including the successful test. Setup and record operations are outside this clock.

## What the walks returned

For $N=22{,}117{,}019$, $F_{18}=(6314,1737,3025)$ has $3025=55^2$ and an empty queue. The reduced inverse square root is $(55,4652,8653)$. On reverse check 8, $P'=P=4451$ and $Q=4451$, giving $4451\cdot4969=N$. [Gower and Wagstaff, §3.4, Tables 1–2](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=13)

On all **403 odd squarefree inputs from 3 through 1,000**, including primes, compare squares until either observer turns or reaches its period or bound. Of 472 common occurrences, the literal list skips five proper turns accepted by the queue. The smallest input is **259**.

| Form at 259 | Exact queue | Sufficient list | Divisor on actual reversal |
| --- | --- | --- | --- |
| $F_4=(10,13,9)$ | $F_1$ stored $(3,16\bmod3)=(3,1)$. Since $13\bmod3=1$, consume the match. | 3 occurs in $[3,10]$. Skip. | 1 in 1 step |
| $F_6=(7,14,9)$ | $14\bmod3=2$. Only $(5,2)$ remains. Turn. | The same 3 remains. Skip. | **7 in 4 steps** |
| $F_{10}=(3,16,1)$ | Finished at $F_6$. | 1 is absent. Turn. | **7 in 5 steps** |

Both factor $259=7\cdot37$. From the second 9 the list spends four forward steps and five reverse ones. Turning immediately costs four. The skip costs **five extra steps to a factor**.

At **671** the decisive residue is still in the queue. At $F_2$, $Q=5$ and $P=21$ leave $(5,1)$. At $F_4=(19,14,25)$ the query is $(5,4)$. The queue can compare $4\ne1$ and turn. The list reads $[5]$ and skips. In three reverse checks $P'=P=11$, $Q=22$, and $d=11$. The list reaches $F_{10}$ six forward steps later and gets 11 in five reverse checks. Both split $671=11\cdot61$, eight steps apart.

## One bit, with the handoff fixed

Choose $N$ privately from $\{259,403\}$. After reading $F_1$, the walker sends a fixed-length message. Both histories have $Q_1=3$. A driver may extend either prefix to either of its first two squares, three or five advances later. Dido gets **only the message and the selected $(P,Q)$**. The driver hides $N$, $\widehat Q$, the clock, and intervening forms. Dido must decide whether to turn.

| Prefix | Earlier $P_1\bmod3$ | Query $(13,9)$ | Query $(14,9)$ |
| --- | --- | --- | --- |
| $N=259$, $F_1=(1,16,3)$ | 1 | $F_4$ gives 1. Skip. | $F_6$ gives 7. Turn. |
| $N=403$, $F_1=(1,20,3)$ | 2 | $F_6$ gives 13. Turn. | $F_4$ gives 1. Skip. |

With an empty message the same $(14,9)$ requires opposite answers. One bit suffices for **either** later query. Send $b=(P_1\bmod3)-1$ at $F_1$. Turn exactly when $P\bmod3\ne 1+b$. The four independent reversals in the table verify the decoder on its whole domain.

This minimum counts the private message on these two histories. For the ordinary receiver, $N$ and the current form already suffice to try the return with zero historical bits. Rebuilding the queue from $N$ at $F_j$ costs $j-1$ forward advances plus the intervening record operations. In this search range a fixed-width encoding of $(N,j,\widehat Q,P,Q)$ takes $10+6+7+6+7$ bits. A queue pair fits in $4+4$ bits, a raw list entry in 5, and a record length in 6. Running the walk also needs the derived constants and arithmetic temporaries. The audit’s saved snapshots serve to print and check the experiment.
