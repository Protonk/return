# One tick after any binary prefix

**Every prescribed binary prefix beginning in 1 has two completions on which one departure bit buys exactly one arithmetic tick.** For a prefix of length $h$, both completions append exactly $3h+360$ bits. Dido knows the prefix. At the first eligible square she sees the same leading ten bits, integer square root $s$, cutoff, index 20, ordinal 1, $(s-7,9)$, empty exact queue and empty literal list. Turning immediately gives a proper divisor on both inputs. The optimal worst-case deadline is 11 with one bit and 12 with zero bits. [Prefix deadline theorem](formal/Return/DeadlinePrefix.lean#L219) · [Public observation](formal/Return/FamilyDeadline.lean#L149)

| Completion | Eligible source | Advances from $F_{20}$ | Reverse checks | Ticks to a proper divisor |
| --- | --- | ---: | ---: | ---: |
| First | $F_{20}$ | 0 | 11 | **11** |
| Second | $F_{20}$ | 0 | 12 | 12 |
| Second | $F_{22}$ | 2 | 9 | **11** |

These are all the sources through $F_{31}$. The bit $[Q_1>s]$ is set on the first input. Dido turns there and advances twice on the second. Each winning route uses all eleven ticks. For every adaptive serial controller, the advances to its winning square and every check of that reversal occur in order among the ticks paid. Free opaque checkpoints preserve that bound. Equal messages and equal public histories force the same first paid action, so every encoder meeting the deadline must distinguish the pair. [Three-row table](formal/Return/FamilyDeadline.lean#L45) · [Forced traces](formal/Return/FamilyDeadline.lean#L68) · [One-bit controller](formal/Return/FamilyDeadline.lean#L124) · [Every encoder](formal/Return/FamilyDeadline.lean#L163)

## From the convergents to the three returns

For each original input $N$, the convergent $x/y$ satisfies $x^2-Ny^2=9$. Take $T=44{,}439{,}404{,}489{,}847{,}360$, $L=38{,}033{,}375{,}576{,}910{,}728$, $w=k(90+Lk)$ and $\Delta=Tw$. Replacing $x$ by $x+y\Delta$ and $N$ by $N+2x\Delta/y+\Delta^2$ preserves the norm. The common square root becomes $2364+\Delta$. The second walk’s $F_{22}$ coefficient is $2025+Lw=(45+Lk)^2$. [Lift and restored root](formal/Return/DeadlinePrefix.lean#L24)

The checker fits polynomial coefficients from five small parameter values. Lean checks the identities and both sides of each floor inequality in the original variable $t=k-1$. On the progression $t=101343j$, the primes 3, 11, 37 and 83 exclude the other even-indexed squares and the seven possible interior squares that could separate the cutoffs. The first nineteen coefficients exceed the cutoff, keeping both records empty. Lean runs the certified inverse roots through the reverse-step evaluator to symmetry and checks each extracted divisor against its input. [Coefficient witnesses](formal/Return/DeadlineData.lean) · [Forward and reverse certificates](formal/Return/DeadlineArithmetic.lean#L163) · [Checked returns](formal/Return/DeadlineArithmetic.lean#L140) · [Common cutoff](formal/Return/DeadlineReach.lean#L24) · [Ordinary handoff](formal/Return/DeadlineReach.lean#L97)

## Fitting the prescribed word

Let $Y$ be the left endpoint of the prefix interval. Choose the first grid point with $s(j)>\lfloor\sqrt Y\rfloor$. The integer square root $s(j)$ is quadratic in $j$, the inputs are quartic, and the distance from one pair to the next is $O(Y^{3/4})$ near size $Y$. Lean verifies $2^{284}j^4\le s(j)^2$ and $N_{\rm first}(j+1)\le s(j)^2+2^{292}(j+1)^3$. The crossing occurs by $j=2^{h+19}$. Its overshoot is at most $2^{3h+349}$, within the available width even after padding a short prefix with up to nine zeroes to fix the public ten bits. [Quadratic grid](formal/Return/DeadlinePrefix.lean#L253) · [Spacing at input size](formal/Return/DeadlinePrefix.lean#L83) · [Prefix bound](formal/Return/DeadlinePrefix.lean#L119)

For **101**, the checker and Lean give $k=214187011699$ and the same two 372-bit completions. The Python replay follows both inputs to the common square and checks all three divisors. [Both concrete inputs](formal/Return/DeadlinePrefix.lean#L243) · [Independent replay](replay.py#L281)

## Why one tick is the ceiling

On every odd input, two consecutive forward observations give $D=P_{i+1}^2+Q_iQ_{i+1}$. An odd $D$ gives $N=D$, and an even $D$ gives $N=D/2$. A zero-advice controller can save, advance once, recover $N$, and restore. For an announced allowance it searches the possible forward distances and reverse lengths, then executes a route that returns a checked proper divisor. If advancing is unavailable, any winning route consists entirely of checks at the current square. Thus one controller per deadline covers every odd input for which an input-informed schedule can win, at a cost of at most one extra tick. Controller computation, the save, and the restore are free under this clock. The work of selecting the route is the next cost to measure. [Recovering the input](formal/Return/Advice.lean#L24) · [Route search](formal/Return/Advice.lean#L75) · [Universal ceiling](formal/Return/Advice.lean#L241)
