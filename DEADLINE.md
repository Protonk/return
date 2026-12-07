# The price of a deadline

Turning at the first square gives a proper divisor on both 5,592,907 and 5,589,199. Starting at that square, the best worst-case time is **12 arithmetic ticks with zero departure bits and 11 with one**. The bit is $[Q_1>s]$, committed at $F_1$. The sender reads $Q_1=4411$ on the first input and $703$ on the second. [Exact deadlines](formal/Return/Deadline.lean#L180) · [Sender and opening coefficients](formal/Return/Deadline.lean#L58) · [Properness of both immediate turns](formal/Return/Deadline.lean#L73)

## What Dido sees and what the clock counts

Both 23-bit inputs begin **1010101010**. At the first eligible square Dido sees $s=2364$, cutoff 137, index 20, ordinal 1, $(P,Q)=(2357,9)$, root 3, an empty exact queue and an empty literal list. The ordinary exact walk supplies both snapshots. The input and $\widehat Q$ are private. The last register of the inverse root is 3046 on the first input and 1810 on the second. Comparing it with $s$ would reveal the departure bit. The walker initializes a reversal and makes its first equality check in the same paid operation. [Common handoff](formal/Return/Deadline.lean#L52) · [Initializer comparison](formal/Return/Deadline.lean#L67) · [Paid step](formal/Return/Serial.lean#L47)

One tick advances the active forward form or performs one reverse equality check, including the successful check. Passing a square updates both records on departure. A win requires the walk to return a checked proper divisor. A deterministic controller can use its whole public transcript and make any finite number of free saves and restores. Each checkpoint preserves a position, including a partly completed reversal. Restoring it replaces the active position. The controller can see the registers reached by a paid reverse check. [Forward update](formal/Return/Serial.lean#L18) · [Controller and checkpoint rules](formal/Return/Serial.lean#L104) · [Win condition](formal/Return/Serial.lean#L137)

## The five reachable squares

These are all eligible squares at most eleven **advances** from $F_{20}$, through $F_{31}$ inclusive. Ticks in the table start at $F_{20}$. [Exhaustive square and symmetry calculation](formal/Return/Deadline.lean#L80) · [Python replay](replay.py#L226)

| Input | Source and public square | Advances | Checks | Ticks to divisor | Divisor |
| ---: | --- | ---: | ---: | ---: | ---: |
| 5,592,907 | $F_{20}$, $(2357,9)$ | 0 | 11 | **11** | 331 |
| 5,592,907 | $F_{30}$, $(828,2809)$ | 10 | 13 | 23 | 331 |
| 5,589,199 | $F_{20}$, $(2357,9)$ | 0 | 12 | 12 | 203 |
| 5,589,199 | $F_{22}$, $(343,2025)$ | 2 | 9 | **11** | 11 |
| 5,589,199 | $F_{26}$, $(2243,3721)$ | 6 | 10 | 16 | 2,233 |

For every adaptive schedule, the ticks that produced the winning cursor occur in order among the ticks actually paid. A return from $F_j$ takes at least $j-20$ advances plus every check of that reversal, even if the controller saved several partial attempts. Each bold row uses all eleven ticks. The first input therefore requires eleven checks. The second requires two advances followed by nine checks. Before the first paid tick, every available checkpoint restores the original observation. A common departure message would force the same first paid move on both inputs. [Path and cost bound](formal/Return/SerialBounds.lean#L82) · [Forced paid traces](formal/Return/Deadline.lean#L96) · [First paid move](formal/Return/SerialBounds.lean#L161) · [Separation for every encoder](formal/Return/Deadline.lean#L159)

With the bit, turn immediately when it is set and pass to the next square when it is clear. With twelve ticks, turn immediately on both. Both policies use zero saves and zero restores. [One-bit routes](formal/Return/Deadline.lean#L130) · [Immediate turns](formal/Return/Deadline.lean#L136) · [Passing to the next square](formal/Return/Deadline.lean#L142)

## Seven ticks and time to look

On 48,297 and 65,255 the first square is $F_{14}$, with $(236,121)$ and an empty exact queue. Turning immediately or passing to the next square costs 4 or 18 ticks on 48,297, and 8 or 7 on 65,255. Two policies use zero departure bits. The **probe** saves $F_{14}$, advances twice, and tests whether $F_{16}$ is a square. The **opening choice** reads the public integer square root of the radicand at handoff. It turns immediately at $s=310$ and waits for the next square at $s=255$. [Control handoff and returns](formal/Return/DeadlineControl.lean#L18) · [Probe policy](formal/Return/DeadlineControl.lean#L39) · [Opening choice and public roots](formal/Return/DeadlineControl.lean#L82)

| Input | Public $s$ | Checked return (both policies) | Probe ticks | Probe saves / restores | Opening-choice ticks | Opening-choice saves / restores |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 48,297 | 310 | 3 at $F_{14}$ | $2+4=6$ | 1 / 1 | **4** | 0 / 0 |
| 65,255 | 255 | 5 at $F_{16}$ | $2+5=7$ | 1 / 0 | **7** | 0 / 0 |

At 48,297 the probe finds a nonsquare at $F_{16}$. Restoring its checkpoint recovers $F_{14}$ for the four-check turn. Choosing at handoff saves the two exploratory advances. At 65,255 the probe reaches the winning square and leaves its checkpoint unused. Both policies take seven ticks there, the minimum even for an informed schedule. Charging $c_s$ per save and $c_r$ per restore gives the probe costs $6+c_s+c_r$ and $7+c_s$, respectively. [Probe receipts](formal/Return/DeadlineControl.lean#L45) · [Opening-choice receipts](formal/Return/DeadlineControl.lean#L92) · [Checkpoint prices](formal/Return/DeadlineControl.lean#L50) · [Seven-tick optimum](formal/Return/DeadlineControl.lean#L60)

The eleven-tick pair above shares the ten-bit prefix 1010101010. A polynomial lift now gives two completions after **every prescribed binary prefix** with successful immediate turns and opposite required first paid moves at eleven ticks. One tick is also the largest advantage advice can buy under this clock. [Prefix construction and universal ceiling](PREFIX-DEADLINE.md)
