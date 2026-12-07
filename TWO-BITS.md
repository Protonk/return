# One or two bits at the root-15 handoff

**The three named histories require three attainable messages, hence two fixed-width bits. With an odd composite input promised to support both queries on the ordinary exact walk, exactly one bit suffices.** In both games the walker commits at $F_1$. The driver then chooses $(127,225)$ or $(73,225)$. Dido sees only the message and the chosen $(P,Q)$ and must say whether reversing there returns a proper divisor. [Three-history handoff](formal/Return/TwoBit.lean#L74) · [Fixed-width lower bound](formal/Return/TwoBit.lean#L89) · [Composite handoff](formal/Return/TwoBitComposite.lean#L141)

An input supports both queries when both occur in the ordinary exact walk up to and **including its first stop**. A skip continues the walk. A turn or period stop includes that square and ends the search. The driver uses the first occurrence of the chosen query, and the evaluator reverses there to check the divisor against $N$. The table lists every odd input satisfying the occurrence rule. [Ordinary exact prefix](formal/Return/Records.lean#L125) · [First occurrence](formal/Return/TwoBit.lean#L26) · [Completeness theorem](formal/Return/TwoBitComposite.lean#L35) · [Four rows of checked returns](formal/Return/TwoBitComposite.lean#L67)

| Private $N$ | $Q_1$ | Query $(127,225)$ | Query $(73,225)$ |
| --- | ---: | --- | --- |
| 13,577 (prime) | 258 | $F_{38}$ returns 1. Skip. | $F_{74}$ returns 1. Skip. |
| 34,277 = 151 × 227 | 433 | $F_{22}$ returns 1. Skip. | $F_{42}$ returns **151**. Turn. |
| 37,279 = 11 × 3,389 | 30 | $F_{70}$ returns **11**. Turn. | $F_6$ returns 1. Skip. |
| 40,879 (prime) | 75 | $F_{20}$ returns 1. Skip. | $F_{70}$ returns 1. Skip. |

**On the original three histories**, the low two bits of $Q_1$ send 01 at 34,277, 10 at 37,279, and 11 at 40,879. Every pair of those rows disagrees in some column, which the driver can select after the commitment. Extending that encoder to 13,577 would also send 10 because $258\equiv30\pmod4$. At $(127,225)$ those two inputs return 1 and 11. [Original sender and decoder](formal/Return/TwoBit.lean#L51) · [Attainable messages](formal/Return/TwoBit.lean#L60) · [Low-bit collision](formal/Return/TwoBitComposite.lean#L74)

**On the composite inputs**, send the parity of $Q_1$. Odd means turn at $(73,225)$ and even means turn at $(127,225)$. The opposite verdicts at $(127,225)$ force every correct sender to distinguish the two inputs. The two all-unit rows are prime. [Primality certificates](formal/Return/TwoBitComposite.lean#L107) · [Composite domain](formal/Return/TwoBitComposite.lean#L112) · [Parity upper and lower bounds](formal/Return/TwoBitComposite.lean#L141)

To exhaust the possible inputs, take $a=\widehat Q$ at $(73,225)$ and $s=\lfloor\sqrt D\rfloor$. The forward recurrence gives $a\le s+73$. For odd $N$, the radicand is 2 or 3 modulo 4, so $s^2<D=73^2+225a\le73^2+225(s+73)$. Thus $s<298$ and $a\le370$. Lean recovers the candidate input from each $a$ from 0 through 370, checks its initialization branch, and tests both outward occurrences. This prices the whole message sent at $F_1$. The minimum that must survive from an individual queue entry to decide whether to turn remains open. [Preceding coefficient bound](formal/Return/ForwardInvariant.lean#L109) · [Exhaustive calculation](formal/Return/TwoBitComposite.lean#L30)

## Identify a marked departure

At $N=105{,}353$, the exact queue at $F_{59}$ holds four entries with key 15. Privately mark one departure. The driver chooses a later query and Dido must say whether its first match consumes the marked entry. Tagging each write with its departure index lets the audit identify that match. Erasing the tags gives the entire ordinary exact trace. [Queue at $F_{59}$](formal/Return/Marked.lean#L41) · [Erasure of the tags](formal/Return/Marked.lean#L14)

| Departure | Residue | Consuming square | Public $(P,Q)$ | Reverse checks | Divisor |
| --- | ---: | --- | --- | ---: | ---: |
| $F_{32}$ | 1 | $F_{60}$ | $(391,225)$ | 32 | 1 |
| $F_{35}$ | 4 | $F_{68}$ | $(409,225)$ | 35 | 1 |
| $F_{52}$ | 11 | $F_{94}$ | $(266,225)$ | 46 | 1 |
| $F_{55}$ | 14 | $F_{102}$ | $(284,225)$ | 49 | 1 |

Given two different marks, choose the query that consumes the first. This forces four different messages. The two upper-half bits modulo 3 and 5 attain all four states. Ask the original proper-divisor question at the same four queries and the constant answer “skip” works with zero historical bits. [Four first matches and reversals](formal/Return/Marked.lean#L44) · [Four messages](formal/Return/Marked.lean#L63) · [Identification theorem](formal/Return/Marked.lean#L67) · [Zero-bit turn decision](formal/Return/Marked.lean#L84)

## Preserve the first match

On every odd input, the signed forward update preserves $P^2+\widehat Q Q=D$ starting from $F_1$. Suppose the input is also squarefree and $Q=r^2$ at an eligible square. An even $r$ would give $D\equiv P^2\pmod4$, whereas $D$ is 2 or 3 modulo 4. A prime dividing both $r$ and $D$ would divide $P$, forcing its square to divide $D$. This prime is odd, so its square would also divide $N$, including in the initialization branch $D=2N$. Thus $r$ is odd and coprime to $D$. [Forward invariant](formal/Return/ForwardInvariant.lean#L100) · [Eligible roots](formal/Return/LocalSigns.lean#L112)

For a saved residue $t$ and query residue $u$ of the same key $r$, the invariant gives $t^2\equiv D\equiv u^2\pmod r$. Take a prime power $\ell^e\mid r$ with $e\ge1$. If $\ell$ divided both $t-u$ and $t+u$, it would divide $2u$, which is a unit modulo $\ell$. Thus its entire power divides one of the two factors. The roots are equal or opposite modulo $\ell^e$, and the upper-half bit modulo $\ell$ distinguishes the two signs. [Prime-power alternatives](formal/Return/LocalSigns.lean#L137) · [One bit for a prime power](formal/Return/LocalSigns.lean#L167)

The Chinese remainder theorem gives uniqueness from the prime-power components. Lean proves it here by cancellation. Agreement at every prime makes $t+u$ coprime to $r$. Cancelling it in $(t-u)(t+u)\equiv0\pmod r$ gives equality of the reduced residues, including for keys with repeated prime factors. [Equality at the whole key](formal/Return/LocalSigns.lean#L182) · [Granville on the Chinese remainder theorem](https://dms.umontreal.ca/~andrew/PDFpre/ElementaryBook.pdf#page=16)

The compressed walker retains the ordered keys and one residue bit per distinct prime divisor of each key. It factors the **queue key** by trial division to encode a write or a lookup. Factoring keys, constructing the bit lists, and scanning the queue all cost work beyond the bit count. On a miss both walkers keep their queues. On a hit their first matching positions agree, and encoding after deletion gives the same suffix as deleting in the compressed queue. Starting empty and applying each walker's own lookup, deletion, and write gives corresponding queues at every arrival through the ordinary stop. [Encoder](formal/Return/LocalSigns.lean#L10) · [Bit count](formal/Return/LocalSigns.lean#L39) · [First position and deletion](formal/Return/FirstMatch.lean#L60) · [Independent walks](formal/Return/FirstMatch.lean#L88) · [Ordinary square snapshots](formal/Return/FirstMatch.lean#L123)

At $N=7{,}433$, $F_{40}$ shows $(104,225)$ and asks for $104\bmod15=14$. The key-15 residues in order are $[4,14,1,11]$. Both the exact and modulo-5-only walkers say “skip.” The modulo-5 bit matches the first entry, 4, and leaves 14 in the queue. The two signs match the second entry, 14, and remove both 4 and 14, just as the exact queue does. [Four sign words at 15](formal/Return/FirstMatch.lean#L132) · [First positions and surviving suffixes at 7,433](formal/Return/FirstMatch.lean#L138)

## Resume after a unit return

At $N=25{,}853$, let each receiver checkpoint the forward form, index, remaining forward allowance, and its own live queue before attempting a reverse walk. A proper divisor ends the game. On a unit return at a nonperiod square, restore the checkpoint, apply the usual departure update, and continue. Each forward advance and each reverse equality check costs one tick, including the successful check. An exhausted reversal has its own outcome. [Rules and clock](formal/Return/Resume.lean#L36)

| Receiver | Trials in order (checks, divisor) | Advances | Checks | Ticks to 103 | Saves | Restores |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Exact queue | $F_{38}$ (20, 103) | 37 | 20 | **57** | 1 | 0 |
| Try every square | $F_{14}$ (8, 1), $F_{24}$ (10, 1), $F_{38}$ (20, 103) | 37 | 38 | **75** | 3 | 2 |
| Upper-half bit at each key | $F_{54}$ (26, 1), $F_{56}$ (31, 103) | 55 | 57 | **112** | 2 | 1 |

The upper-half walker gets 103 on its first square after resuming from $F_{54}$. It spends **37 more arithmetic ticks** than trying every square. During a trial, one forward checkpoint stays live alongside the reverse registers. Its size includes that receiver’s queue. The audit log records completed trials and is invisible to the receiver. For a price $s$ per save and $c$ per restore, the three costs in table order are $57+s$, $75+3s+2c$, and $112+2s+c$. The arithmetic clock sets both charges to zero. [Completed trials](formal/Return/Resume.lean#L68) · [37-tick difference](formal/Return/Resume.lean#L74) · [Checkpoint charges](formal/Return/Resume.lean#L80)
