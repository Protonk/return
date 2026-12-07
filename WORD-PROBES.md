# What does a word read buy at the first square?

## Three prices at F6

**On the same two odd inputs, committing to one fixed source costs 52 ticks in the worst case. A paid probe that chooses the source costs 28. Following the ordinary exact queue costs 27, with no checkpoint.** Count from the first eligible square $F_6$. Each forward advance and each reverse check costs one tick, including the first check. Run this command from the repository root to reproduce all three prices and both queue misses.

```sh
python3 public_word_policy.py --f6
```

The two inputs have the same leading ten bits (value 887), $s=3813$, cutoff 174, ordinal 1 and $(P,Q)=(3810,121)$. The root is 11, the exact queue is $[(11,4)]$, and the literal record is $[22]$. The next form has $P'=3813$ and its low word of $Q'$ is either 9 or 42. The table counts the paid advance to see that word. Saving and restoring the probe cursor each cost zero board ticks. [Public handoffs and complete input tables](formal/Return/PublicWordPolicy.lean)

| Input | Commit to $F_{34}$ | Save, probe, restore, then commit | Follow the exact queue |
|---|---|---|---|
| 7,270,029 | $28+4=32$ ticks, divisor 3 | Word 9 selects $F_{10}$, $1+4+5=10$ ticks, divisor 3 | Turn at $F_{10}$, $4+5=9$ ticks, divisor 3 |
| 14,544,051 | $28+24=52$ ticks, divisor 87 | Word 42 selects $F_{26}$, $1+20+7=28$ ticks, divisor 3 | Turn at $F_{26}$, $20+7=27$ ticks, divisor 3 |
| **Worst case** | **52** | **28** | **27** |

**Why Dido can wait.** On both inputs the $F_6$ query $(11,4)$ hits. The ordinary walk consumes that match and advances. On 7,270,029 the next eligible square is $F_{10}$. Its query $(33,18)$ misses the queue $[(9,6)]$. On 14,544,051 the next eligible square is $F_{26}$. Its query $(7,5)$ misses $[(21,12)]$. The root, residue and current queue are public on arrival at each square. Dido turns on the first miss. Every advance she has paid for leads to that very source, so she can finish from the live cursor. [Queue actions, controller receipts and lower bounds](formal/Return/PublicPolicyCloseout.lean)

**Why the prices are exact.** Write $d$ for the distance from $F_6$ to a source. With 27 route ticks, the complete winning sets are $\{4,16\}$ and $\{20\}$. Through tick 51 they remain disjoint. At 52 they are $\{4,16,28,32\}$ and $\{20,28\}$, so their first shared choice is $d=28$, at $F_{34}$. Choosing a source after a restored probe uses one extra tick on top of execution. On the slower input even an informed walker needs 27 ticks from $F_6$. The queue attains that bound directly. [Complete sources, elapsed times and divisors](formal/Return/PublicWordPolicy.lean) · [Executed receipts and lower bounds](formal/Return/PublicPolicyCloseout.lean)

## Which word selects an eleven-tick route?

**Sixteen odd composites reach the same ordinary first square. With two-bit words, exactly two reads of the fresh coefficient are necessary and sufficient to choose a source by eleven ticks. With 64-bit words, one read at address 4 suffices.** The lowest four machine words agree on two inputs that require opposite moves. On the earlier 23-bit pair only address 0 can help. No globally fixed 64-bit address works on both handoffs, even if each handoff gets its own decoder. The public square root tells the selector which address to use. [Checked observations and selectors](formal/Return/WordProbeWitness.lean)

| Promise at the restored handoff | Width | What one read can settle |
|---|---:|---|
| Sixteen 3,355-bit inputs | 2 | Each of the 839 occupied addresses confuses the late turn with an immediate turn. Reading addresses 1 and 130 settles the choice. |
| Same inputs, same deadline | 64 | Addresses 0 through 3 each fail. Each address from 4 through 26 can distinguish the late turn. |
| 5,592,907 and 5,589,199 | 64 | The fresh coefficients are 3,114 and 2,702. Address 0 settles the choice. All higher words are zero. |
| Three 8,197-bit inputs | 64 | Exactly addresses 27 through 60 settle the choice. Rows 0 and 1 agree on their lowest 1,730 bits. |

## What the selector receives

Start at the ordinary first eligible square. The program can preprocess the promise, the deadline and the full public handoff without charge. It saves the handoff, pays for one legal forward advance and restores the handoff, its only saved cursor. Write $s=\lfloor\sqrt D\rfloor$ and $(P,Q)$ for the saved public query. The next middle coefficient $P'=\lfloor(s+P)/Q\rfloor Q-P$ is already determined. The selector gets the entire next public view with $Q'$ masked, and may query its register at an aligned address $j$ to obtain $\lfloor Q'/2^{wj}\rfloor\bmod 2^w$. Address zero is the low word. Out-of-range addresses return zero. All sixteen registers have the same 1,678-bit length. [Public view and paid transition](formal/Return/Serial.lean) · [Observation certificate](formal/Return/WordProbeWitness.lean)

The selector commits to a forward distance $d$ before route execution. A distance wins if the walker can advance there from the saved point and its first reverse symmetry returns a checked proper divisor within the allowance $T$. All such distances count. The paid observation adds one board tick, one save and one restore outside $T$. Computation on permitted observations, including a lookup table shared by the promise, is free. The selector gets no private history, hidden register, per-input advice or second board transition. [Source enumeration, execution and completeness for checkpoint schedules](formal/Return/WordProbe.lean)

For a common public view let $W_i$ be input $i$'s set of winning distances. One read suffices exactly when there is an address $j$ such that, for each word value obtained there, **all inputs returning that value have a winning distance in common**. The decoder chooses such a distance. A lower bound can therefore allow arbitrary preprocessing and arbitrary arithmetic on the word. Distinguishing two complete registers is insufficient evidence for a two-read price. [Theorem `oneRead_iff`](formal/Return/WordProbe.lean)

## The two decisions

On all sixteen inputs the handoff is $F_{20}$, with the same leading ten bits (value 620), square root, cutoff, ordinal 1, query $(s-7,9)$, root 3 and two empty records. After the advance, $F_{21}$ has middle coefficient $s-5$, ordinal 2, no square, queue $[(9,8)]$ and literal list $[9]$. The only differing field is $Q'$. The complete timely sets are $W_0=\{2\}$ and $W_1=\cdots=W_{15}=\{0\}$. At row 0, reversing at $F_{20}$ takes twelve checks. Two advances and nine checks return a proper divisor at $F_{22}$. At row 1 the immediate reversal succeeds in nine checks. [Inputs, both views and all winning distances](formal/Return/WordProbeWitness.lean) · [Independent source replay](word_probe.py)

- At two bits, row 0 reads 3 at address 1, as do rows 1, 6 and 13. It reads 0 at address 130, as do rows 2, 9, 10 and 14. Only row 0 reads both values. Choose distance 2 on $(3,0)$ and distance 0 otherwise. Lean checks a conflicting row at **every** occupied single address, and deals separately with arbitrarily high addresses.
- At 64 bits, rows 0 and 1 share the low 256 bits. In increasing address order the four words in hexadecimal are `23a0799d8b1c9e8e`, `ce42b75d8efe4b35`, `fdd73101822de6b7` and `e1d3d3bac17ddbcb`. Address 4 reads `63046e05567035c4` on row 0 and `15672e2b679b2f58` on row 1. The first value occurs only on row 0. This machine word contains bits 256 through 319, including the two-bit digit at address 130. Even reading the four low words together leaves the decision open.
- Across both handoffs, any globally fixed address fails. Address 0 loses on large rows 0 and 1. At any positive address, the two small inputs both read zero and require opposite routes. A selector seeing $s=2364$ reads address 0 and advances twice exactly on 2,702. At the large handoff it reads address 4 and uses the comparison above. [Kernel proofs of the lower bounds and attaining selectors](formal/Return/WordProbeWitness.lean)

## Why three fixed addresses are necessary across three handoffs

The three 8,197-bit inputs have a common $F_{20}$ handoff and 4,099-bit fresh registers. Row 0 needs two advances and nine checks. Rows 1 and 2 must reverse immediately and pay nine and ten checks respectively. Rows 0 and 1 first differ at bit 1,730 (numbering from zero). They also agree at addresses 61 through 63, and rows 0 and 2 read 6 at address 64. All higher words are zero. Exactly addresses **27 through 60** isolate row 0. At address 27 the three words in row order are `2c0fc6bc172110a4`, `fac85fdb671d0eb8` and `6ff0c396f0ab44af`. [Witness and exact address classification](formal/Return/WordAddressReview.lean) · [Parameter reconstruction](replay_word_address_review.py)

Suppose Dido must fix the same addresses for all three promises, but can use a different decoder at each handoff. To distinguish a pair requiring opposite routes she needs address 0 on the small pair, an address in 4–26 on the sixteen rows, and an address at least 27 on the 8,197-bit example. These requirements are disjoint, even for a decoder that receives both words of a proposed fixed pair together. Three addresses suffice. Fix **(0, 4, 27)** and use the indicated coordinate at each handoff. If Dido can choose the address after seeing the handoff, she makes just one read on each. [No fixed pair, an attaining triple and the first differing bit](formal/Return/WordAddressCloseout.lean)

## How to choose an address from the public data

From $(s,P,Q)$ Dido can predict $P'$. Enumerate the integers $Q'$ consistent with $s^2 < P'^2+Q Q' \le s^2+2s$, recover the candidate odd inputs, and replay their prefixes against the leading bits, first square and both records. At $F_6$ the interval is $[1,63]$. The arithmetic filters leave 24 prefixes to start. Replaying them takes 112 simulated advances and leaves exactly the two inputs above. Enumerating their sources through tick 52 takes another 89 simulated advances, 87 reverse checks and nine reverse initializations. These are costs of preparing the choice. On the board Dido pays one advance to read the word, then executes the chosen route. A second two-input handoff at $F_{20}$ gives worst-case prices of 70, 51 and 50 for the same three policies. [Public completion proof and both tables](formal/Return/PublicWordPolicy.lean) · [Counted replay](public_word_policy.py)

For a promise given by the tail pairs below, Dido can predict the registers directly. Group the candidates by their word at a trial address and intersect the timely source sets in each group. If an intersection is empty, compare that group's registers by XOR against one representative. Any address at which all members still agree will fail for the same group, so Dido can skip to the next differing word. Even asking to identify the row, the sixteen-row promise needs only trial addresses 0 and 4 (32 predicted word extractions and one register XOR). The 8,197-bit promise needs trials 0 and 27 (six extractions and one XOR). The actual input supplies one word at the chosen address. [Address planner and operation counts](public_word_policy.py)

### An eleven-tick controller using bit 2 of word 0

On a further three-row $F_{20}$ handoff, address 0 confuses rows 0 and 1 when Dido must commit to a source after restoring. Address 1 confuses rows 0 and 2. Address 2 distinguishes all three. A live controller can use just bit 2 of word 0 together with the public square test. It saves $F_{20}$ and pays to reach $F_{21}$. If the bit is clear (row 2), it restores and pays ten checks. If the bit is set, it advances to $F_{22}$. Row 0 finds a square and pays nine checks there. Row 1 finds a nonsquare, restores and pays nine checks at $F_{20}$. All three finish in **eleven board ticks**. Each saves once. Only rows 1 and 2 restore. [Word collisions and timely sources](formal/Return/PublicWordPolicy.lean) · [Controller and checked receipts](formal/Return/PublicPolicyCloseout.lean)

## Where the inputs came from

The tail pairs $(k,y)$ in the table give integer inputs by $(sy+k)^2-Ny^2=9$. For the first row start from 5,589,199 with $(k,y)=(2000323,13453520)$. Write $s=2364+36y z$. The continuation gives $Q_{22}=2025+414510056z$. Substituting $z=t(90+414510056t)$ makes this $(45+414510056t)^2$. This supplies a later square to try. Its first symmetry and all the other possible sources still need checking. [Integer parameters](word_probe.py) · [Original handoff pair](DEADLINE.md)

For an additional tail with $y\mid k^2-9$, require $2sk+(k^2-9)/y\equiv0\pmod y$ so its input is integral. Combine compatible residue classes for $t$. Impose the low-word collision on the first two rows by extending a solution of $N_0\equiv N_1\pmod{2^b}$ one bit at a time to $b=256$. Division by the common odd $Q=9$ preserves that equality of residues in $Q'=(N-(s-5)^2)/9$. The resulting parameter and all sixteen tails are provided in full. The replay checks every division and rediscovers each first square from $F_1$. The kernel proves that the bounded forward prefix reaches the ordinary handoff. [Witness data](formal/Return/WordProbeWitness.lean) · [Prefix theorem](formal/Return/Walk.lean)

## What remains open at 64 bits

Can a **single** public handoff and allowance force two aligned 64-bit reads to select a source after the probe? This remains open. An adversary needs one handoff on which every candidate address has a word value with incompatible timely source sets. Each handoff above still admits its own winning address. The replay counts preprocessing on these promises. A general bound on that work remains open.

There is an arithmetic way to screen candidate handoffs. For odd inputs $s^2<D\le s^2+2s$, and $D=P'^2+Q Q'$. If $Q\,2^w\ge 2s$, two distinct inputs with equal low words would have radicands differing by at least $Q\,2^w$ inside an interval of diameter at most $2s-1$. The low word then identifies the entire input, even when $Q'$ occupies several words. With free arithmetic, an informed route can be computed from it. A search for the stronger witness can discard all such handoffs. [Theorem `lowWord_identifies`](formal/Return/WordProbe.lean)

From the project root, run

```sh
python3 public_word_policy.py --f6
python3 public_word_policy.py
python3 replay_word_address_review.py
python3 word_probe.py
python3 word_probe.py --width 2 --address 130
python3 word_probe.py --address 4 --row 0
(cd formal && lake build && lake env lean Audit.lean && lake env leanchecker -v Return)
python3 word_probe.py --lean
```

The full public-policy replay includes both deadline comparisons, the three address searches and the bit-2 controller. The address-27 replay reconstructs its parameter, checks the whole address range and verifies the fixed triple across promises. The `--lean` comparison checks all sixteen original inputs, fresh coefficients and timely source sets against Python. The row command prints the full input and register, each eligible source and each timely divisor. The address command names every immediate-turn row that collides with row 0 at that address.
