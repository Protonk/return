# Which word of the paid observation buys a route?

**Sixteen odd composites reach the same ordinary first square. With two-bit words, exactly two reads of the fresh coefficient are necessary and sufficient to choose a source by eleven ticks. With 64-bit words, one read at address 4 suffices.** The lowest four machine words agree on two inputs that require opposite moves. On the earlier 23-bit pair only address 0 can help. No globally fixed 64-bit address works on both handoffs, even if each handoff gets its own decoder. The public square root tells the selector which address to use. [Checked observations and selectors](formal/Return/WordProbeWitness.lean)

| Promise at the restored handoff | Width | What one read can settle |
|---|---:|---|
| Sixteen 3,355-bit inputs | 2 | Each of the 839 occupied addresses confuses the late turn with an immediate turn. Reading addresses 1 and 130 settles the choice. |
| Same inputs, same deadline | 64 | Addresses 0 through 3 each fail. Each address from 4 through 26 can distinguish the late turn. |
| 5,592,907 and 5,589,199 | 64 | The fresh coefficients are 3,114 and 2,702. Address 0 settles the choice. All higher words are zero. |

## What the selector receives

Start at the ordinary first eligible square. The program can preprocess the promise, the deadline and the full public handoff without charge. It saves the handoff, pays for one legal forward advance and restores the handoff, its only saved cursor. Write $s=\lfloor\sqrt D\rfloor$ and $(P,Q)$ for the saved public query. The next middle coefficient $P'=\lfloor(s+P)/Q\rfloor Q-P$ is already determined. The selector gets the entire next public view with $Q'$ masked, and may query its register at an aligned address $j$ to obtain $\lfloor Q'/2^{wj}\rfloor\bmod 2^w$. Address zero is the low word. Out-of-range addresses return zero. All sixteen registers have the same 1,678-bit length. [Public view and paid transition](formal/Return/Serial.lean) · [Observation certificate](formal/Return/WordProbeWitness.lean)

The selector commits to a forward distance $d$ before route execution. A distance wins if the walker can advance there from the saved point and its first reverse symmetry returns a checked proper divisor within the allowance $T$. All such distances count. The paid observation adds one board tick, one save and one restore outside $T$. Computation on permitted observations, including a lookup table shared by the promise, is free. The selector gets no private history, hidden register, per-input advice or second board transition. [Source enumeration, execution and completeness for checkpoint schedules](formal/Return/WordProbe.lean)

For a common public view let $W_i$ be input $i$'s set of winning distances. One read suffices exactly when there is an address $j$ such that, for each word value obtained there, **all inputs returning that value have a winning distance in common**. The decoder chooses such a distance. A lower bound can therefore allow arbitrary preprocessing and arbitrary arithmetic on the word. Distinguishing two complete registers is insufficient evidence for a two-read price. [Theorem `oneRead_iff`](formal/Return/WordProbe.lean)

## The two decisions

On all sixteen inputs the handoff is $F_{20}$, with the same leading ten bits (value 620), square root, cutoff, ordinal 1, query $(s-7,9)$, root 3 and two empty records. After the advance, $F_{21}$ has middle coefficient $s-5$, ordinal 2, no square, queue $[(9,8)]$ and literal list $[9]$. The only differing field is $Q'$. The complete timely sets are $W_0=\{2\}$ and $W_1=\cdots=W_{15}=\{0\}$. At row 0, reversing at $F_{20}$ takes twelve checks. Two advances and nine checks return a proper divisor at $F_{22}$. At row 1 the immediate reversal succeeds in nine checks. [Inputs, both views and all winning distances](formal/Return/WordProbeWitness.lean) · [Independent source replay](word_probe.py)

- At two bits, row 0 reads 3 at address 1, as do rows 1, 6 and 13. It reads 0 at address 130, as do rows 2, 9, 10 and 14. Only row 0 reads both values. Choose distance 2 on $(3,0)$ and distance 0 otherwise. Lean checks a conflicting row at **every** occupied single address, and deals separately with arbitrarily high addresses.
- At 64 bits, rows 0 and 1 share the low 256 bits. In increasing address order the four words in hexadecimal are `23a0799d8b1c9e8e`, `ce42b75d8efe4b35`, `fdd73101822de6b7` and `e1d3d3bac17ddbcb`. Address 4 reads `63046e05567035c4` on row 0 and `15672e2b679b2f58` on row 1. The first value occurs only on row 0. This machine word contains bits 256 through 319, including the two-bit digit at address 130. Even reading the four low words together leaves the decision open.
- Across both handoffs, any globally fixed address fails. Address 0 loses on large rows 0 and 1. At any positive address, the two small inputs both read zero and require opposite routes. A selector seeing $s=2364$ reads address 0 and advances twice exactly on 2,702. At the large handoff it reads address 4 and uses the comparison above. [Kernel proofs of the lower bounds and attaining selectors](formal/Return/WordProbeWitness.lean)

## Where the inputs came from

The tail pairs $(k,y)$ in the table give integer inputs by $(sy+k)^2-Ny^2=9$. For the first row start from 5,589,199 with $(k,y)=(2000323,13453520)$. Write $s=2364+36y z$. The continuation gives $Q_{22}=2025+414510056z$. Substituting $z=t(90+414510056t)$ makes this $(45+414510056t)^2$. This supplies a later square to try. Its first symmetry and all the other possible sources still need checking. [Integer parameters](word_probe.py) · [Original handoff pair](DEADLINE.md)

For an additional tail with $y\mid k^2-9$, require $2sk+(k^2-9)/y\equiv0\pmod y$ so its input is integral. Combine compatible residue classes for $t$. Impose the low-word collision on the first two rows by extending a solution of $N_0\equiv N_1\pmod{2^b}$ one bit at a time to $b=256$. Division by the common odd $Q=9$ preserves that equality of residues in $Q'=(N-(s-5)^2)/9$. The resulting parameter and all sixteen tails are provided in full. The replay checks every division and rediscovers each first square from $F_1$. The kernel proves that the bounded forward prefix reaches the ordinary handoff. [Witness data](formal/Return/WordProbeWitness.lean) · [Prefix theorem](formal/Return/Walk.lean)

## What remains open at 64 bits

Can a **single** public handoff and allowance force two random-access machine-word reads? An adversary needs one handoff on which every candidate address has a word value with incompatible timely source sets. Using different handoffs to defeat different addresses leaves the public-address selector above available. Counting reads also leaves the price of constructing a decoder and processing its words open.

There is an arithmetic way to screen candidate handoffs. For odd inputs $s^2<D\le s^2+2s$, and $D=P'^2+Q Q'$. If $Q\,2^w\ge 2s$, two distinct inputs with equal low words would have radicands differing by at least $Q\,2^w$ inside an interval of diameter at most $2s-1$. The low word then identifies the entire input, even when $Q'$ occupies several words. With free arithmetic, an informed route can be computed from it. A search for the stronger witness can discard all such handoffs. [Theorem `lowWord_identifies`](formal/Return/WordProbe.lean)

From the project root, run

```sh
python3 word_probe.py
python3 word_probe.py --width 2 --address 130
python3 word_probe.py --address 4 --row 0
(cd formal && lake build && lake env lean Audit.lean && lake env leanchecker -v Return)
python3 word_probe.py --lean
```

The Lean comparison checks full inputs, fresh coefficients and timely source sets against the Python replay. The row command prints the full input and register, each eligible source and each timely divisor. The address command names every immediate-turn row that collides with row 0 at that address.
