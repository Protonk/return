> **When a square appears, what is the least that must have survived from the outward walk for Dido to know it is worth turning back?**

**One bit after the first form is necessary and sufficient** on the private inputs 259 and 403. Dido receives only that message and $(P,Q)$ at the driver’s choice of the first or second square. Save the residue of $P_1$ modulo 3 and turn when the queried residue differs. Every correct sender must distinguish the two histories because reversing at the same public $(14,9)$ returns 7 at 259 and 1 at 403. [Handoff.oneBitHandoff](formal/Return/Handoff.lean#L53) · [The four square returns](formal/Return/Handoff.lean#L73)

**One historical bit can still be necessary after any prescribed binary prefix.** Two odd composite completions share the integer square root, form index, square ordinal, and public square. On the first reverse check one completion returns 1 and the other gives a proper divisor. The bit $[Q_1=3]$ decides between them. [Prefix-extension game](PREFIX-EXTENSION.md) · [Parametric handoff theorem](formal/Return/PrefixGame.lean#L73)

**After every prescribed binary prefix, one departure bit buys exactly one tick even when Dido knows turning will work.** Two completions append $3h+360$ bits to an $h$-bit word and reach the same public first square. With eleven ticks for the walker to return a checked proper divisor, $[Q_1>s]$ tells Dido whether to turn now or advance twice. The first reverse check and initialization share one paid move. Twelve ticks suffice with zero bits. One extra tick is also the universal ceiling on the cost of discarding advice under this clock. [Prefix deadline and ceiling](PREFIX-DEADLINE.md) · [Original pair and seven-tick control](DEADLINE.md)

**At 13,207, a 32-tick deadline forces the walker to pass a square that returns 47 and take a later square returning the same divisor.** Finding the winning route costs the shared scan 48 simulated calls. Given its source, checking it costs 32, and execution takes 32 board ticks. An exact multiplier carried through composition and reduction recovers the number of checks to first symmetry. Across 3,798 ordinary composites the tested composition planner used more work in aggregate at each of six allowances. [Route selection, certificate and census](ROUTE-SELECTION.md)

**On sixteen inputs sharing the first handoff, choosing an eleven-tick route takes exactly two reads when the fresh register is divided into two-bit words.** At 64 bits the lowest four words still agree on two inputs requiring opposite moves, but reading word 4 settles every row. The smaller eleven-tick pair requires word 0. On a different pair at $F_6$, a fixed source costs 52 ticks, a paid probe costs 28, and the ordinary queue turns at its first miss in time to finish in 27. [Three prices at the same handoff and the choice of address](WORD-PROBES.md#three-prices-at-f6)

**The root-15 handoff costs two fixed-width bits on the three named histories and one bit under the odd composite promise.** The low two bits of $Q_1$ give three attainable messages on the original three histories. Exactly two odd composites support both specified queries through the ordinary exact walk’s first stop. Their $Q_1$ parities tell Dido where to turn, and the same query forces opposite answers. At an individual queue entry, one sign per distinct prime divisor of its key preserves the first match throughout the ordinary walk on odd squarefree inputs. [Both handoff prices and the four divisor rows](TWO-BITS.md) · [First-match theorem](formal/Return/FirstMatch.lean#L60)

At 259, Shanks’s square form factorization algorithm encounters the coefficient 9 twice. The simpler of two published observers passes up both squares and still factors 259, five steps later. [The arithmetic, observation rules, and replay](FIRST-SQUARE.md)

At every odd prime queue key, one bit records which half contains the departure residue. Comparing that bit at a square recovers the exact residue match. At the composite key 15, the same comparison skips a square that returns 103. [Prime-key proof and the walk at 25,853](FIRST-SQUARE.md#one-bit-per-residue-at-a-prime-key)

Let each receiver resume after a unit return at 25,853. The exact queue, trying every square, and keeping the upper-half bit take 57, 75, and 112 ticks respectively to find 103. [The checkpoint game and its costs](TWO-BITS.md#resume-after-a-unit-return)

SQUFOF walks the continued fraction of a square root using small integer coefficients. At a square it can take an inverse square root of the form and walk to a symmetry point. There, two consecutive middle coefficients agree and an end coefficient supplies a divisor. Short recurrences and modest working storage make this attractive for splitting small cofactors inside a larger factorization. [Shanks, pp. 2, 9–10](https://homes.cerias.purdue.edu/~ssw/shanks.pdf#page=9) · [Gower and Wagstaff, introduction](https://homes.cerias.purdue.edu/~ssw/squfof.pdf#page=1)

The offline reading room opens the papers at the reverse walk, queue deletion, composition, and reduction. Its worked examples recover the class number in Lenstra’s HP-67 calculation and count the simulated transitions used to choose an eleven-tick route. [Reading room](reading-room/README.md) · [Calculations and replay](reading-room/READING-NOTE.md)

## Reproduce the first investigation

Run from the repository root with Python 3.8 or later and the pinned Lean 4.33.1 toolchain.

```sh
python3 replay.py
cd formal
lake build
lake env lean Audit.lean
lake env leanchecker -v Return
```

The Python replay includes the three returns on the 372-bit deadline completions of **101**. The standalone Lean and `Std` package proves the root-15 games, both prefix theorems, and the deadline bounds for adaptive schedules. The audit prints principal statements and their axiom dependencies, beginning with the one-bit handoff. The checker replays the compiled modules in the kernel. [Audit.lean](formal/Audit.lean)

With SymPy installed, run `python3 deadline_family_certificate.py 101` from the root to check the supplied polynomial certificate and print both inputs. Replace `101` with any binary word beginning in 1. The committed Lean witnesses can be regenerated with `python3 deadline_witnesses.py`. [Supplied checker](deadline_family_certificate.py) · [Witness generator](deadline_witnesses.py)

## Research program

1. **Find a procedure.** Begin with SQUFOF. Learn it well enough to execute it, recognize a good example, and explain why a practitioner would choose it.
2. **Locate the decision that needs coordination.** Find a point where the arithmetic has produced enough information to continue *somehow*, but the person taking the next step needs to know something about how they got there. Identify the decision, who has the information, and when it can be lost.
3. **Give the success and failure a Banach–Mazur shape.** Specify what the players can extend, which observations they can call, and what constitutes a win. Ask what can be forced after any legal prefix. Count how long the decisive continuation takes.
4. **Follow the descent to crossed wires.** Find two legal histories that a proposed machine merges. Give it the same available continuation and exhibit the different answers it owes.
5. **Walk back up to a finite memory bound.** Count the histories that must remain distinguishable. Build a machine that attains the count where possible. Say exactly what it can read again and what it would have to recompute.
6. **Underpants gnomes.** Get lucky. Look for the additional mathematical fact that would let a result continue beyond a finite game, as happened in *There and Back Again*. Leave room for this step to fail.
7. **Return to satisfiability.** Express the surviving problem in terms of information: which assignments remain possible, what a witness settles, and which observations distinguish continuations. Bring that formulation into contact with existing work on satisfiability.
8. **Give Dido a landscape of methods.** Let her distinguish the cost of performing a procedure, the cost of finding a promising continuation, and the cost of checking what someone else hands her. Look for cases where those prices favor different methods.
9. **Laugh uproariously** if two hundred dollars of directed compute teaches us more than an undirected assault on $P$ versus $NP$. The bitter lesson can step outside for a smoke.

The sibling source notes pin the local passages used by this project. [AGENTS.md](AGENTS.md)
