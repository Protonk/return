# One bit after any binary prefix

Give Dido any leading-one binary prefix, the integer square root $s$, the form index, the square ordinal, and $(P,Q)$. There are two completions of that prefix on which she sees exactly the same first square. One returns 1 and the other a proper divisor. A single bit committed at $F_1$ decides which, and every correct deterministic sender must distinguish the two completions. [Prefix handoff theorem](formal/Return/PrefixGame.lean#L73)

## A return in one check

Let $s=\lfloor\sqrt D\rfloor$. At a valid square $Q=r^2$ with $P\le s$ and $P\equiv s\pmod r$, the adjustment $(s-P)\bmod r$ vanishes. The invariant gives $r\mid D-s^2$. When $g=(D-s^2)/r>0$, the inverse root is $(r,s,g)$. If $g\mid 2s$, the next middle coefficient is $(2s/g)g-s=s$. Lean also proves that the extracted divisor, $g$ for odd $g$ and $g/2$ for even $g$, passes the evaluator’s divisibility check against the original $N$. [Inverse root](formal/Return/Walk.lean#L167) · [Checked first return](formal/Return/ImmediateReturn.lean#L40)

Take $u=25+84k$, $s=4u$, for any $k\ge0$. The two inputs below are odd composites with $D=N$ and integer square root $s$. Seven divides $N_0$, and $N_1=u(16u+3)$. [Factorizations](formal/Return/PrefixFamily.lean#L59) · [Initialization branch](formal/Return/PrefixFamily.lean#L31) · [Integer square root](formal/Return/PrefixFamily.lean#L48)

| Private input | $Q_1$ | $Q_2$ | First square | Reverse start | Check one |
| --- | ---: | ---: | --- | --- | --- |
| $N_0=s^2+3$ | $3$ | $(4s-1)/3$ | $F_4$, $(s-3,9)$ | $(3,s,1)$ | 1. Skip. |
| $N_1=s^2+3u$ | $3u$ | $4u+1$ | $F_4$, $(s-3,9)$ | $(3,s,u)$ | $u$. Turn. |

The forward recurrence gives all four forms. Only $F_2$ is tested before $F_4$. Its coefficient is 5 modulo 8 on both walks, which rules out a square. At $F_4$ the sender’s bit $[Q_1=3]$ means “skip” when set. An identical message would leave the decoder with identical arguments and opposite obligations. At $u=109$, the replay shows $(433,9)$ on 190,099 and 190,423 and returns 1 and 109 respectively. [Four arrivals](formal/Return/PrefixFamily.lean#L146) · [Second coefficients](formal/Return/PrefixFamily.lean#L157) · [First exact snapshot](formal/Return/PrefixFamily.lean#L220) · [Reverse returns](formal/Return/PrefixFamily.lean#L227) · [One-bit minimum](formal/Return/PrefixFamily.lean#L312)

The handoff hides $N$, $\widehat Q$, and the queue. Revealing $N$ gives the returned divisor immediately as $\gcd(s,N)$. The ordinary queue keys also distinguish the histories. Dido sees the single key 3 on the first and an empty queue on the second. The lower bound for information from one particular residue when keys are exposed remains open. [Public-input control](formal/Return/PrefixFamily.lean#L249) · [Exact queue keys](formal/Return/PrefixFamily.lean#L261)

## A prefix-extension move

Let the played prefix have length $h$ and value $a$. Put $W=2^{h+24}$, $L=aW$, and $x=\lfloor\sqrt L\rfloor$. Choose the first $s=100+336k$ strictly above $x$. Then $x<s\le x+336$ and $s^2>L$. Since $a<2^h$, we have $x<4096\cdot2^h$. The larger input satisfies $N_1\le s^2+s\le L+673x+113232<L+W$. Both completions therefore have the prescribed leading digits and exactly $h+24$ further bits. For the prefix **101**, the construction gives $k=77$ and the pair 674,544,787 and 674,564,263. [Constructive bounds](formal/Return/PrefixGame.lean#L33) · [Digit extraction](formal/Return/PrefixGame.lean#L18) · [Python replay](replay.py#L213)

The player chooses the completion with the desired verdict and hands back its full binary word. After any further legal extension, the same move is available again. Alternating the desired verdicts forces arbitrarily long finite prefixes of each kind along the digit stream. Each move completes a partially specified input. Forcing a continuation of an already fixed walk is a separate arithmetic question. In assignment terms, the played bits admit two completions with identical public observations and opposite required answers. [One repeatable move](formal/Return/PrefixGame.lean#L98)

At $F_{14}$ on 48,297 and 65,255, the first square is $(236,121)$ with an empty queue. Turning now or waiting for the next square costs 4 or 18 ticks on the first input and 8 or 7 on the second. Both immediate turns give a proper divisor. Saving $F_{14}$ and testing $F_{16}$ meets a seven-tick deadline on both inputs with zero departure bits. Reading the public square root at handoff meets the same deadline with zero saves. The eleven-tick family forces opposite first paid moves after every prescribed prefix. [Both seven-tick policies](DEADLINE.md#seven-ticks-and-time-to-look) · [Prefix deadline](PREFIX-DEADLINE.md)
