# Working in return

Make most changes directly on `main`, building on the work already there. Use a branch for conceptual changes. Push local commits regularly to keep the GitHub remote up to date.

Keep code, experiments, notes, and commits in this repository. The sibling checkouts are frozen sources. Read the cited blobs by revision from this directory.

| Directory | Pinned commit | Passage |
| --- | --- | --- |
| `../landfall/` | `8481bb6eaf096afbd041e0477a665791c8d43159` | `AGENTS.md`, “Local materials”, and `paper/THERE-AND-BACK-AGAIN.md`, §§7.1–7.3 |
| `../BIDDER/` | `cb4cf7de0bc6dc77df219a09ed7dd1b357187aac` | `core/ACM-CHAMPERNOWNE.md`, “Origin” and “Construction”, row for $n=2$ |

```sh
git -C ../landfall show 8481bb6eaf096afbd041e0477a665791c8d43159:AGENTS.md
git -C ../landfall show 8481bb6eaf096afbd041e0477a665791c8d43159:paper/THERE-AND-BACK-AGAIN.md
git -C ../BIDDER show cb4cf7de0bc6dc77df219a09ed7dd1b357187aac:core/ACM-CHAMPERNOWNE.md
```

## What a sibling owes a result

BIDDER supplies the digits obtained by writing $2,6,10,14,18,\ldots$ in succession. In §7 of *There and Back Again*, their fractional part $\theta=0.26101418\ldots$ gives both observers the same carry tape. Enter the candidate rate $\rho=12791/49005$. The observer comparing individual carries stops at tick **49,005**. The one testing whether $n\rho-C_n$ has left the closed interval $[0,1]$ accepts equality at that tick and stops at **21,974,984,081,914,379,426,520,868,298,129,245,937,548,421** (about $2.20\times10^{43}$). Supplying one number on which both clocks could be read did the whole job. [BIDDER’s construction](https://github.com/Protonk/BIDDER/blob/cb4cf7de0bc6dc77df219a09ed7dd1b357187aac/core/ACM-CHAMPERNOWNE.md#construction) · [Landfall’s two deadlines](https://github.com/Protonk/landfall/blob/8481bb6eaf096afbd041e0477a665791c8d43159/paper/THERE-AND-BACK-AGAIN.md#73-give-each-observer-a-stopping-condition)

Landfall supplies a reporting convention here. Name the observation that makes each observer stop and read both clocks on the same input. In the SQUFOF replay that means measuring both the return at this square and the time to a divisor after skipping it. For each further borrowing, identify its revision, passage, and the calculation it makes possible. Let the arithmetic in `return` supply the names for what happens next. [Landfall’s local materials](https://github.com/Protonk/landfall/blob/8481bb6eaf096afbd041e0477a665791c8d43159/AGENTS.md#local-materials)
