# Busy Beaver bounds from Laver tables · [中文版](README.zh-CN.md)

**$q(a,b)$ is the first order at which row $a$ of the ordinary Laver tables has least positive period $2^b$.** The table of order $n$ has $2^n$ elements and rows numbered $1,\ldots,2^n$. Write $\pi_n(a)$ for the least positive period of row $a$. Whenever the indicated minimum exists, define

$$
q(a,b)=\min\{n\ge0\mid 1\le a\le2^n,\ \pi_n(a)=2^b\},\qquad q(b)=q(1,b).
$$

**How to read a critical point as a table order.** Fix an I3 embedding $j$. Put $J_1=j$ and $J_{a+1}=J_a(j)$, using Laver application between embeddings. Enumerate the generated critical points in increasing order as $\gamma_0,\gamma_1,\ldots$. For $b\ge1$, suppose $J_a(\gamma_{b-1})=\gamma_r$. If row $a$ is present at order $r+1$, that is, $a\le2^{r+1}$, the finite quotient theorem puts the first nonzero in column $2^{b-1}$ of that row at order $r+1$. Thus $q(a,b)=r+1$. All thresholds below satisfy this row condition, so

$$
J_a(\gamma_{b-1})=\gamma_{q(a,b)-1},\qquad
j(\gamma_{b-1})=\gamma_{q(b)-1}.
$$

For example, $J_{17}(\gamma_4)$ has index $q(17,5)-1$ and $J_6(\gamma_2)$ has index $q(6,3)-1$. The indices of $J_{11}(\kappa_3)$ and $J_{13}(\gamma_{16})$ in the original comparisons are $q(11,5)-1$ and $q(13,17)-1$, respectively, since $\kappa_3=\gamma_4$. [Finite-table definition and conversion lemma](../period-thresholds/row-17/RowPeriodThreshold.lean) · [Reading a threshold from a critical point](../period-thresholds/row-17/proof.md#reading-a-threshold-from-a-critical-point)

$BB(s,k)$ counts the greatest number of steps taken by a halting $s$-state, $k$-symbol machine on a blank tape. For two symbols we write $BB(s)$.

| States | Symbols | First period detected | Exact number of ones at halt | Construction |
|---:|---:|---|---:|---|
| 26 | 2 | Period 32 in row 17, $q(17,5)$ | $3\cdot2^{q(17,5)-1}-32$ | [Proof](row17-26x2/proof.md) · [Transitions](row17-26x2/transitions.txt) · [Verifier](row17-26x2/verify.py) |
| 25 | 2 | Period 8 in row 6, $q(6,3)$ | $2^{q(6,3)}+2$ | [Proof](row6-25x2/proof.md) · [Transitions](row6-25x2/transitions.txt) · [Verifier](row6-25x2/verify.py) |
| 15 | 3 | Period 32 in row 1, $q(5)$ | $2^{q(5)+1}-8$ | [Proof](q5-15x3/proof.md) · [Transitions](q5-15x3/transitions.txt) · [Verifier](q5-15x3/verify.py) |
| 10 | 4 | Period 32 in row 1, $q(5)$ | $2^{q(5)-1}+5$ | [Proof](q5-10x4/proof.md) · [Transitions](q5-10x4/transitions.txt) · [Verifier](q5-10x4/verify.py) |

Each machine halts exactly when its threshold exists. Finite-table arithmetic and the tape invariants prove this equivalence and each exact output in ZFC. I3 ensures that all these thresholds exist. A step adds at most one 1, so the number of steps is at least the number of ones left at halt. Counting repeated subcomputations in the successful trial gives stronger step bounds. [Runtime estimates for all four machines](runtime.md)

## How large are the thresholds under I3?

**26 states, two symbols.** The machine gives $BB(26)>q(17,5)$. The row-17 paper proves the following bounds on its halting threshold.

$$
q(q(q(16)))<q(9,257)<q(17,4)<q(17,5)<q(q(q(257))).
$$

Adding one to critical-point indices 15 and 256 gives the innermost inputs 16 and **257**. The endpoint index $q(17,5)-1$ also lies strictly inside the interval, since it is at least $q(17,4)$. The Lean theorem for row 17 covers the weaker lower comparison $q(q(q(5)))<q(17,4)$. [Full paper proof](../period-thresholds/row-17/proof.md) · [Lean theorem](../period-thresholds/row-17/Row17.lean#L251)

**25 states, two symbols.** Set $C=\varepsilon_{\lim(\mathrm{BMS})+1}$ and take $F$ with the fundamental sequences in the Atlas BMS tower proof. Converting the endpoint comparisons to table orders gives

$$
BB(25)>q(6,3)>q(11,5)>q(13,17)>F_C(6)+1.
$$

The BMS estimate gives $q(13,17)-1>F_C(6)$. Converting this critical-point index to a table order accounts for the added one on the right. [Dougherty, printed p. 24](https://arxiv.org/pdf/math/9205202#page=24) · [Endpoint comparison](../laver_table_lower_bounds/lower_endpoints/endpoints.md) · [BMS tower bound](../laver_table_lower_bounds/lower_endpoints/bms.md)

**15 states, three symbols and 10 states, four symbols.** Both machines detect $q(5)$, so $BB(15,3)>q(5)$ and $BB(10,4)>q(5)$. Under I3, $q(5)>q(13,17)$, so both exceed the same $F_C(6)$. Assuming only that $q(5)$ exists, the Atlas also gives the Lean-checked bound $q(5)>F_{\lim(\mathrm{BMS})+\omega+1}(3)$. [Endpoint chain under I3](../endpoints/README.md) · [Conditional finite-table bound](../q5/README.md)

## Reading the tables and reproducing the checks

Each machine starts in state 1 on a two-way infinite tape filled with symbol 0. State 0 is the external halt. Each row gives the current working state followed by one instruction for each possible input symbol in the order $0,\ldots,k-1$. For instance, **1L7** writes 1, moves left, and enters state 7. The outputs above count cells whose final symbol is 1. The state counts are achieved construction bounds.

From this directory, run the following with Python 3.10 or later.

~~~console
python -B verify_all.py
~~~

The standard-library verifier checks all four tables in sequence. It validates every instruction, replays local copies and stack operations, and compares small products with independently generated forward Laver tables. The following checkpoints are cumulative steps from a blank tape to complete arithmetic inputs. The proofs linked above establish the invariants at arbitrary widths. [Verification entry point](verify_all.py)

| Machine | First two preparation sizes | Steps from a blank tape |
|---|---|---|
| 26 states, two symbols | $W=32,64$ | 1,757 and 17,359 |
| 25 states, two symbols | $N=12,24$ | 352 and 2,929 |
| 15 states, three symbols | $N=12,24$ | 290 and 2,553 |
| 10 states, four symbols | $N=16,32$ | 676 and 5,265 |

The earlier 27-state binary construction supplies the finite-table recursion and the proof that row 5 detects the first-row threshold used here. [27-state machine and shared arithmetic lemmas](q5-27/proof.md) · [Atlas home](../README.md)
