# Detecting first-row period 32 with 10 four-symbol states · [中文版](proof.zh-CN.md)

Put $n=q(5)$. This machine halts on a blank tape exactly when $n$ exists. It then leaves precisely $2^{n-1}+5$ copies of the physical symbol 1. [Numerical transitions](transitions.txt) · [State roles and color permutation](roles.json)

## The cell being computed

Use $Z(0,q)=q-1$. For $p>0$ return zero when $q-1$ is a power of two. Otherwise compute $Z(Z(p,q+1),p)$. If $C(q)$ is the least power of two at least $q-1$, the result at sufficiently large width $W$ is

$$
Z(p,q)=W-((W-p)\star_W(C(q)+1-q)).
$$

Here $W$ is the positive representative of zero. In the induction on $(p,C(q)+1-q)$ the inner call decreases the second coordinate, returns a value smaller than $p$, and allows the outer call at a smaller first coordinate. The row recurrence gives the formula and the induction also proves termination. [Full arithmetic induction](../q5-27/proof.md)

This machine tries $N=16,32,64,\ldots$ with root $Z(N-5,N-7)$. At $N=16$ the pending length is 8, so it returns zero. At every subsequent width $C(N-7)=N$ and the result is $N-(5\star_N8)$. Row 5, column 8 vanishes at exactly the same orders as row 1, column 16. The latter is first nonzero at $q(5)$. Projection to width $N/2$ forces that first nonzero to be $N/2$, giving the active result $x=N/2$. [Why row 5 detects row 1, §1](../q5-27/proof.md)

## A copier with three exits

In this proof the tape colors are logical. Logical 3 is an active bit, 1 a pending bit, 2 a separator and 0 blank. The physical transition table exchanges logical colors 1 and 3, so each active bit is a literal 1 in the delivered machine. The state numbers are physical throughout.

For source length $s$, middle length $L$, existing right length $u$ and optional prewritten bit $e$, the output is

$$
3^{s+e}\,0\,1^{L+1}\,2\,1^{s+u}.
$$

After $i$ passes the left copy has $i+e$ cells, the source $s-i$, the middle $L+1$ and the right copy $u+i$. State 6 takes the rightmost source cell, 4 scans across the middle, 5 moves the right boundary, and 1 restores the middle and moves left through the source. State 7 appends on the left, then 4 and 2 return to the cut and 6 takes the next cell. The moving boundaries shift left one cell, increasing the right copy by one and preserving the suffix. For $e=1$ the seeded entry first executes the left half-pass. When state 6 reads the fixed blank the following complete paths inspect only the four indicated cells. [Logical edges and complete local paths](verify.py)

| Use | Entry window | Steps | Exit window | State and head offset |
|---|---|---:|---|---|
| Join, then seed the next copy | 0112 | 6 | 1111 | State 3 at 0 |
| Split at offset 2, then seed | 0121 | 4 | 1101 | State 3 at 0 |
| Begin arithmetic | 0111 | 5 | 1111 | State 5 at 1 |

The arithmetic stack stores positive $p$ in $p$ active bits and a pending $q$ in $q-1$ pending bits. Once state 5 has read $t\ge1$ bits, the prefix is $G\,M^{h(t)-1}B^{t-h(t)+1}$ with $(G,M,B)=(1,3,2)$ and $h(t)=2^{1+\lfloor\log_2t\rfloor}-t$. On a new bit state 8 seeks left across the background. If it finds $M$, the rightmost marker and new cell become $B$, decreasing $h$ by one. At $G$, state 9 turns the old background into $M$ and the new cell into $B$, resetting $h$ to $t+1$. The lone guard initializes this invariant. The final background cell has left neighbor $M$ or $G$ exactly when $t$ is a power of two.

At a genuine separator, states 1 and 10 inspect the count. At a power of two, 10 erases to the left, writing 2, and 6 clears those separators and promotes the next pending operand, implementing $Z(0,q')=q'-1$ including empty runs. Otherwise 7 restores the pending bits and starts a seeded copy with $s=p-1,L=q-1,u=0,e=1$. The three runs now encode $(p,q+1,p)$ before the unchanged suffix. Here $q-1\ge3$, so the third return window applies.

## Starting, doubling and counting the output

From the all-zero tape four steps give state 3 at the origin and logical colors $3,0,1$ at $-1,0,1$. The next step seeds the cut and enters state 1 at $-1$. This starts the first round with $w=1$.

1. A seeded copy with $s=w,L=1,u=0$ joins to give $V=2w+5$ cells.
2. A seeded copy with $s=V,L=u=0$ splits at offset 2, giving source $s=V+3$ and middle $L=V$.
3. A third seeded copy with $u=0$ gives $p=s+1,\ q=L+2$ and spare length $D=s$. For $N=2w+14$ these are $(N-5,N-7,N-6)$.

After a zero root, state 6 promotes the spare. State 2 writes a pending bit on the right, and the spare's last cell becomes the seed cut. Hence $w'=D-1$ and $N'=2N$. Only a positive root can scan past the spare to a blank. All inner scans end at symbol 2. In the successful round $N=2^n$ and $D=N-6$ is between $N/2$ and $N$, so $h(D)=6$. The final logical-3 cells are the $x=N/2$ active cells and $h(D)-1=5$ markers. This gives the stated count of physical ones.

The verifier checks 43 specified logical edges against the 40-entry physical table, all three local paths, 624 whole-tape copies with tails, and 130 zero plus 130 positive arithmetic results. From blank the complete roots for $N=16,32$ occur at steps 676 and 5,265. [Bounded verifier](verify.py) · [BMS bound](../README.md)
