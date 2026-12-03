# Detecting first-row period 32 with 15 ternary states · [中文版](proof.zh-CN.md)

The blank-tape machine halts exactly when $n=q(5)$ exists. At halt it leaves $2^{n+1}-8$ copies of symbol 1 and one copy of symbol 2. [Numerical transitions](transitions.txt) · [State, color and interface certificate](certificate.json)

## The finite-table test

Use $Z(0,q)=q-1$. For $p>0,\ q\ge2$, return zero if $q-1$ is a power of two, and otherwise evaluate $Z(Z(p,q+1),p)$. Let $C(q)$ be the least power of two at least $q-1$. At sufficiently large power-of-two width $W$, the result is $Z(p,q)=W-((W-p)\star_W(C(q)+1-q))<p$, with $W$ the positive representative of zero. Induction on $(p,C(q)+1-q)$ proves the formula and termination. [Shared arithmetic lemma, §2](../q5-27/proof.md)

For $K=4,8,\ldots$ take $N=3K$ and test $x=Z(N-5,N-7)$. The first root returns zero. For $K\ge8$, put $z=5\star_{2K}8$ in positive representatives. The row lift gives $x=3K-z$ for $z\le K$ and $x=2K-z$ for $z>K$. Thus $x=0$ exactly when row 5, column 8 is zero. This entry vanishes at the same orders as row 1, column 16. The first nonzero projects to zero at the previous order, forcing $z=K$ and $x=2K=2^n$. [Equivalence of the two cells and proof of the lift, §§1–3](../q5-27/proof.md)

## Tape arithmetic

Encode an active $p$ by $p$ ones and a pending $q$ by $q-1$ twos. A 1 between pending runs acts as their separator. Symbol 0 is blank. A copy has source length $s$, middle length $L$, existing right length $u$, and $e=0$ or 1 depending on whether one bit has been prewritten. After $i$ source cells have moved the tape is

$$
1^{i+e}\,0\,1^{s-i}\,2^{L+1}\,S_i\,2^{u+i}\,\mathcal T .
$$

$S_0$ is the old right boundary, either 0 or 1, and $S_i=1$ for $i>0$. On each pass the rightmost source cell becomes 2, the middle temporarily becomes ones, the old boundary becomes 2 and the cell to its left becomes the new separator 1. The return scan restores the middle, crosses the fixed blank, appends one cell on the left, and returns to the cut. This increases $i$ by one while preserving the suffix $\mathcal T$. The seeded entry performs the extra left half-pass first. At exhaustion the three output lengths are $(s+e,L+1,s+u)$. State 9 at the fixed blank dispatches the following three four-cell windows. Offsets start at zero and every path stays in the window. [Instruction checks](verify.py)

| Use | Entry | Exit | State | Head offset | Steps |
|---|---|---|---:|---:|---:|
| Split | 0212 | 1112 | 9 | 2 | 2 |
| Join | 0221 | 1122 | 1 | 2 | 8 |
| Arithmetic scan | 0222 | 2222 | 13 | 0 | 12 |

After $t\ge1$ pending bits have been counted, the tape reads $G\,M^{h(t)-1}B^{t-h(t)+1}$ with $(G,M,B)=(2,0,1)$ and $h(t)=2^{1+\lfloor\log_2t\rfloor}-t$. On the next bit the machine scans left across background cells $B$. If it reaches $M$, the rightmost $M$ and the new cell both become $B$, decrementing $h$. If it reaches $G$, all old background cells become $M$ and the new one becomes $B$, resetting $h$ to $t+1$. The first bit gives $GB$. Thus the last bit's left neighbor is $G$ or $M$ exactly at powers of two.

At a true stack separator the power-of-two branch clears the operand and active block, then promotes the $q'-1$ cells of the next operand to implement $Z(0,q')$. Empty runs can be popped successively. The other branch restores the pending cells and enters a seeded copy with $s=p-1,L=q-1,u=0,e=1$. Its output encodes $(p,q+1,p,\ldots)$, implementing the recursive branch. Here $q-1\ge3$, giving the arithmetic return window above.

## Blank start and output

A general round copies with $s=w,L=1,u=e=0$ and joins the runs to get $V=2w+4$ cells. A second copy with empty middle splits into source $V+3$ and middle $V-1$. The third copy gives

$$
(p,q,D)=(N-5,N-7,N-5),\qquad N=2w+12,
$$

where $D$ counts spare cells at the bottom of the stack. The first round has $w=0$. Five steps from blank leave four ones at $-1,0,1,2$ with state 1 at cell 3, already at the second copy for $V=4$. A zero root pops the spare and uses its last bit to begin the next round, so $w'=D-1$ and $N'=2N$. Inner operands end at true separators. Only a positive root scans past the spare and writes the final 1 on the blank to its right.

On success $x=2K,\ D=3K-5$ and $2K\le D<4K$, so $h(D)=4K-D=K+5$. There are $x$ active ones, $D-h(D)+1$ background ones and the one written on the last step. Their sum is $4K-8=2^{n+1}-8$. The guard is the sole remaining 2.

The cumulative blank-tape checkpoints at $N=12,24,48$ are steps 290, 2,553 and 14,552. A forward table supplies 564 reference products and 96 deeper stacks. An independently initialized trial at $w=3$ halts after 116,478 steps with 20 ones and one two. [Verifier](verify.py) · [BMS bound](../README.md)
