# Detecting period 32 in row 17 with 26 binary states · [中文版](proof.zh-CN.md)

Put $P=q(17,5)$. On a blank tape this machine halts exactly when $P$ exists, leaving $3\cdot2^{P-1}-32$ ones. [Numerical transitions](transitions.txt) · [State roles and tape parameters](roles.json)

## What does a successful trial detect?

Use the positive representatives $1,\ldots,W$ for the table of width $W=2^n$, so $W$ represents zero. Row 17 is nonzero in column 16 exactly when its period exceeds 16. The period stays fixed or doubles at each lift, so the first such order is $P$. At width 32 the period is 4.

Let $C(q)$ be the least power of two at least $q-1$ for $q\ge2$. Set $Z(0,q)=q-1$. For $p>0$ use $Z(p,q)=0$ if $q-1=C(q)$ and $Z(p,q)=Z(Z(p,q+1),p)$ otherwise. For $0<p<W$ and $2\le q\le W+1$,

$$
Z(p,q)=W-((W-p)\star_W(C(q)+1-q)),\qquad 0\le Z(p,q)<p .
$$

In the lexicographic induction on $(p,C(q)+1-q)$ the inner call reduces the second coordinate. Its result is less than $p$, so the outer call reduces the first. The finite-table identity $a\star(b+1)=(a\star b)\star(a+1)$ gives the formula and the induction gives termination. [Full arithmetic induction](../q5-27/proof.md)

The trials use $p=W-17,\ q=W-15$. At width 32 the operand has $q-1=16$ and returns zero. At every width from 64 onward $C(q)=W$, hence $x=W-(17\star_W16)$. The first nonzero entry projects to zero at the preceding width, so its positive representative is exactly $W/2$. The successful trial has $W=2^P$ and $x=W/2$.

## Copying a block, evaluating the stack, and starting on a blank tape

Write the active value as a run of $p$ ones followed by pending operands in runs separated by zeros. For a copy with source length $s$, middle length $L$ and existing right length $u$, after $i$ source bits have moved the left copy has length $i+e$, the unprocessed source $s-i$, the middle $L$, and the right copy $u+i$. Here $e=1$ starts with one extra bit in the left copy and $e=0$ starts with none. State 23 fills the cut, 3 takes a bit, 21 temporarily clears the middle, 13 creates the new right boundary and 9 restores the middle. States 5, 7 and 19 append on the left and return. Each pass removes one source bit and preserves the entire trailing stack. The last pass increases the middle by one, so the output lengths are $(s+e,L+1,s+u)$. The return windows distinguish the two preparation calls ($L=1,0$) and the arithmetic call ($L\ge3$). For each six-cell window the certificate follows the physical and specified paths to the same state, head position and tape contents, before either path can read outside the window. [Local interface check](verify.py)

A zero active operand causes state 20 to erase the first bit of the next block, implementing $Z(0,q)=q-1$. With a positive operand the first cell of the pending block serves as a guard. After $t\ge1$ of its remaining $q-1$ bits have been scanned, the scanned part reads

$$
0^{h(t)-1}1^{t-h(t)+1},\qquad h(t)=2^{1+\lfloor\log_2t\rfloor}-t .
$$

States 10, 6, 12, 14 and 15 consume the rightmost available zero and extend the suffix of ones. When the zero prefix is exhausted, they turn the old cells into zeros and leave only the newest bit set. These updates give $h(t+1)=h(t)-1$ and $h(t+1)=t+1$, respectively. The suffix has length one exactly at powers of two. At a true separator, state 11 uses this to clear the active value or restore the operands and enter a seeded copy. The latter uses $s=p,L=q-1,u=0,e=1$. Its lengths $p+1,q,p$ include the boundary used by the arithmetic scanner as a guard, giving precisely $(p,q+1,p,\ldots)$. A saved singleton $p=1$ is always consumed after a zero inner result. These stack operations implement both clauses of $Z$.

The blank start produces $1^5\,0\,1$. On a general input $1^w\,0\,1$, put $W=2w+22$ and make three copies.

1. Use $s=w,L=1,u=e=0$. Joining the two separators into the runs gives $V=2w+4$ ones.
2. Use $s=V,L=u=0,e=1$. Fill the old gaps and cut at coordinate 1 relative to the left separator. The resulting lengths are $s=V+2,\ L=V+1$.
3. Copy these runs with $e=u=0$. The arithmetic input is $p=s-1=W-17,\ q=L+2=W-15$ and the spare run at the bottom of the stack has $D=s=W-16$ bits.

On a zero root result, popping the spare leaves $D-1$ bits. The machine appends six bits and the tail $01$, giving $w'=D-1+6=W-11$ and doubling the width. Every inner operand has a nonempty successor block. Only a positive root result can scan past the spare and reach the halting branch. Then $D-1=W-17$ bits have been counted, $h(D-1)=17$, and $W-33$ ones remain in the scanned region. The active block contains $W/2$ ones and there is one guard bit. The total is $3W/2-32$.

From blank, steps 1,757 and 17,359 reach the complete arithmetic inputs for widths 32 and 64. A direct forward table also checks 231 zero and 282 positive products. The row-17 paper gives the endpoint and its bounds under I3. [Bounded verifier](verify.py) · [Row-17 endpoint proof](../../period-thresholds/row-17/proof.md)
