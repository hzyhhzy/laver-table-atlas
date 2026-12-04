# Detecting period 8 in row 6 with 25 binary states · [中文版](proof.zh-CN.md)

Let $E=q(6,3)$. The machine halts on a blank tape exactly when $E$ exists, leaving $2^E+2$ ones. [Numerical transitions](transitions.txt)

## Arithmetic and the row-6 test

At width $W$, use $1,\ldots,W$ as the positive representatives and write $\star_W$ for the Laver product. For $q\ge2$ let $C(q)$ be the least power of two at least $q-1$. Use $Z(0,q)=q-1$. For $p>0$ the result is zero if $q-1$ is a power of two, and otherwise $Z(p,q)=Z(Z(p,q+1),p)$. The lexicographic induction on $(p,C(q)+1-q)$ gives termination and, for $0<p<W,\ 2\le q\le W+1$,

$$
Z(p,q)=W-((W-p)\star_W(C(q)+1-q)),\qquad Z(p,q)<p.
$$

The inner call decreases the column by one and returns $z<p$. If $z>0$, row $W-z$ has period a power of two at most $z$, which divides $C(p)$. Its outer column can therefore be read as $W-p+1$. For $z=0$ the identity row returns $p-1$. Left distributivity then gives the displayed product. [Arithmetic proof](../q5-27/proof.md)

Take $K=4,8,\ldots$, $N=3K$, and compute $x=Z(N-6,N-3)$. At $K=4$ the test returns zero since $q-1=8$. At width 8 row 6 has period at most two, so column 4 is also zero there and in every projection. For $K\ge8$ the formula gives $x=4K-((K+6)\star_{4K}(K+4))$. Left multiplication $f(t)=K\star_{4K}t$ has period $2K$ and

$$
f(t)=K+t,\qquad f(K+t)=3K+t\qquad(1\le t\le K).
$$

Indeed, at width $2K$, rows $K+r$ for $1\le r<K$ have period at most $K-r$, hence at most $K/2$. At width $4K$ those periods divide $K$, so successive applications of the row recursion give the first block. Row $2K$ starts with $2K+1,\ldots,4K$ by the same period argument. This yields $f(K+1)=3K+1$, and the periods of rows $3K+r$ divide $K$, giving the second block. The first zero is $f(2K)=4K$.

Put $z=6\star_{2K}4$. Left distributivity, projection and the period of $f$ yield $(K+6)\star_{4K}(K+4)=f(z)$. Thus $x=0$ exactly when row 6, column 4 is zero at width $2K$. Its first nonzero occurs at order $E$ and projects to zero modulo $K$, forcing $z=K$. The successful root returns $x=4K-f(K)=2K=2^E$.

## How the instructions implement the test

A positive active value $p$ occupies $p-1$ ones. Each saved operand $q$ occupies $q$ ones, with a single blank separator. State 20 represents an active zero. Saving a 1 therefore still takes one cell and an active 1 fits in the empty run. State 5 scans across the positive block. States 1 and 8 leave the separator and the first pending bit as adjacent guards. State 17 counts the other $q-1$ bits. After $t\ge1$ bits exactly one is marked, at position $h(t)=2^{1+\lfloor\log_2t\rfloor}-t$ from the left. States 21, 18 and 7 shift the mark left by one, or leave it at the newly read last bit if they reach the guard. These are the updates $h(t+1)=h(t)-1$ and $h(t+1)=t+1$. The last bit is marked exactly at powers of two.

State 23 branches on that bit. On a power of two it erases the mark, states 13 and 22 erase the guards and the active run, and states 20 and 15 pop the next operand $u$. They skip a singleton as a new zero or leave $u-2$ ones encoding the positive result $u-1$. Otherwise states 2 and 4 restore the count bits and enter the copier with $s=p,L=q-2,u=0,e=1$. Here $s,L,u$ are the source, middle and right lengths and $e$ counts one optional prewritten bit.

After $i$ source bits move, the left copy has $i+e$ bits, the source $s-i$, the middle $L$, and the right $u+i$. States 11 and 6 take the rightmost source bit, 16, 12 and 4 shift and restore the middle, and 14, 10 and 19 append one left bit. The trailing operands stay in place. The last pass grows the middle by one, giving output lengths $(s+e,L+1,s+u)$. In the arithmetic case these are $p+1,q-1,p$. The two guards and first counter cell at the return window interpret these lengths as $(p,q+1,p,\ldots)$, as required. If a saved $p$ is 1, the inner call returns zero and the singleton pop applies.

The six-cell transitions below specify the handoffs. A triple means (state, head offset, six bits). Both paths of each handoff stay within the given window. The split exit also equals the configuration reached from $(11,2,110111)$ after two steps. The arithmetic exits already account for the first counter bit. [Instruction-by-instruction check](verify.py)

| Purpose | Entry | Steps | Exit |
|---|---|---:|---|
| Join, $L=1$ | (6,1,101101) | 4 | (14,3,111111) |
| Split, $L=0$ | (6,1,101011) | 3 | (16,2,111111) |
| Arithmetic, $L=2$ | (6,1,101110) | 7 | (17,2,111110) |
| Arithmetic, $L\ge3$ | (6,1,101111) | 7 | (17,2,111111) |
| Restart after zero | (1,1,100000) | 3 | (14,0,101000) |

## Blank start, restart and exact output

Eleven instructions from blank leave ones precisely at $-2,\ldots,2$, with state 14 at cell 1. This is the second preparation step for $w=0$. A general round starts with $1^w\,0\,1$. First use a seeded copy with $s=w,L=1,u=0$ and join to get $V=2w+5$ bits. Next make a seeded copy with $s=V,L=u=0$, then split into $s=V+2,L=V+1$. Finally make an ordinary copy. This gives $p=s-1,\ q=L+3$ and a spare run $D=s$. For $N=2w+12$ this is $(p,q,D)=(N-6,N-3,N-5)$.

On zero the spare becomes the new active run. The restart handoff leaves $w'=D-1=N-6$, so $N'=2N$. Every genuine operand has a nonempty block beyond it. When a positive root result $x$ scans the last spare, state 3 reads blank beyond its right separator and halts. The tape retains $x-1$ active ones, two guards and one marker. This gives $x+2=2^E+2$. The first two complete root configurations from blank occur at steps 352 and 2,929. [Bounded verifier](verify.py)

Under I3, $E=1+\operatorname{idx}(J_6(\gamma_2))$ and $J_6(\gamma_2)>J_{11}(\kappa_3)>J_{13}(\gamma_{16})$. Thus this smaller state count still exceeds the BMS tower bound proved in this repository. [Endpoint and BMS comparisons](../README.md) · [Dougherty, printed p. 24](https://arxiv.org/pdf/math/9205202#page=24)
