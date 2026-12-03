# Counting repeated products in a successful trial · [中文版](runtime.zh-CN.md)

Let $T_{s,k}$ be the actual runtime of the machine in this directory and assume its threshold exists. Write $P=q(17,5)$, $E=q(6,3)$ and $Q=q(5)$. Counting which subproducts the tape must compute separately gives

| Machine | Strict lower bound on $T_{s,k}$ |
|---|---:|
| 26 states, two symbols | $2^{(P-4)2^{P-3}+1}$ |
| 25 states, two symbols | $2^{(E-3)2^{E-2}-2}$ |
| 15 states, three symbols | $2^{(Q-3)2^{Q-2}-1}$ |
| 10 states, four symbols | $2^{(Q-4)2^{Q-3}+1}$ |

**A period bound.** At width $W=2^n$, let $\pi_W(a)$ be the period of row $0<a<W$, and $s_2(a)$ the number of ones in its binary representation. For each value $y=a\star_W j$ in positive representatives, $y-1$ contains every set bit of $a$. To see this for bit $i$, project to width $2^{i+1}$. The projected row $a'$ lies between $2^i$ and $2^{i+1}-1$, so its outputs lie between $a'+1$ and $2^{i+1}$. Subtracting one leaves bit $i$ set. The same bit is therefore set in $y-1$. A period consists of distinct outputs, giving $\pi_W(a)\le W/2^{s_2(a)}$. [Finite-table properties](q5-27/proof.md)

**How many copies of the same call occur?** Each machine evaluates the nested recurrence $Z(p,q)=Z(Z(p,q+1),p)$ by pushing a pending operand. Separate occurrences run through the stack separately. Work in the part of a successful trial where $W/2<q-1<W$, so $C(q)=W$. Put $a=W-p$ and $b=W+1-q$. The descent along the inner calls ends at $Z(p,W+1)=0$. As these calls return, the stack evaluates, once for each $j=0,\ldots,b-1$,

$$
Z\bigl(W-(a\star_W j),p\bigr).
$$

At $j=1$ and every later $j\equiv1\bmod\pi_W(a)$ the first operand is $p-1$. Thus for $b\ge2$ there are at least $1+\lfloor(b-2)/\pi_W(a)\rfloor$ disjoint computations of $Z(p-1,p)$. In these selected children the right operand equals the left operand plus one. At such a node with $W/2<p<W$ we have $b=a$, and passing to the selected children increases $a$ by one. [Stack recurrence](row6-25x2/proof.md) · [Three-color implementation](q5-15x3/proof.md)

Set $L=W/4$. For $a=L+r$ with $2\le r<L$, one has $s_2(a)=1+s_2(r)$ and $b-2\ge L$. Each selected node therefore has at least $1+2^{s_2(r)-1}$ selected children. Distinct branches occupy disjoint time intervals, and each leaf takes at least one instruction.

**26 binary and 10 four-symbol states.** Here $W=2^P$ or $2^Q$ respectively. Both successful widths are at least 64. The roots have $(a,b)=(17,16)$ and $(5,8)$. Each has a child at $j=1$ and reaches the full interval starting at $a=L+2$. Multiplying the counts just obtained gives

$$
T_{s,k}>\,2^{\sum_{r=2}^{L-1}(s_2(r)-1)}
=2^{(n-4)2^{n-3}+1}.
$$

For the equality each of the $n-2$ available bit positions occurs $L/2$ times over $0\le r<L$. The omitted summands for $r=0,1$ are $-1,0$. [Row-17 root](row17-26x2/proof.md) · [Four-symbol root](q5-10x4/proof.md)

**25 binary and 15 ternary states.** Here the arithmetic uses $W=2^{E+1}$ or $2^{Q+1}$. The roots are $(a,b)=(L+6,L+4)$ and $(L+5,L+8)$ respectively. After the first selected child the preceding count starts at $r=7$ or $r=6$. The missing sums are $\sum_{r=2}^{6}(s_2(r)-1)=3$ and $\sum_{r=2}^{5}(s_2(r)-1)=2$. Subtracting these from the exponent and substituting $n=E+1$ or $Q+1$ gives the other two bounds. [Row-6 root](row6-25x2/proof.md) · [Ternary root](q5-15x3/proof.md)
