# The first periods 16 and 32 in row 17 of the ordinary Laver tables

Let $q(a,b)$ be the first table order at which row $a$ has period $2^b$, and write $q(b)=q(1,b)$. Superscripts in $q^{\circ r}$ count iterations. In ZFC + I3,

$$
\boxed{q^{\circ3}(16)<q(9,257)<q(17,4)<q(17,5)<q^{\circ3}(257).}
$$

In particular, both thresholds in row 17 lie strictly between $q^{\circ3}(5)$ and $q^{\circ4}(5)$. The numbers 16 and 257 bound the **innermost input** to the triple iterate. The following argument gives both bounds with the same intermediate points.

The Lean theorem proves the strict lower bound $q^{\circ3}(5)<q(17,4)$ from an explicit I3 hypothesis. Its definition of $q$ takes the minimum over ordinary finite tables and requires the positive row to exist at the attained order. [Lean theorem](Row17.lean) · [Finite-table definition](RowPeriodThreshold.lean) · [Kernel check](#checking-the-lean-theorem)

## Reading a threshold from a critical point

Fix an I3 witness $j:V_\lambda\to V_\lambda$. Set $J_1=j$ and $J_{i+1}=J_i(j)$, where application to an embedding is Laver application. Application to an ordinal is evaluation. Write $j^m x$ for ordinary iteration. Let $\gamma_0<\gamma_1<\cdots$ enumerate the critical points of the generated application algebra, and put $\kappa_m=j^m\gamma_0$. In particular $\kappa_1=\gamma_1$, $\kappa_2=\gamma_2$ and $\kappa_3=\gamma_4$.

Use residues $0,\ldots,2^n-1$ in the table $A_n$ of size $2^n$. In a positive row the first column with value zero is its period. The period either stays fixed or doubles at the next order. Thus the first order with an entry different from zero in column $2^{b-1}$ is the first order with period $2^b$. As usual a row projects to its residue at smaller orders. For the thresholds in the theorem the positive row has already appeared when the threshold is reached. The finite-table quotient theorem now gives

$$
J_a(\gamma_{b-1})=\gamma_{q(a,b)-1}.
$$

Indeed the entry in question is zero in $A_n$ exactly when $J_a(\gamma_{b-1})\ge\gamma_n$. In particular $j^3(\gamma_{m-1})=\gamma_{q^{\circ3}(m)-1}$. This accounts for both shifts of one in the statement. [Dougherty and Jech, §§2, 8](https://arxiv.org/pdf/math/9209202#page=30)

We will use the application identity

$$
J_{i+1}(J_i(x))=J_i(jx). \tag{1}
$$

It implies $J_i(j^m x)=j^{m+1}x$ for $m\ge i-1$, by induction on $i$. Also $J_2(x)\le jx$. To see this, take the least $\beta$ with $x<j(\beta)$. For every $\xi<\beta$ we have $j(\xi)\le x$. Applying $j$ to this bounded assertion about the function $j\restriction\beta$ gives $J_2(\eta)\le j(x)$ for every $\eta<j(\beta)$, in particular for $\eta=x$. Comparing arguments on the left of (1) and iterating gives

$$
J_3(jx)\ge j^2x,\quad J_4(j^2x)\le j^3x,\quad
J_5(j^3x)\ge j^4x,\quad J_6(j^4x)\le j^5x. \tag{2}
$$

## Two comparisons at $\kappa_4$

Write $\bar e(x)=\sup_{\xi<x}e(\xi)$ for limit $x$. Set $s=\bar j(\kappa_1)$, $D=j^2s$, and $R_i=J_i(\kappa_4)$. We need

$$
\kappa_1<s<\kappa_2,\qquad \gamma_8<D<\gamma_{256}<J_5(s). \tag{3}
$$

Here $j(s)>\gamma_3$ and $j(\gamma_3)=\gamma_8$. The restrictions of $J_{11}$ and $j\circ j$ agree on $V_{\kappa_2}$, whence $D=J_{11}(s)<J_{11}(\kappa_2)=\gamma_{256}$. The other comparison is $J_5(s)>J_6(\kappa_2)>\gamma_{256}$. These are the low critical-point and supremum comparisons of Dougherty, with the identification of $\gamma_{256}$ from Part II. Because $J_5(\gamma_3)=\kappa_4$, (3) and $s<\gamma_3$ also give $257<q(5)$. [Dougherty I, §5, pp. 20–24](https://arxiv.org/pdf/math/9205202#page=20) · [Dougherty II, §8, pp. 23–25](https://arxiv.org/pdf/math/9503204#page=23)

$J_4$ fixes $s$, so $J_5(s)=J_4(js)$. Using (1)–(3) and $J_5(\gamma_3)=\kappa_4$ gives

$$
R_6=J_5(\gamma_8)<J_5(D)<J_5(J_4(js))=J_4(D)\le jD<j(\gamma_{256}). \tag{4}
$$

Since $J_7(\gamma_{256})<J_7(J_6(\kappa_2))=J_6(\kappa_3)<\kappa_4$, we have $R_8>J_7(j\gamma_{256})$ by (1). Also $J_7(R_6)=J_6(\kappa_5)=\kappa_6$. Thus (4) places $R_8$ above $\kappa_6$. For $8\le i\le14$, the low comparisons give $J_i(\kappa_3)<\kappa_4$, implying $R_{i+1}>J_{i+1}(J_i(\kappa_3))=R_i$. Finally $J_{15}(\kappa_3)=\gamma_8$, $J_{16}$ fixes $\gamma_3$, and $J_8(\kappa_3)=\gamma_{256}$. Applying (1) yields

$$
J_9(\gamma_{256})=R_8<R_9<\cdots<R_{15}
=J_{16}(\gamma_8)=J_{17}(\gamma_3)<J_{17}(\kappa_3). \tag{5}
$$

In particular, (4) and (5) alone give $\kappa_6= j^3(\gamma_4)<J_{17}(\gamma_3)$, the weaker lower bound $q^{\circ3}(5)<q(17,4)$. [Dougherty I, §5](https://arxiv.org/pdf/math/9205202#page=20) · [Dougherty II, the critical-point calculations](https://arxiv.org/pdf/math/9503204#page=25)

## Raising the inner input to 16

Put $u=\bar j(s)$, $v=J_3(s)$ and $w=J_2(s)$. Dougherty's supremum comparisons give $u<\gamma_3<v<w<js$. We use $e(\bar f(x))=\overline{e(f)}(e(x))$ and $\bar e(\bar f(x))=\overline{e\circ f}(x)$. [Dougherty I, the supremum comparisons](https://arxiv.org/pdf/math/9205202#page=22) · [Dougherty and Jech, Definition 6.1 and Proposition 6.2](https://arxiv.org/pdf/math/9209202#page=21)

The functions $j^2$ and $J_3$ agree below $\kappa_1$, so $u=\bar J_3(\kappa_1)$. Since $\operatorname{cf}(u)=\kappa_1<\operatorname{crit}(J_4)$, $J_4$ is continuous at $u$. Therefore

$$
J_4(u)=\overline{J_4\circ J_3}(\kappa_1)
=\overline{J_3\circ j}(\kappa_1)=\bar J_3(s)\le v<js .
$$

Likewise $J_3(v)<\bar J_3(w)=J_2(u)\le j(u)$ and $J_2(w)<\bar J_2(js)=j(u)<j(v)$. Successively applying (1) gives

$$
J_5(js)>J_4(ju)>J_3(jv)>j^2w. \tag{6}
$$

The last step uses $J_3(J_2(w))=J_2(jw)=j^2w$. Since $w>u$, (6) gives $J_4(jw)>j^2w$. Applying (1) and (2) twice,

$$
J_5(j^2w)<J_4(j^2w)\le j^3w,\qquad
J_6(j^3w)>J_5(j^3w)\ge j^4w .
$$

On the other hand $J_6(j^2w)<J_6(J_5(js))=J_5(D)<j(\gamma_{256})$ by (4) and (6). Consequently

$$
R_8>J_7(j\gamma_{256})>J_7(J_6(j^2w))=J_6(j^3w)>j^4w. \tag{7}
$$

It remains to locate $jw$. We have $w=\bar J_3(\kappa_2)$ and $jw=\overline{j(J_3)}(\kappa_3)$. The Laver restrictions of $j(J_3)$ and $J_{14}$ at $\gamma_{16}=J_{14}(\kappa_3)$ coincide, so their values agree on every $\alpha<\kappa_3$. Writing $\sigma_2=\bar j(\kappa_2)<\kappa_3$ gives

$$
jw=\bar J_{14}(\kappa_3)>J_{14}(\sigma_2)
=\bar J_{15}(J_{14}(\kappa_2))=\bar J_{15}(\gamma_8).
$$

For the last supremum take $c=J_{3840}$, whose critical point is $\gamma_8$ since $v_2(3840)=8$. The following are products in $A_{20}$, verified in the appendix.

$$
3840\star15=3855,\qquad 3855\star256=0,\qquad 3840\star32768=524288.
$$

Thus $(c(J_{15}))(\gamma_8)\ge\gamma_{20}$ whereas $c(\gamma_{15})=\gamma_{19}$. By Dougherty–Jech's Lemma 6.6, for $\gamma=\operatorname{crit}(c)$, one has $\bar e(\gamma)\le\delta$ exactly when $(c(e))(\gamma)<c(\delta)$. Taking $e=J_{15}$ and $\delta=\gamma_{15}$ gives $\bar J_{15}(\gamma_8)>\gamma_{15}$. Hence (7) gives $R_8>j^4w>j^3(\gamma_{15})$. With (5) this proves every strict lower comparison in the statement. [Dougherty I, the restriction of $J_{14}$](https://arxiv.org/pdf/math/9205202#page=21) · [Dougherty II, the values $\gamma_8,\gamma_{16}$](https://arxiv.org/pdf/math/9503204#page=23) · [Dougherty and Jech, Lemma 6.6](https://arxiv.org/pdf/math/9209202#page=22)

## The common upper bound

Put $b_i=j^is$. By (4), $J_5(b_2)<b_3$. Equations (1) and (2) give

$$
J_6(b_3)>J_5(b_3)\ge b_4,\qquad J_7(b_4)<J_6(b_4)\le b_5.
$$

In fact $J_i(b_3)>\kappa_6>b_4$ for $7\le i\le16$. For $i=7$, use $b_3>R_6$ and $J_7(R_6)=\kappa_6$. For $8\le i\le15$, use $b_3>R_6>\kappa_4$ and $R_i\ge R_8>\kappa_6$. Here $R_6=J_5(\gamma_8)>J_5(\gamma_3)=\kappa_4$. For $i=16$, use $b_3>\gamma_8$ and $J_{16}(\gamma_8)=R_{15}$. Finally $b_4<\kappa_6$ follows from $s<\kappa_2$.

Applying $J_{i+1}$ to $b_4<J_i(b_3)$ gives $J_{i+1}(b_4)<J_i(b_4)$ at each step. Since $\kappa_3<b_4$,

$$
J_{17}(\kappa_3)<J_{17}(b_4)<J_7(b_4)<b_5=j^3(D)<j^3(\gamma_{256}).
$$

Reading the two endpoints as table orders gives $q(17,5)<q^{\circ3}(257)$. Strict growth of $q$ and $257<q(5)$ give the stated comparison with the fourth iterate.

## Checking the Lean theorem

The declaration checked by Lean is

~~~lean
theorem q17_four_gt_threefold (h : I3.{u}) : q 1 (q 1 (q 1 5)) < q 17 4
~~~

Both modules passed kernel replay in Lean 4.33.1. The theorem's axiom report lists `propext`, `Classical.choice` and `Quot.sound`. I3 appears in the statement as the argument `h`.

Here $\mathrm{I3}$ supplies a nontrivial elementary self-embedding of a limit rank. The proof uses the cut $\mu=J_7(\kappa_2)$ in (4) and (5). It suffices to prove $\gamma_9\le\mu$ and to identify the restriction of $J_{11}$ at $\mu$. This gives the lower bound without evaluating the index of $\mu$. The finite-table module proves the shift from the critical index to the first order of exact period. The imported theorem `firstZero_is_period` identifies the least positive zero with the least positive period. [Rank interpretation](../../exact-values/j11-gamma3/lean/RankI3.lean) · [Finite periods](../../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean)

Use Lean 4.33.1 and the compiled dependencies from this repository’s exact-value project. From the directory containing this proof, the following command builds both modules in a temporary directory, checks the axiom report for the displayed theorem and replays both modules with `leanchecker`. For a separate Lake package directory pass `--packages /path/to/packages`. [Dependency build instructions](../../exact-values/j11-gamma3/README.md#reproduce-the-checks) · [Verifier](check.py)

~~~sh
python -B check.py --lean-bin /path/to/lean/bin --mathlib /path/to/mathlib4
~~~

## Appendix. Reproducing the three products

The code stores one period of each positive row. Within its first period every nonzero entry is greater than the row number, so the recurrence only reads previously constructed rows.

~~~javascript
const size = 2 ** 20;
const mask = size - 1;
const offset = new Uint32Array(size);
const period = new Uint32Array(size);
const chunks = [];
let used = 0;

function append(value) {
  if ((used & 65535) === 0) chunks.push(new Uint32Array(65536));
  chunks[used >>> 16][used & 65535] = value;
  used++;
}

function entry(row, column) {
  if (row === 0) return column & mask;
  const pos = offset[row] + ((column - 1) & (period[row] - 1));
  return chunks[pos >>> 16][pos & 65535];
}

for (let row = size - 1; row >= 1; row--) {
  offset[row] = used;
  let value = (row + 1) & mask;
  append(value);
  while (value !== 0) {
    value = entry(value, row + 1);
    append(value);
  }
  period[row] = used - offset[row];
}
console.log(entry(3840, 15), entry(3855, 256), entry(3840, 32768));
// 3855 0 524288
~~~
