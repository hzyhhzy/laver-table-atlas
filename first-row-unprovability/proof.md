# Full second-order arithmetic cannot prove unbounded first-row periods in Laver tables

**Theorem.** Let $A_m$ be the ordinary binary Laver table on the residues modulo $2^m$, and let $p_m$ be the period of the row with left argument $1$. In the usual effectively axiomatized full second-order arithmetic $Z_2$,

$$
Z_2 \nvdash \forall k\;\exists m\ge 1\quad p_m\ge 2^k.
$$

Here $Z_2$ has number and set variables, induction and comprehension for arbitrary formulas with parameters. Provability means existence of a finite Hilbert derivation. The argument is in the metatheory and uses no large-cardinal hypothesis. It compares two lengths in the natural numbers. From a hypothetical proof we obtain a fixed Bashicu matrix controlling a finite search. From the first-row periods we obtain both an upper bound on the resulting matrix descent and a search that attains that bound. [Statement in Lean](lean/OrdinaryPeriodUnprovable.lean#L89) · [Axioms of the object theory](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean#L72)

## 1. The arithmetic sentence

Write $a*_m b$ for the table operation. In residue notation the defining equations are left distributivity and $a*_m1=(a+1)\bmod 2^m$. The row period is its first positive zero. The zeros in that row are exactly the multiples of $p_m$, and $p_m$ is a power of two. Consequently, unboundedness of the periods in the standard model is equivalent to

$$
U \equiv \forall x\;\exists m\quad 1*_m2^x\ne0 .
$$

Indeed a period of at least $2^{x+1}$ puts column $2^x$ strictly before the first positive zero. Conversely a nonzero entry at $2^x$ excludes every period dividing $2^x$. Under $U$ let $w(x)$ be the least witnessing order. Then $w$ is nondecreasing. A row whose period divides $2^x$ has a zero also at $2^y$ for all $y\ge x$. [Finite tables](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean) · [Dyadic periods](../laver_table_lower_bounds/lean/LaverLowerBounds/FinitePeriods.lean) · [Least witnesses](lean/AtlasUpper.lean)

Use the following fixed arithmetic predicate $C(a,b)$. The budget $b$ bounds the witnesses for an order $m\ge1$, a size $s$, a threshold $t$, and codes for two finite arrays. The first array starts at $1$ and doubles through indices $m$ and $a$, with entries $s=2^m$ and $t=2^a$ at those indices. The second array lists an $s\times s$ table in row-major order. We check its range and both defining equations on all residues. In row $1$ we require a $p$ with $t\le p\le s$, a zero at $p\bmod s$, and nonzero entries at every $0<i<p$. Each array entry of index $i$ can be read as $B\bmod((i+1)c+1)$ for a suitable pair $(B,c)$. Gödel’s finite-sequence coding supplies such a pair for any finite list. This gives a bounded certificate in the original language. The single closed sentence we use throughout is

$$
P\equiv\forall a\;\exists b\;C(a,b).
$$

In the standard model, encoding a sufficiently large period gives a certificate. Decoding a certificate gives an actual table, which agrees with any ordinary table of the same order by uniqueness. One can even recover the whole table family from the truth of $P$. A certificate at $k+1$ gives an order $m>k$. To recover order $k$ from order $m$, put $s_0=2^m-2^k$ and retain $0$ and the residues strictly above $s_0$. A nonzero row result exceeds its left argument, unless that argument is zero, in which case the row is the identity. Thus the retained elements are closed. For a retained positive label $v$, its row increases strictly up to the first zero, so its period $p$ satisfies $v+p\le 2^m$. Hence $p\le2^k$, and since it is dyadic it divides both $2^k$ and $s_0$. The columns $s_0+1$ and $1$ then agree on this row. Relabelling $s_0+i$ as $i$ yields the right-one equation on the smaller table, and closure carries left distributivity across. The one-element case is immediate. This constructs every table used below from the assumed proof’s standard truth. [Certificate syntax](lean/TableSyntax.lean) · [Array coding](lean/Residues.lean) · [Restriction to a smaller table](lean/SubtableExistence.lean) · [Semantic equivalence](lean/PeriodCertificate.lean)

## 2. How long a descent can the tables support?

For a valid numerical BMS matrix $s$, let $h(s)$ be its height after trimming bottom zero rows and $d(s)$ its number of columns. Give the matrix a natural-number clock. A **block** consists of one or more actual BMS expansions at nonempty matrices. If the clock goes from $k$ to $k'$ and all expansion indices in this block are at most $K$, require

$$
4\le k\le k',\qquad K+k'\le2^k. \tag{1}
$$

**Table bound.** Assume $U$. Any run of $L$ such blocks from $(s,n)$, where $n\ge4$, satisfies

$$
L < w^{\circ92}\!\left(2^{h(s)+d(s)+n+1}\right). \tag{2}
$$

The exponent on $w$ counts compositions. To see where it comes from, let $a_m(x)$ be the $2$-adic valuation of $a*_m2^x$, capped at $m$ and taking the value $m$ at zero. For $r\le m$, projection identifies $r\le a_m(x)$ with $a*_r2^x=0$. Applying this to the generator at the first witnessing order gives $1_m(x)<w(x)$, also when $w(x)>m$. The finite action is monotone and satisfies $(a*_m b)_m(x)\le a_m(b_m(x))$. Induction on an application term with $\ell$ generator leaves therefore bounds its action by $w^{\circ\ell}$. The fixed term $E$ that transports the table configuration into a BMS descent has 92 leaves. [Finite action](../laver_table_lower_bounds/lean/LaverLowerBounds/Signature.lean) · [The term and its action bound](lean/UniformBMS.lean)

For each $r\ge1$ take a single table of order $1+\max\{w(4),2^r,w^{\circ92}(2^r)\}$. Projection makes its first row nonzero at column $16$, so its period is at least $32$. Both the input $2^r$ and its image under $E$ are strictly below the order. The finite-table construction transports a line of endpoints by $E$, producing the configuration that counts the repeated $[1]$ expansions of the three-column BMS matrix of height $r+2$ (in numerical form its columns are zeroes, ones, ones). Its stopping time is strictly below the transported endpoint and hence below $w^{\circ92}(2^r)$. All endpoints in this comparison belong to the chosen finite table. [Transport into a fan](../laver_table_lower_bounds/lean/LaverLowerBounds/IteratedFanInsertion.lean#L133) · [Counting matrix steps](../laver_table_lower_bounds/lean/LaverLowerBounds/ClosedFan.lean#L133) · [The stopping-time bound](lean/UniformBMS.lean#L100)

To allow changing expansion indices, write the matrix in parent-column form. The transform $\sigma$ inserts an initial empty column, shifts the old parents to the right by one and adds a parent in the preceding column. For a matrix $s$ at clock $k$, use the encoded matrix $\sigma(\sigma(s)\,0^k)$, where $0^k$ denotes $k$ empty columns. Its repeated-$[1]$ stopping time strictly decreases on a source step of index $i$ whenever $i+k'\le2^k$. The inner transform also charges a step for a successor deletion. The $k$ trailing columns in the outer transform supply the copies for the expansion and leave $k'$ columns for the next clock. Ancestor containment embeds this computation in the three-column bound with $r=h(s)+d(s)+n+1$. In a block, change the clock to $k'$ on its first expansion and retain $k'$ for the others. Since $2^k\le2^{k'}$, every expansion fits. Counting at least one expansion per block gives (2). Both the producer and the finite-table calculation agree with the same numerical BMS expansion, including index zero. [Parent transform](../laver_table_lower_bounds/lean/LaverLowerBounds/ParentTransforms.lean) · [Three-column comparison](../laver_table_lower_bounds/lean/LaverLowerBounds/TripleCompilerEnvelope.lean) · [Numerical block bound](lean/UniformBMS.lean#L631) · [Common walk type](lean/CommonTrace.lean)

## 3. What a $Z_2$ proof contributes

Let $\varphi(y,x)$ describe an arithmetic one-step relation, with $y$ the next vertex after $x$. Write $\operatorname{Min}(\varphi)$ for the assertion that every nonempty set $X$ of numbers contains an $x$ with no $y\in X$ satisfying $\varphi(y,x)$. The compiler requires a uniform bound on arithmetic witnesses. Whenever the endpoints are at most $m$, true existential subformulas admit witnesses at most $m$ and false universal subformulas admit counterexamples at most $m$, recursively along the relevant branches. The search relation in Section 4 has this property. [Arithmetic witnesses](lean/ArithmeticBounds.lean) · [Guard for the search formula](lean/FiniteSearch.lean)

**Proof bound.** A Hilbert derivation of $\operatorname{Min}(\varphi)$ supplies one fixed matrix $s$. For every polynomial $u$ with nonnegative integer coefficients, there is $N$ such that, for every $n\ge N$, any standard path $a_0,\ldots,a_{L-1}$ with

$$
a_i\le u(n+i)\quad(i<L),\qquad
\varphi(a_{i+1},a_i)\quad(i+1<L)
$$

produces $L$ blocks satisfying (1) from $(s,n)$. The seed is fixed before $u$, $n$ and the path are chosen. [Quantified theorem](lean/Z2Controlled.lean#L47)

Goucher’s compiler translates a finite Hilbert proof into a program that can ask for a member of $X$ or a predecessor of a previously supplied member. For the quantitative bound, follow a branch on which inputs and positions in an allocation batch are at most $m$. Induction on the particular proof bounds the sizes of calls, batches and the supports of names by a polynomial $p(m)$. Terms use addition and multiplication. A comprehension axiom contributes its defining formula and its free parameters as a description of the set, allowing arbitrary set quantifiers in that formula. Induction uses one common bound for the whole batch of smaller callbacks. Bounds for the finitely many inference rules compose. After adjoining the program that requests path vertices and the bounded evidence for $\varphi$, use $f(m)=m+p(m)+1$. [Goucher’s compiler](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) · [Induction on the proof](lean/ProofProducer.lean) · [Comprehension](lean/ComprehensionBounds.lean) · [Induction](lean/InductionBounds.lean) · [Requests for vertices](lean/ChallengerBounds.lean)

At clock $k$, the heap invariant bounds the active column, the directory and the grades of reachable records. Each stored continuation keeps its bound $f(m)$ at every future horizon $m\ge k$. With $b=f(k)$, every instruction uses a nonempty sequence of expansions of index at most $K(b)=4b+10$. Exposing a stored parent may take several elementary expansions. The last copying step discards obsolete columns to the right of the active column, so the new width is bounded from the old active position. Together with batch allocation this gives the bound $S(b)=b+K(b)(b+1)+2b+4$ on the size needed after that instruction. Take the least sufficient name support and choose witnesses with the proved geometric bounds. The original instruction postconditions and reply histories still hold for these choices. [Heap invariant and instruction bounds](lean/LinkedBounds.lean) · [Allocation bounds](lean/AllocationBounds.lean) · [Exact changes to witness selection](lean/controlled_sources.py)

Set $z(k)=k+1+S(f(k))+u(k+1)$. This is a fixed polynomial, so eventually $K(f(k))+z(k)\le2^k$. Choose $N$ above that cutoff and large enough for the initial state. Before instruction $t$ the clock is at least $n+t$. Present $a_t$ at this stage. A request for a first member may use it immediately. A request for the predecessor of an earlier member has a receipt identifying a vertex in the previous prefix, so its successor in the enlarged path supplies a legal answer. Every reply used so far is at most $u(n+t)$. Internal instructions require no reply. Induction through the $L$ vertices therefore gives $L$ instructions, each with a nonempty expansion block and new clock $z(k)$. The simulation uses the metatheoretic well-ordering of the generated BMS matrices, supplied by the fixed-height construction. This completes the proof of the bound. [Well-ordering of the generated matrices](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/MatrixWellOrder.lean) · [Prefix simulation](lean/TraceSimulation.lean) · [Polynomial clock estimate](lean/PolyClock.lean) · [Agreement with numerical BMS expansion](lean/Fidelity.lean)

## 4. A bounded search with a provable minimum

Use exactly the certificate $C$ of Section 1. For each fixed natural number $r$, form the bounded formula

$$
F_0(a,J)=\top,\qquad
F_{r+1}(a,J)\ \longleftrightarrow\
\exists c\le J\;\bigl(C(a,c)\land F_r(c,J)\bigr).
$$

It asks whether $r$ successive certificate budgets, each used as the next input, fit below $J$. It is monotone in $J$. In any two-sorted model of $Z_2+P$, each $a$ has a $J$ satisfying $F_{93}(a,J)$. External induction on the fixed depth suffices. Choose $c$ for the first certificate and $J'$ for the remaining certificates, then use $c+J'$ to bound both. [Existence and monotonicity of the cutoff](lean/FiniteSearch.lean)

Set $\pi(a,j)=(a+j)^2+a$. Put an edge from $\pi(a,j)$ to $\pi(a,j+1)$ exactly when $\neg F_{93}(a,j)$. The defining formula bounds the witnesses $a,j$ by the next vertex. Together with the bounded quantifiers in the test this verifies the witness condition of Section 3.

Suppose a nonempty set $X$ in such a model had no minimal member. An edge leaving a member of $X$ supplies a starting pair $\pi(a,j)\in X$. Injectivity of $\pi$ forces the next member along any edge to be in the same fiber. Induct **in the model** on the formula $\pi(a,j+d)\in X$ with $X,a,j$ as parameters. It holds at every internal $d$. Choose an internal $J$ with $F_{93}(a,J)$. The point $\pi(a,j+J)$ belongs to $X$ and would have to admit another edge, although monotonicity gives $F_{93}(a,j+J)$. This proves the minimum sentence in every such model, including models with nonstandard numbers. Given a derivation of $P$, soundness followed by completeness of the two-sorted Hilbert calculus now gives an actual derivation of $\operatorname{Min}(\varphi)$ for this edge formula. [Internal induction and the proof transformation](lean/FiniteSearch.lean)

## 5. The contradiction

Suppose $\Pi$ is a $Z_2$ derivation of $P$. Soundness in $(\mathbb N,\mathcal P(\mathbb N))$ yields $U$, so $w$ is total. Define

$$
D(n)=w^{\circ92}\!\left(2^{2n+1}\right).
$$

In the standard model, $C(a+1,b)$ gives $2^a\le b$ and $w(a)\le m<2^m\le b$. Indeed the certified period exceeds $2^a$, the table is nonzero there, and its size fits in $b$. Now suppose $F_{93}(2n+3,J)$ holds. Its first certificate budget is at least $2^{2n+2}>2^{2n+1}$. Whenever $x<a$, a certificate $C(a,b)$ gives $w(x)\le w(a-1)<b$. Applying this to the remaining 92 certificates shows $D(n)\le J$. [Witness inequalities](lean/PeriodCertificate.lean) · [Iteration through 93 certificates](lean/OrdinaryPeriodUnprovable.lean)

It follows that $a_i=\pi(2n+3,i)$ for $0\le i<D(n)$ is a genuine search path with $D(n)$ vertices. Its labels satisfy $a_i\le u(n+i)$ for the fixed polynomial $u(z)=(2z+3)^2+2z+3$. Apply Section 3 to the minimum proof obtained from $\Pi$ and this $u$, fixing $s$ and $N$. Choose $n\ge\max\{4,N,h(s)+d(s)\}$. Section 3 supplies $L=D(n)$ blocks from $(s,n)$. By (2) and monotonicity of $w$,

$$
D(n)=L
< w^{\circ92}\!\left(2^{h(s)+d(s)+n+1}\right)
\le w^{\circ92}\!\left(2^{2n+1}\right)=D(n).
$$

Thus there is no such derivation. The same construction gives separate Lean theorems for the strict-period sentence and for the nonzero-column sentence $U$. The principal theorem takes no table family, compiler estimate, or assumption of unboundedness as a hypothesis. [Diagonal comparison](lean/DiagonalObstruction.lean) · [The three final theorems](lean/OrdinaryPeriodUnprovable.lean)

## Acknowledgements

The finite-table comparison grew out of the lower bounds obtained by `@test_alpha0` using Basic Laver Patterns and the googology community’s recognition of BMS copying inside those patterns. The tower bounds proved in this repository quantify how far these patterns reach beyond the BMS limit. BashicuHyudora created BMS, Rachel Hunter proved its well-ordering, and Adam P. Goucher identified its limit with the proof-theoretic ordinal of $Z_2$. The proof above uses the finite-table comparison and a quantitative refinement of his proof-to-matrix compiler. [BLP paper](https://arxiv.org/abs/2501.06733) · [BLP tower bounds](../laver_table_lower_bounds/01-blp-tower.md) · [Hunter](https://arxiv.org/abs/2307.04606) · [Goucher](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#answers)
