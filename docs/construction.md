# A para-Lindelöf Dowker space with a continuous real injection

Original joint strengthening of the two separate questions in Paul J. Szeptycki's “Small Dowker spaces”, Chapter 27 of *Open Problems in Topology II*. DJ Carl, 26 December 2026 UTC. [Lean statement and proof](../Conjectures/BookProblems/RealParaDowker.lean#L1944). The extension and proof below are our own, developed with Codex and checked in Lean locally. The joint question is not attributed to that chapter.

**Theorem.** In ZFC there exists a normal $`T_1`$ space $`X`$ of cardinality $`\mathfrak c=2^{\aleph_0}`$ with a continuous injection into $`\mathbb R`$, such that every open cover admits a locally countable open refinement covering $`X`$, and yet $`X\times [0,1]`$ is nonnormal. Here a family is locally countable when every point has an open neighborhood meeting only countably many members. The product uses the ordinary unit interval.

Pulling back the Euclidean topology along the injection gives a coarser metrizable topology on $`X`$. This supplies both requested properties on the same Dowker space. The local countability condition concerns the refining family of open sets.

## Sources and the new compatibility issue

The motivation comes from the [frozen chapter transcription](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter27.lean), local Questions 6 and 16. Our public solutions to [Goldbach 492](../Conjectures/BookProblems/BookProblem492.lean) and [Goldbach 502](../Conjectures/BookProblems/BookProblem502.lean) are the two inputs. The first uses labels meeting every set of positive measure and the second uses countable sets of cover indices controlled by finite commands. Both draw on Z. Balogh, *A small Dowker space in ZFC*, Proc. Amer. Math. Soc. 124 (1996), 2555–2560, and credit David R. MacIver and contributors, *Topology by Example*, [BaloghLayers](https://topologybyexample.com/lean/Spaces/BaloghLayers.html) and [BaloghSymmetricDiagonal](https://topologybyexample.com/lean/Theorems/BaloghSymmetricDiagonal.html), under Apache-2.0. The Formal Conjectures transcription is also under Apache-2.0.

A cover of a labeled fiber may require different indices on different open pieces. A proposed countable list need not work everywhere on that fiber. Discarding it as soon as one label fails would lose the simultaneous assignment of lists needed to obstruct product normality. Instead we make the list locally constant on the fiber, with a switch to a single guaranteed index away from a closed core. The exceptional pieces for countably many such switches and for the old separation tests can all be charged to one finite measure budget. We take the support of the surviving measure. Transfers at a dense set of its labels then fix the assigned lists *everywhere on that support within each fiber*. This last step allows the recursion through the cover indices to continue. The uniform positive support has a second use at the very end, to transfer membership in open sets up to null sets without assuming membership locally constant.

## 1. Coordinates, tags, and instructions

Let $`I=\mathbb R`$, $`P=I\times\mathbb N`$, and $`\mu`$ be Lebesgue measure restricted to $`[0,3]`$. Choose disjoint sets $`A_x\subseteq\mathbb R\setminus\mathbb Q`$, one for each $`x\in P`$, each meeting every Borel set of positive $`\mu`$-measure. In detail, after removing the rationals each such Borel set still has cardinal $`\mathfrak c`$ by the perfect set theorem. There are at most $`\mathfrak c`$ Borel sets. List the pairs of a fiber index and a positive-measure set in the initial ordinal of cardinality $`\mathfrak c`$, and choose a new irrational in the indicated set at each step. The previous choices have cardinality strictly less than $`\mathfrak c`$, including when the continuum is singular. These choices give the desired sets.

Our points are $`(x,z)`$ with $`x=(a,n)\in P`$ and $`z\in A_x`$. We refer to $`a`$ as the column and $`n`$ as the height. There are at least $`\mathfrak c`$ points since every fiber is nonempty, and at most $`\mathfrak c`$ by label injectivity.

A **test** $`p`$ gives at each column $`a`$ two disjoint open subsets $`p_a^+,p_a^-`$ of the real line. Use $`T=\mathcal P(I)`$ as the set of **tags**, and well-order it in the initial ordinal of cardinality $`\kappa=2^{\mathfrak c}`$. Fix an injection $`p\mapsto [p]\in T`$, possible by recording membership of a real in a specified side at a specified column. Tags used for separation and for covers need not be disjoint.

We choose once and for all an instruction

```math
 u(b,t)=(\sigma(b,t),P_t(b),m_{b,t})\in
 \{*,+,-\}\times [P]^{\le\aleph_0}\times\mathbb N^{\mathbb N}.
```

Here and below countable includes finite and empty. Given any assignments on a countable subset of tags, a column $`b`$ realizes them simultaneously. To prove existence, choose one sample real in the symmetric difference for every pair of distinct tags on the countable list. The membership bits on this sequence of samples distinguish the tags. A countable table of signatures and instructions suffices, with arbitrary default off the table. The number of choices of sample list and table together is at most $`\mathfrak c`$ because $`\mathfrak c^{\aleph_0}=\mathfrak c`$. Assign a different column to each such code. This proves the assertion, including the case of empty instructions.

For each test $`p`$, set $`(dp)_b=p_b`$ when $`\sigma(b,[p])=*`$. Otherwise give the requested side the whole line and the other side the empty set. Also choose a closed $`F(p,b)\subseteq p_b^+`$ such that

```math
 E(p,b)=p_b^+\setminus F(p,b),\qquad
 \mu E(p,b)\le 2^{-m_{b,[p]}(0)} .
```

Existence follows by inner regularity. This open exceptional set is called the mask of $`p`$ at $`b`$. The index zero is reserved for masks of tests.

We shall also use the following observation. For each open $`V\subseteq\mathbb R`$ and $`m\in\mathbb N`$ choose an open $`U`$ and a closed $`F`$ with

```math
 U\subseteq F\subseteq V,\quad F\setminus U\subseteq\mathbb Q,
 \qquad \mu(V\setminus F)\le 2^{-m}.
```

Take a compact core by inner regularity, cover it by finitely many rational-endpoint intervals whose closures lie in $`V`$, and take their union and the union of their closures. All these choices are fixed as functions of $`V,m`$. On each $`A_x`$ the two sets $`U,F`$ cut out the very same clopen piece.

## 2. Commands, the recursion, and the topology

At each tag $`t`$ we shall define a family $`H_t(i,x)`$ of open subsets of the real line for $`i,x\in P`$ and a countable list $`R_t(x,z)\subseteq P`$ of possible owners for each point. To specify the order of construction, first describe commands when the lists for the relevant tags have been defined.

A command $`g`$ consists of four finite sets

```math
 L_g\subseteq \{\text{tests}\}\times\{+,-\},\quad
 J_g\subseteq\{\text{tests}\},\quad
 K_g\subseteq T,\quad A_g\subseteq T\times P .
```

A signed test requires a side, an unsigned mask tells which exceptional set to avoid, $`K_g`$ governs the owner restrictions, and $`A_g`$ lists finite requests for retention. A command is **ready** on the real open set $`B`$ at $`a`$ if $`B\subseteq p_a^v`$ for all $`(p,v)\in L_g`$. It is **before** $`j\in T\cup\{\top\}`$ if every tag in $`K_g`$ is strictly earlier than $`j`$, where $`\top`$ follows all tags. Only $`K_g`$ matters here. Instructions for the signed tests and masks are fixed before the recursion.

Write $`x=(a,n+1),\,y=(b,n)`$. The step $`(x,z)\longrightarrow_g (y,s)`$ passes if all of the following hold.

```math
\begin{aligned}
 s&\in(dp)_b^v &&((p,v)\in L_g),\\
 s&\notin E(p,b) &&(p\in J_g),\\
 R_t(y,s)&\subseteq R_t(x,z) &&(t\in K_g),\\
 \{i\in R_t(x,z):(t,i)\in A_g\}&\subseteq R_t(y,s) &&(t\in K_g).
\end{aligned} \tag{1}
```

At height zero there are no downward steps. A command is said to send $`(x,z)`$ into a family $`V(y)`$ on $`B`$ if every passing lower point with label $`s\in B`$ satisfies $`s\in V(y)`$. All points mentioned are taken with labels in their assigned fibers. A command enlarged by taking componentwise unions only strengthens (1).

Consider tables $`H:P\times P\to\mathcal P(\mathbb R)`$. Such a table is admissible at $`j`$ when

* all $`H(i,x)`$ are open in the real line and $`A_x\subseteq H(x,x)`$ for all $`x`$,
* whenever $`z\in A_x\cap H(i,x)`$, some open $`B\ni z`$ and command $`g`$ before $`j`$, ready on $`B`$ in the column of $`x`$, send $`(x,z)`$ into $`H(i,\cdot)`$ on $`B`$.

Enumerate tables on $`T`$ with each table repeated $`\kappa`$ times. This is possible since $`\kappa^{\mathfrak c}=\kappa`$. Any set of at most $`\mathfrak c`$ tags is bounded in the well-order by König's cofinality inequality $`{\rm cf}(2^{\mathfrak c})>\mathfrak c`$, so any prescribed table is offered beyond any such set. At $`t`$ take $`H_t`$ to be the offered table if admissible and otherwise the constant whole-line table. This decision uses only earlier lists. The replacement is admissible by the empty command.

At $`x=(a,n)`$ consider

```math
 V_t(x)=\bigcup_{i\in P_t(a)} H_t(i,x).
```

Apply the open-closed approximation of Section 1 at $`m=m_{a,t}(n+1)`$, obtaining $`U_t(x),F_t(x)`$. Define

```math
 R_t(x,z)=
 \begin{cases}
 P_t(a)& z\in U_t(x),\\
 \{x\}&\text{otherwise},
 \end{cases}
 \qquad D_t(x)=V_t(x)\setminus F_t(x).
```

The open exceptional set $`D_t(x)`$ costs at most $`2^{-m_{a,t}(n+1)}`$. These definitions finish the recursion. Each list is constant on a relative neighborhood of each label in its fiber. For every such label there is an $`i\in R_t(x,z)`$ with $`z\in H_t(i,x)`$, by the definition of $`V_t`$ or self coverage. Conversely,

```math
 z\in A_x\cap V_t(x),\ z\notin D_t(x)
 \quad\Longrightarrow\quad R_t(x,z)=P_t(a). \tag{2}
```

Indeed then $`z\in F_t(x)`$ and $`z`$ is irrational.

Declare $`O\subseteq X`$ open if its section on each fiber is relatively open and each $`(x,z)\in O`$ has a ready command on an open real neighborhood of $`z`$ sending the point into the sections of $`O`$. Arbitrary unions follow by choosing a witnessing member at each point. For finite intersections take the intersections of real neighborhoods and the componentwise union of commands. The empty command works for the entire space and for preimages of open label sets. The label map to $`\mathbb R`$ is therefore continuous and injective, proving $`T_1`$. The sets of points of height strictly less than $`N`$ are open for every $`N`$, since all passing steps strictly decrease height.

## 3. Locally countable refinements

Let an open cover be given. The sections of covering sets on each fiber form an open cover of a second countable subspace of the real line. For each $`i\in P`$ choose a countable subfamily $`\mathcal U_i`$ covering that fiber, and put $`O_i=\bigcup\mathcal U_i`$. For every $`i,x`$, extend the relatively open section of $`O_i`$ to a real open set $`H(i,x)`$, with precisely that section on $`A_x`$. The table is admissible at $`\top`$. Choose one witnessing command at each relevant triple $`i,x,z`$. At most $`\mathfrak c`$ tags occur in their $`K`$-components. At a later occurrence $`t`$ of this table, all those commands are available and still valid, since only earlier lists enter them. Hence $`H_t=H`$.

For each $`i`$ let $`V_i=O_i\cap\{(x,z):i\in R_t(x,z)\}`$. These sets cover by the witness property of the lists. The owner condition is open by local constancy within a fiber and by the command with $`K=\{t\}, A=\{(t,i)\}`$ and no other tests. Likewise

```math
 W_{x,z}=\{(y,s):R_t(y,s)\subseteq R_t(x,z)\}
```

is an open neighborhood of $`(x,z)`$, using just $`K=\{t\}`$ without retention. An intersection with $`V_i`$ requires $`i\in R_t(x,z)`$. Finally take all $`V_i\cap U`$ with $`U\in\mathcal U_i`$. This is an open refinement covering $`X`$, and each $`W_{x,z}`$ meets at most countably many of its members by the countability of the lists and the subfamilies.

## 4. Normality

Let $`H,K`$ be disjoint closed subsets of $`X`$. At fixed height $`n`$, write $`H_a,K_a\subseteq A_{(a,n)}`$ for their sections, using bars for closures in the line. Each section is relatively closed, hence $`\overline{H_a}\cap A_{(a,n)}=H_a`$, and similarly for $`K_a`$. Form the test $`q`$ with $`q_a^+=\mathbb R\setminus\overline{H_a}`$, $`q_a^-=\varnothing`$. The sets $`H_a`$ and $`K_a\cup F(q,a)`$ are separated in the line, since each misses the closure of the other. By complete normality choose disjoint open sides of a test $`p`$ containing respectively $`H_a`$ and $`K_a\cup F(q,a)`$.

On level $`l\le n`$, take the positive and negative sides of $`d^{n-l}p`$ for the sections of $`P_n,Q_n`$, respectively. Above $`n`$ put nothing in $`P_n`$ and all points outside $`H`$ in $`Q_n`$. These sets are disjoint and have relatively open sections. At $`l\le n`$ the corresponding single signed test ensures the required steps go into the same set. Above $`n+1`$ the complement of $`H`$ supplies a command. At $`n+1`$ a point of $`Q_n`$ uses a command for the complement of $`H`$, augmented by the mask $`q`$. A lower point $`((b,n),s)`$ passing this augmented command in the chosen open neighborhood misses $`H`$, so $`s\in q_b^+`$. Avoiding $`E(q,b)`$ puts $`s`$ in $`F(q,b)\subseteq p_b^-`$. This is exactly the lower section of $`Q_n`$ required for openness.

Thus $`P_n`$ contains $`H`$ at height $`n`$ and $`Q_n`$ contains $`K`$ at every height at least $`n`$. Interchange $`H,K`$ to obtain $`P'_n,Q'_n`$. The open neighborhoods

```math
 \bigcup_n(P_n\cap\bigcap_{i\le n}Q'_i),
 \qquad \bigcup_n(P'_n\cap\bigcap_{i\le n}Q_i)
```

contain the respective closed sets by taking the term at a point's own height. Overlap of any two terms would meet opposite sets for the smaller index. This proves normality.

## 5. Preparing all the earlier conditions

Suppose that open $`G_N`$ contains all points of height at least $`N`$, for each $`N\in\mathbb N`$. Our aim is to find a point in every $`G_N`$. Fix a countable basis of nonempty real open sets and use patterns $`k=(N,n,B)`$ with $`B`$ basic. Write $`x_k(a)=(a,n+1)`$. For stage $`j\in T\cup\{\top\}`$ the intended lower set for a representative column $`a`$ is

```math
 V_{j,k,a}(y)=
 \begin{cases}
 H_j(x_k(a),y)&j\in T,\\
 \{s\in A_y:(y,s)\in G_N\}&j=\top.
 \end{cases}
```


We strengthen the requirements on a command at a label $`z\in A_x\cap B`$, $`x=x_k(a)`$. Call it **prepared** if it is before $`j`$, ready on $`B`$, sends the point into $`V_{j,k,a}`$ on $`B`$, and has both additional properties for every $`t\in K_g`$.

* $`R_t(x,\cdot)`$ is constant on $`A_x\cap B`$.
* For $`y=(b,n)`$, $`s\in A_y\cap B`$, assume $`s\notin D_t(y)`$, $`P_t(b)=R_t(x,z)`$, both non-owner lines of (1) hold, and the two owner lines hold for all $`r\in K_g`$ strictly earlier than $`t`$. Then $`R_t(y,s)=R_t(x,z)`$.

These extra properties can be required of **any** command sending a point to a specified target before $`j`$, by shrinking the neighborhood at the upper label and enlarging the command. This statement for arbitrary targets follows by well-founded induction on $`j`$. For each $`t`$ in the initial finite $`K_g`$, choose $`i\in R_t(x,z)`$ witnessing $`z\in H_t(i,x)`$. Admissibility supplies a ready command before $`t`$ sending the point into $`H_t(i,\cdot)`$. Prepare it by induction. Add this command for each such $`t`$, and intersect the finitely many neighborhoods, also shrinking for local constancy of the original lists. All commands added have their own earlier requirements already included. The second property for an original $`t`$ holds because the added command for $`i`$ passes under the listed assumptions. It gives $`s\in H_t(i,y)`$, where $`i\in P_t(b)`$, so (2) applies. For tags added by a prepared subcommand the property is inherited, since a prefix of the stronger command implies the corresponding prefix of the subcommand. This proves the induction, with the empty set of owner requirements as the vacuous case.

For each $`j,k,a`$, call $`a`$ active if such a prepared command with some witnessing $`z\in B\cap A_{x_k(a)}`$ exists. Choose one pair $`(z_a,g_a)`$ for each active triple. Use the zero label and empty command elsewhere only as defaults. For every actual upper label, some basis member containing it makes the column active at any ordinary stage, by self coverage. At the top, the same holds whenever the point is in $`G_N`$. Shrinking to a basic subset preserves all the conditions.

With $`j,k`$ implicit, define

```math
 R_t^a=R_t(x_k(a),z_a),\qquad
 B_t(a)=\{p\in R_t^a:(t,p)\in A_{g_a}\},\qquad
 K(a)=K_{g_a}\cup\{[p]:(p,v)\in L_{g_a}\}.
```

The last set includes both kinds of keys. Only owner keys require induction in the tag order. The distinction is essential since a signed test at a low stage can have an arbitrarily late code.

## 6. The finite reservation argument

Here are the details of the scheduling argument so that the proof can be checked without accepting a pointwise diagonal as a black box. The game is adapted from 502. Its ground data now record signs separately from the keys requiring owner exclusions.

For fixed stage and pattern, a query consists of a set $`W\subseteq I`$ of allowed columns, a finite set $`H`$ of protected owner tags strictly before $`j`$, and a finite set $`S`$ of keys already accounted for. Its active times are $`H\cup\{j\}`$, in the given order. At each active $`s`$ the player receives a countable forbidden set $`Z_s\subseteq T`$, then chooses finite $`E_s\subseteq T\setminus Z_s`$ and $`J_s\subseteq P`$. At an owner time $`t\in H`$, a countable set $`L_t\subseteq P`$ is revealed **after** this choice.

A winning strategy guarantees some $`a\in W`$ such that

```math
 x_k(a)\in J_j,\qquad
 K(a)\subseteq S\cup\bigcup_s E_s,\qquad
 L_t\subseteq R_t^a,\quad B_t(a)\subseteq J_t\quad(t\in H). \tag{3}
```

Strategies can be taken as functions on complete sequences of inputs. An output at time $`s`$ may depend only on forbidden sets through $`s`$ and revealed lists strictly before $`s`$. Unused inputs may be ignored. Two sufficient conditions follow.

1. If $`H`$ is empty and each countable $`Z\subseteq T`$ admits an $`a\in W`$ with $`K(a)\cap Z\subseteq S`$, reserve $`K(a)\setminus S`$ and $`\{x_k(a)\}`$ at $`j`$.
2. Otherwise write $`t=\min H`$. For finite $`E,J`$ and countable $`L`$, the successor query has

```math
 H'=H\setminus\{t\},\quad S'=S\cup E,\quad
 W'=\{a\in W:L\subseteq R_t^a,\ B_t(a)\subseteq J\}. \tag{4}
```

If for each countable $`Z\subseteq T`$ there are finite $`E,J`$ with $`E\cap Z=\varnothing`$ such that the successor is winning for every $`L`$, reserve $`E,J`$ at $`t`$ and use the appropriate successor strategy after seeing $`L_t`$. The earlier reservation supplies any keys subsequently counted in $`S'\setminus S`$. This gives (3), with choices depending only on the permitted inputs.

### Countable closure

A pool is a subset of the disjoint union of tags and points of $`P`$, written $`M_T,M_P`$ for its two parts. An internal query has $`j`$ in $`M_T\cup\{\top\}`$, $`H,S\subseteq M_T`$, and $`W\in M_T`$, recalling that a tag is a subset of $`I`$. Internal sets of allowed columns can themselves be uncountable.

For a finite $`S`$, use a numerical code for the pattern of all signs requested on the keys of $`S`$. There are finitely many possible signatures. Fix the following closure rules.

* Include the empty tag. For each internal query choose a test $`Z`$ for the last-move criterion, and for each internal candidate $`t`$ a test $`Z`$ for the first-move criterion. In each case choose a counterexample to the universal quantifier over $`Z`$ if one exists, and the empty set otherwise. Include all their elements as tags.
* For an internal first-move query at $`t`$ and finite $`E\subseteq M_T,\ J\subseteq M_P`$, choose one test $`L`$ for the assertion that every successor in (4) is winning, again a counterexample if possible. Include its elements in the point part, and include the resulting $`W'`$ as a tag.
* For stages in $`M_T\cup\{\top\}`$, all patterns $`k`$, all numerical codes $`c`$ and finite $`H,S\subseteq M_T`$, include the following set as a tag:

```math
 W(j,k,c,H,S)=\{a:\ a\text{ active},\
 {\rm code}_S(g_a)=c,\quad K_{g_a}\cap S\subseteq H\}. \tag{5}
```


Fix all choices independently of the pool, and include all eligible outputs. Iterating these rules through $`\mathbb N`$ gives an increasing, monotone closure operation. Indeed each tuple of input objects is finite, so it appears by some finite step. Countable inputs have countable closure because stages, patterns, codes, eligible queries and individual outputs are countable. Fix a countable closed ground pool $`M`$.

### Reflection

Suppose $`N_t`$ is an increasing family of countable closed pools containing $`M`$, indexed by tags, and let $`L_t=(N_t)_P`$. Let a query be internal to a closed pool $`N`$. If for a column $`b`$

```math
 b\in W,\quad K(b)\cap N_T\subseteq S,\qquad
 N\subseteq N_t,\quad R_t^b=L_t\quad(t\in H), \tag{6}
```

then the query is winning. For $`H=\varnothing`$, the chosen test $`Z`$ lies inside $`N_T`$, and $`b`$ disproves its being an obstruction, proving the last-move criterion. In the inductive step take $`t=\min H`$. At the chosen first-move test $`Z\subseteq N_T`$, use

```math
 E=(K(b)\cap(N_t)_T)\setminus S,\qquad J=B_t(b).
```

These are finite. The first avoids $`Z`$ by (6), while $`J\subseteq L_t`$. All parameters are internal to $`N_t`$, so the chosen test $`L`$ for this reservation lies in $`L_t`$ as a subset, and $`W'`$ in (4) belongs to $`(N_t)_T`$. The column $`b`$ belongs to $`W'`$. Every key of $`K(b)`$ in $`(N_t)_T`$ is now protected by $`S'`$. Condition (6) holds for the successor with $`N_t`$ in place of $`N`$, since the remaining tags are greater than $`t`$. By induction this successor is winning. The way $`L`$ was chosen now proves success for all $`L`$. The choice of $`Z`$ then proves the first-move criterion for all $`Z`$. This establishes reflection.

### The simultaneous schedule

Take one strategy for every winning internal query of the countable ground pool $`M`$. There are countably many of them. Index them injectively by natural numbers. Use the lexicographic order on (time, index) where the times range over $`M_T\cup\{\top\}`$. At the move of query $`i`$ at $`s`$, forbid all tags in $`M_T`$ and every earlier reservation $`E_{r,l}`$ in this order. Use empty reservations for inactive times. Define

```math
 N_t=\operatorname{cl}\left(M\cup
   \bigcup_{r\le t,\ i}(E_{r,i}\sqcup J_{r,i})\right),\qquad L_t=(N_t)_P.
```

The union includes all indices at scheduled times $`r\le t`$, with the parts correctly typed. No output at $`s`$ needs $`L_s`$. At each move the relevant forbidden sets and strictly earlier lists are already determined. Inactive input values at times outside the schedule can be fixed with the same earlier-time rule or ignored. More explicitly, for an unscheduled time $`v`$, only lists $`L_v`$ strictly preceding the current time could be consulted, and these are determined by scheduled reservations through $`v`$. Forbidden sets at unscheduled times can be taken empty. Filling in future inputs arbitrarily cannot change the current move. Well-founded recursion therefore defines the schedule. Each $`N_t`$ is countable and closed, and they are increasing by monotonicity of closure.

For each query $`i`$ take a representative $`a_i`$ satisfying (3). Suppressing its parameters, we have

```math
 a_i\in W_i,\qquad x_{k_i}(a_i)\in L_{j_i}\quad(j_i\ne\top),\qquad
 B_t(a_i)\subseteq L_t\subseteq R_t^{a_i}\quad(t\in H_i).
 \tag{7}
```

Furthermore the sets $`K(a_i)\setminus S_i`$ are disjoint from $`M_T`$ and pairwise disjoint over $`i`$. Each extra key occurs in a reservation, and all subsequent reservations avoid it. This schedule is fixed before the final column is chosen.

## 7. Realization and transfer

On each ground tag $`t`$ require $`\sigma(b,t)=*`$, $`P_t(b)=L_t`$. On each extra key of representative $`a_i`$ require the sign requested by its signed test, if any, and $`P_t(b)=R_t^{a_i}`$. A ready command cannot request opposite sides of the same test on a nonempty basis element. Inactive representatives have empty commands. On unused signs choose any value. All these requests are compatible by the last observation of Section 6.

Let $`S_*`$ contain the ground tags, all representatives' keys and the codes of all their unsigned masks. Use exactly their union, a countable set. Prescribe the integers $`m_{b,t}(n)`$ to be distinct over $`S_*\times\mathbb N`$, and apply the universal instruction property. For the resulting $`b`$, let $`D`$ be the union of all $`D_t((b,n))`$ for $`t\in S_*, n\in\mathbb N`$, together with every $`E(p,b)`$ with $`[p]\in S_*`$. The owner switch uses index $`n+1`$ and the signed-test mask index 0. Thus $`D`$ is open with

```math
 \mu(D)\le\sum_{m\ge0}2^{-m}=2<3.
```

Let $`C`$ be the support of $`\nu=\mu|_{D^c}`$. This is a closed subset of $`D^c`$, has positive $`\mu`$-measure, and $`\mu(B\cap C)>0`$ for every real open $`B`$ meeting $`C`$. Indeed $`\nu(C^c)=0`$ since the line has a countable basis, and a neighborhood meeting the support has positive $`\nu`$-measure.

We prove by induction on the ground tags that at every height

```math
 R_t((b,n),s)=L_t\quad(s\in C\cap A_{(b,n)}). \tag{8}
```

Here is the transfer step, also used at $`\top`$. Suppose (8) holds for all earlier ground tags and $`j`$ is a ground stage or $`\top`$. Choose an upper label $`z\in C\cap A_{(b,n+1)}`$. At the top assume its point lies in $`G_N`$. At a ground stage take $`N=0`$. Select a basis element $`B\ni z`$ making $`b`$ active, with $`k=(N,n,B)`$. The chosen witness $`z_b`$ in its slot might differ from $`z`$.

Use

```math
 S=K(b)\cap M_T,\quad H=K_{g_b}\cap M_T,\quad c={\rm code}_S(g_b).
```

Then $`b\in W(j,k,c,H,S)`$. For $`t\in H`$, readiness of the slot in the strengthened sense gives constancy of the owner list on $`B`$ within the upper fiber. Thus the list at $`z_b`$ equals the list at $`z`$, which is $`L_t`$ by the induction hypothesis. Condition (6) holds with the ground pool as the internal pool. The query is internal by (5) and winning by reflection. It therefore has a scheduled representative $`a`$.

For every $`s\in A_{(b,n)}\cap B\cap C`$, the step from $`(x_k(a),z_a)`$ to $`((b,n),s)`$ passes the whole prepared command $`g_a`$. To check this, first consider the signed tests. On $`S`$ a requested sign is also requested by $`g_b`$ by equality of signatures, and is therefore valid on $`B`$ at $`b`$. The ground instruction copies it. Off $`S`$ the sign is forced. Masks are all avoided on $`C`$.

Check the owner restrictions for $`t\in K_{g_a}`$ in increasing order. For $`t\in S`$, (5) gives $`t\in H`$, and hence (7) and the induction hypothesis (8) at the lower point give the two required inclusions in (1). For $`t\notin S`$, the proposal is exactly $`R_t^a`$, the switch exception is avoided, and all earlier conditions in $`g_a`$ have already passed. Preparedness gives equality of the actual lists at that key. This proves the transfer

```math
 A_{(b,n)}\cap B\cap C\ \subseteq\ V_{j,k,a}((b,n)). \tag{9}
```

At a ground stage $`j`$ we have $`x_k(a)\in L_j=P_j(b)`$ by (7). Consequently (9) places each of these labels in $`V_j((b,n))`$, so (2) makes their lists equal to $`L_j`$.

To deduce (8) for *all* lower labels on the support, fix $`s_0\in A_{(b,n)}\cap C`$. Take a real open $`U\ni s_0`$ on which the lower $`j`$-list is constant within that fiber. The set $`U\cap C`$ has positive measure, so choose an upper label $`z\in U\cap C\cap A_{(b,n+1)}`$. Perform the preceding transfer at that $`z`$. The set $`U\cap B\cap C`$ has positive measure since it contains the support point $`z`$ in the relative open neighborhood $`U\cap B`$. Choose a lower label $`s\in U\cap B\cap C\cap A_{(b,n)}`$. Its list is $`L_j`$ by the transfer and equals the list at $`s_0`$ by constancy. This proves (8) without asserting that a dense family of labels alone suffices for arbitrary open sections.

## 8. Common points of the tails and failure of product normality

Apply (9) at the top. For any $`N,n`$ and upper label $`z\in A_{(b,n+1)}\cap C`$ in the section of $`G_N`$, an open $`B\ni z`$ sends every lower label in $`A_{(b,n)}\cap B\cap C`$ into $`G_N`$.

Let $`C_{N,n}`$ be the real closure of the labels in $`A_{(b,n)}\cap C`$ whose points lie outside $`G_N`$. Each closure lies in $`C`$. If the Borel set $`C_{N,n}\setminus C_{N,n+1}`$ had positive measure, it would contain an upper label $`z\in A_{(b,n+1)}`$. This label belongs to $`C`$ and its upper point is in $`G_N`$. Its neighborhood from the preceding paragraph misses all the lower labels defining $`C_{N,n}`$, contrary to closure. Hence the difference is null. As $`C_{N,N}`$ is empty, descending induction yields $`\mu C_{N,0}=0`$. No measurability of the fibers is required. The Borel set

```math
 C\setminus \bigcup_N C_{N,0}
```

has positive measure, so it contains a label in $`A_{(b,0)}`$. The corresponding point lies in every $`G_N`$.

Finally, let $`a_n=1/(n+1)`$ and let $`h`$ denote height on $`X`$. In the product, $`X\times\{0\}`$ is a closed subset of the open set

```math
 O=\bigcup_n\{p:h(p)<n\}\times[0,a_n).
```

Under normality there would be an open $`U\supseteq X\times\{0\}`$ with $`\overline U\subseteq O`$. Then $`G_n=\{p:(p,a_n)\notin\overline U\}`$ is open and contains the tail of height at least $`n`$, since membership in $`O`$ at height at least $`n`$ requires second coordinate smaller than $`a_n`$. At a common point $`p`$ of all these sets the sequence $`(p,a_n)`$ converges to $`(p,0)\in U`$ while staying outside $`\overline U`$. This contradiction completes the proof. $`\square`$

## Checks on possible shortcuts

* A finite space satisfying the separation hypotheses is discrete, and its product with the interval is normal. A countable regular space is Lindelöf and paracompact. There is no informative finite test for the full existence theorem.
* Discrete levels with the raw same-color diagonal from 502 contradict any real injection continuous on them. Choose a pair of disjoint rational intervals separating the labels of heights one and zero in each column, use this countable choice as the color and take the upper inverse-image command. The diagonal at height zero forces the lower label into both intervals. The present transfer uses intersecting label neighborhoods on a common support and never says that one upper label forces the distinct level-zero label in its own column.
* Replacing the locally constant switch by a pointwise valid list would leave (8) unproved. At a boundary point of the validity set one may have no neighborhood where a proposed list is uniformly available. The rational-endpoint approximation prevents this precise obstruction. Removing only a small set independently at each height also fails to guarantee common support. We assigned one injective sequence of exponents to every relevant tag and every height before taking the union.
* Countably many upper commands cannot in general be required simultaneously at one point. Preparation only unites finitely many, and each inductive use of a fresh owner key is strictly earlier. Countable synchronization occurs externally in the instruction table.
