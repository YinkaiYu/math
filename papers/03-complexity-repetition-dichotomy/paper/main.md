# Separated words have complexity at least $3k$

**Yin-Kai Yu**  
*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026

[PDF Edition](main.pdf) · [Online HTML Reader](https://www.yykspace.com/math/papers/03-complexity-repetition-dichotomy/) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)

---

## Abstract

How complex must an infinite word be when long factor repetitions cannot remain close together? We establish a sharp complexity threshold three across arbitrary finite alphabets: every aperiodic infinite word $w$ satisfying the asymptotic separation law $L \le (j - i) + o(j)$ whenever $w[i,i+L) = w[j,j+L)$ ($i < j$) has lower linear subword complexity $\liminf_{k\to\infty} p_w(k)/k \ge 3$. The mechanism is a strongly connected Rauzy-graph contraction: along any stay of length at least $35(p_w(k)+2)$ inside a strongly connected component where $p_w(k+1) - p_w(k) \le 2$, contracting paths through internal $(1,1)$-degree vertices leaves at most four vertices and six arcs, forcing either a direct overlap witness or three edge-disjoint open gaps of total length at most $p_w(k)+2$. This lower bound applies unconditionally to all real algebraic irrationals in every integer base $b \ge 2$, and conditionally to the base $b$ digits and binary differences of $\pi$ under a two-sided Ridout bound. The threshold $3$ is exact already on $\{0,1\}$: the Thue–Morse word has $\liminf_{k\to\infty} p_t(k)/k = 3$, and its $4$-uniform image $0 \mapsto 0001$, $1 \mapsto 0011$ embeds the phase marker $10$ to remain aperiodic and signed-separated while still achieving $\liminf_{k\to\infty} p_x(k)/k = 3$.

Separation also governs global alignment with low-complexity and automatic words. Every separated word maintains uniform $\Omega(\log N)$ Hamming distance from coded words of complexity $p_v(k) \le 2k + A$ ($k \ge k_0$) once $(A, k_0)$ is fixed (including all Rote words) and from coded $D$-letter episturmian words for fixed $D$. Any base $b$ expansion obeying the $b$-smooth Ridout bound achieves uniform $\Omega(\log N)$ Hamming distance across all shift orbit closures and codings of all $243$ normalized three-letter $2$-uniform substitutions, Leech's $13$-uniform word, Chacon, Tribonacci, and each fixed-parameter generalized Prouhet–Thue–Morse word ($k \ge D \ge 2$ or $(k,D) = (2,3)$), as well as every coding of the Baum–Sweet fixed point, while disagreeing infinitely often with every coded fixed point of $6{,}557$ of the $6{,}561$ normalized three-letter $3$-uniform substitutions (including all $72$ column-bijective tables). Conversely, every rectangular $(2g+1) \times (g+1)$ half-block Rudin–Shapiro matrix with row step $2^{m-1}$ and column step $2^m$ has full column rank over $\mathbb{Q}$, obstructing linear half-block annihilators, while a comma-free Hall-block plus $2$-adic ruler ternary word shows that separatedness permits quadratic complexity $\Theta(k^2)$.

**2020 Mathematics Subject Classification.** Primary 68R15; Secondary 11A63, 11J61, 11J82, 11B85.  
**Keywords.** Subword complexity, critical exponent, Rauzy graphs, Ridout's theorem, automatic sequences, Rudin--Shapiro, Thue--Morse.

---

<a id="sec-1"></a>
## 1. Introduction

By the theorem of Morse and Hedlund [[22](#ref-morse-hedlund1938)], an infinite word over a finite alphabet is aperiodic if and only if its subword complexity $p_w(k)$—the number of distinct length $k$ factors—satisfies $p_w(k) \ge k + 1$ for every $k \ge 1$, with equality realized by Sturmian words. What complexity threshold emerges if we exclude not only eventual periodicity, but also any long repetition whose match length substantially exceeds its shift distance near the start of the word? Why does the constant $3$ govern this threshold across every alphabet, and how can a binary word hit $3$ without losing phase synchronization?

This paper answers both questions directly. Along any stay of length at least $35(p_w(k)+2)$ inside a strongly connected component where $p_w(k+1) - p_w(k) \le 2$, contracting paths through internal vertices of indegree and outdegree one leaves a reduced strongly connected multigraph on at most four vertices and six arcs, forcing either an immediate overlap or three edge-disjoint open gaps of total physical length at most $p_w(k) + 2$. At least one gap therefore has length at most $(p_w(k)+2)/3$, yielding a close match of excess $k - (p_w(k)+2)/3$ that vanishes only when $p_w(k) \ge (3 - o(1))k$. Remarkably, already on $\{0,1\}$, mapping Thue–Morse blocks via $h(0) = 0001$ and $h(1) = 0011$ inserts the phase marker $10$ inside every five consecutive letters without creating long direct or complemented overlaps, attaining $\liminf_{k\to\infty} p(k)/k = 3$ while mimicking the $b$-adic carry symmetries of rational approximation.

Formally, call an infinite word $w = (w_n)_{n \ge 0}$ over a finite alphabet $\Sigma$ *separated* if for every $\varepsilon > 0$ there exists $N \ge 1$ such that whenever $0 \le i < j$ and $j \ge N$, every factor match $w[i, i+L) = w[j, j+L)$ satisfies

<a id="eq-1-1"></a>
$$
L \le (j - i) + \varepsilon j. \tag{1.1}
$$

Any word of critical exponent at most $2$ (meaning $L \le j - i$ for all matches, the overlap-free regime pioneered by Thue [[31](#ref-thue1906), [32](#ref-thue1912)]) is separated. On the Diophantine side, consider an irrational real number $x$ and integer base $b \ge 2$ satisfying the *$b$-smooth Ridout bound*: for every $\varepsilon > 0$ there exists $Q_0(\varepsilon) \ge 1$ such that

<a id="eq-1-2"></a>
$$
\left|x - \frac{p}{q}\right| > \frac{b^k}{q^{2+\varepsilon}} \tag{1.2}
$$

for all integers $q \ge Q_0(\varepsilon)$, every $k \ge 0$ with $b^k \mid q$, and all integers $p$. Lemma [2.1](#lemma-2-1) verifies that [(1.2)](#eq-1-2) makes the fractional digit word $d_{x,b}(n) = \lfloor b^{n+1} x \rfloor \bmod b$ both aperiodic and separated, and when $b = 2$ makes the binary difference word $\Delta d_{x,2}(n) = (d_{x,2}(n) + d_{x,2}(n+1)) \bmod 2$ separated as well. By Ridout's theorem [[27](#ref-ridout1958)], condition [(1.2)](#eq-1-2) holds unconditionally for every real algebraic irrational $x = \alpha$ in every base $b \ge 2$ (derived cleanly in Lemma [2.1](#lemma-2-1)), and it holds conditionally for $x = \pi$ under the two-sided Ridout inequality [[34](#ref-yu2026-ridout), Theorem 1.1].

Our first main theorem proves that separation forces $\liminf_{k\to\infty} p_w(k)/k \ge 3$ across every finite alphabet.

<a id="theorem-1-1"></a>
> **Theorem 1.1 (The complexity threshold three).** Let $w$ be an aperiodic separated infinite word over a finite alphabet $\Sigma$. Then
>
> $$
> \liminf_{k \to \infty} \frac{p_w(k)}{k} \ge 3.
> $$
>
> Consequently, for every irrational $x \in \mathbb{R}$ and integer base $b \ge 2$ satisfying [(1.2)](#eq-1-2), the base $b$ digit word $d_{x,b}$ satisfies $\liminf_{k\to\infty} p_{d_{x,b}}(k)/k \ge 3$, and for $b = 2$ its binary difference word satisfies $\liminf_{k\to\infty} p_{\Delta d_{x,2}}(k)/k \ge 3$. In particular, these bounds hold unconditionally for all real algebraic irrationals, and conditionally for $x = \pi$ under [[34](#ref-yu2026-ridout), Theorem 1.1].

Even over $\{0,1\}$, no constant strictly exceeding $3$ can hold, even under *signed separation*, which simultaneously bounds both direct matches and complemented matches $w_{i+t} + w_{j+t} = 1$ (modelling complementary base $b$ expansions with digits $(b-1)$ versus $0$).

<a id="theorem-1-2"></a>
> **Theorem 1.2 (Binary sharpness).** The threshold $3$ in Theorem [1.1](#theorem-1-1) is exact on $\{0,1\}$:
>
> 1. The Thue–Morse word $t \in \{0,1\}^\mathbb{N}$ is aperiodic, overlap-free (hence separated), and satisfies $p_t(2^m + 1) \le 3 \cdot 2^m$ for all $m \ge 1$, giving $\liminf_{k\to\infty} p_t(k)/k = 3$.
>
> 2. Defining $h(0) = 0001$ and $h(1) = 0011$, the $4$-uniform image $x = h(t)$ is aperiodic and signed-separated (with direct matches obeying $L \le (j-i)+7$ and complemented matches obeying $L < 14$), and satisfies $p_x(4 \cdot 2^m) \le 12 \cdot 2^m$ for all $m \ge 1$, so $\liminf_{k\to\infty} p_x(k)/k = 3$.

Beyond lower bounds on complexity, separation and [(1.2)](#eq-1-2) force asymptotic divergence from major classes of low-complexity and morphic words under arbitrary letter codings $\tau : \Sigma_0 \to \Sigma$, measured by the Hamming distance $H_N(w, u) = \#\{0 \le n < N : w_n \ne u_n\}$. Let $\overline{\mathcal{O}}(v_0)$ denote the shift orbit closure of a sequence $v_0$.

<a id="theorem-1-3"></a>
> **Theorem 1.3 (Hamming divergence and morphic exclusions).** 1. **Rote and linear-complexity words.** Fix a separated word $w \in \Sigma^\mathbb{N}$ and parameters $A \ge 0$, $k_0 \ge 1$, and $C \in \mathbb{R}$. There exists $N_0 = N_0(w, A, k_0, C)$ such that for all $N \ge N_0$, every sequence $v$ over a finite alphabet $\Sigma_0$ with $p_v(k) \le 2k + A$ ($k \ge k_0$) and every coding $\tau : \Sigma_0 \to \Sigma$ satisfy $H_N(w, \tau \circ v) \ge C \log N$. In particular, $w$ separates uniformly from every coded Rote sequence.
>
> 2. **Episturmian words.** Fix a separated word $w \in \Sigma^\mathbb{N}$, an alphabet size $D \ge 1$, and $C \in \mathbb{R}$. There exists $N_0 = N_0(w, D, C)$ such that for all $N \ge N_0$, every $D$-letter episturmian word $v$ and every coding $\tau : \{0, \dots, D-1\} \to \Sigma$ satisfy $H_N(w, \tau \circ v) \ge C \log N$.
>
> 3. **Substitutions under the smooth-part bound.** Let $x \in \mathbb{R}$ and $b \ge 2$ satisfy [(1.2)](#eq-1-2), and write $\Sigma_b = \{0, \dots, b-1\}$. For every $C \in \mathbb{R}$: (a) there exists $N_0 = N_0(x, b, C)$ such that $H_N(d_{x,b}, \tau \circ v) \ge C \log N$ holds for all $N \ge N_0$, all $243 = 3^5$ normalized $3$-letter $2$-uniform substitutions ($\sigma(0)_0 = 0$), all $v \in \overline{\mathcal{O}}(\sigma^\omega(0))$, and all $\tau : \{0,1,2\} \to \Sigma_b$; (b) there exists $N_0 = N_0(x, b, C)$ such that $H_N(d_{x,b}, \tau \circ v) \ge C \log N$ holds for all $N \ge N_0$, all $v \in \overline{\mathcal{O}}(v_0)$, and all $\tau$ when $v_0$ is Leech's $13$-uniform word, the binary Chacon word, or the Tribonacci word; (c) for each fixed pair $(k, D)$ ($k \ge D \ge 2$ or $(k,D) = (2,3)$), there exists $N_0 = N_0(x, b, k, D, C)$ such that $H_N(d_{x,b}, \tau \circ v) \ge C \log N$ holds for all $N \ge N_0$, all $v \in \overline{\mathcal{O}}(v_{k,D})$, and all $\tau : \{0, \dots, D-1\} \to \Sigma_b$ for the generalized Prouhet–Thue–Morse word $v_{k,D}$; and (d) there exists $N_0 = N_0(x, b, C)$ such that $H_N(d_{x,b}, \tau \circ v_{\mathrm{BS}}) \ge C \log N$ holds for all $N \ge N_0$ and every coding $\tau : \{0,1\} \to \Sigma_b$ of the Baum–Sweet fixed point $v_{\mathrm{BS}}$. Moreover, among all $6{,}561 = 3^8$ normalized $3$-letter $3$-uniform substitutions ($\sigma(0)_0 = 0$), for each of $6{,}557$ tables (including all $72$ column-bijective tables) and every coding $\tau : \{0,1,2\} \to \Sigma_b$, the expansion $d_{x,b}$ differs infinitely often from $\tau \circ \sigma^\omega(0)$, leaving only the four normalized tables $(012,102,021)$, $(012,102,120)$, $(021,012,201)$, and $(021,210,201)$.

Notice the essential order of quantifiers in Theorem [1.3](#theorem-1-3): fixing $(A, k_0)$ in (1) prevents smuggling arbitrary $N$-prefixes behind large $k_0$, while fixing $(k, D)$ in (3c) prevents matching prefix digits with $D \ge N$. When block structure survives across dyadic or $k$-adic scales, exclusion proceeds via linear block annihilators or Padé filters (Section [5](#sec-5)). By contrast, the classical Rudin–Shapiro sequence $(r(n))_{n \ge 0} \subset \{\pm 1\}$ ($r(n) = (-1)^{c_{11}(n)}$, where $c_{11}(n)$ counts overlapping $11$ pairs in binary) resists all linear half-block annihilators built along stride $2^{m-1}$ rows and shift $2^m$ columns: every such rectangular $(2g+1) \times (g+1)$ matrix has full column rank over $\mathbb{Q}$ at every scale $m \ge 1$ and degree $g \ge 0$.

<a id="theorem-1-4"></a>
> **Theorem 1.4 (All-degree Rudin–Shapiro rank obstruction).** For every integer $m \ge 1$, every $g \ge 0$, and every offset $s \ge 0$, if rational weights $c_0, \dots, c_g \in \mathbb{Q}$ satisfy
>
> $$
> \sum_{v=0}^{g} c_v \, r\bigl(s + j \cdot 2^{m-1} + v \cdot 2^m\bigr) = 0 \qquad \text{for all } 0 \le j \le 2g,
> $$
>
> then $c_0 = \dots = c_g = 0$.

Theorem [1.4](#theorem-1-4) rules out homogeneous rational relations across the sampled $2^{m-1}$-spaced rows and $2^m$-spaced block shifts of Rudin–Shapiro; different row samplings, alternative Padé constructions, and the general Ridout exclusion of Rudin–Shapiro remain open.

Finally, separatedness forces linear complexity at rate at least $3$, yet does not confine complexity to linear growth: by interleaving Hall's ternary squarefree word with a $2$-adic ruler [[6](#ref-brandenburg1983), [23](#ref-nicholson-rampersad2016)] inside a comma-free $18$-uniform code, we obtain an explicit ternary word that remains separated while realizing quadratic complexity $\Theta(k^2)$.

<a id="proposition-1-5"></a>
> **Proposition 1.5 (Quadratic complexity and separation from Hall blocks and a $2$-adic ruler).** Let $h \in \{0,1,2\}^\mathbb{N}$ be Hall's ternary squarefree morphism fixed point ($0 \mapsto 012$, $1 \mapsto 02$, $2 \mapsto 1$), whose complexity satisfies $p_h(n) \le 162n$ for all $n \ge 1$. Define $y \in \{0,1,2,3,4\}^\mathbb{N}$ by concatenating $B(\nu_2(r))$ for $r \ge 1$, where $B(i) = 3 \, h[0,i) \, 4 \, h[0,i)$, and let $z = \sigma(y) \in \{0,1,2\}^\mathbb{N}$ be its comma-free $18$-uniform ternary encoding ($0001$, a five-symbol one-hot indicator in $\{1,2\}^5$ marking $c \in \{0,\dots,4\}$, and suffix $1^9$). Then $y$ is squarefree, $z$ is separated (with every match $z[i,i+L) = z[j,j+L)$ for $i < j$ obeying $L \le (j - i) + 35$), and for all $k \ge 900$,
>
> $$
> \lfloor k / 250 \rfloor^2 \le p_z(k) \le 100 k^2.
> $$

<a id="sec-1-1"></a>
### 1.1. Background and related work

Over $\{0,1\}$, Thue [[31](#ref-thue1906), [32](#ref-thue1912)] constructed overlap-free words via the fixed point of $0 \mapsto 01$, $1 \mapsto 10$, while Brlek [[7](#ref-brlek1989)] evaluated its subword complexity, showing $\liminf_{k\to\infty} p_t(k)/k = 3$ at $k = 2^m + 1$. Brown, Rampersad, Shallit, and Vasiga [[8](#ref-brown-rampersad-shallit-vasiga2006)] studied squares and overlaps in Thue–Morse variants, Allouche, Rampersad, and Shallit [[3](#ref-allouche-rampersad-shallit2009)] investigated decidability, repetitions, and orbit closures for automatic sequences, and Moothathu [[21](#ref-moothathu2012)] linked Eulerian entropy to non-repetitive complexity.

In symbolic dynamics, Rote [[28](#ref-rote1994), Theorem 3] characterized complementation-symmetric binary sequences of complexity $2n$ via the Sturmian property of their first differences, and episturmian words generalize Sturmian words to $D$-letter alphabets via Justin–Pirillo palindromic closure [[19](#ref-justin-pirillo2002)]. Recent advances on critical exponents of balanced and fixed-complexity sequences include Dolce, Dvořáková, and Pelantová [[15](#ref-dolce-dvorakova-pelantova2022)], Dvořáková, Pelantová, Opočenská, and Shur [[17](#ref-dvorakova-opocenska-pelantova-shur2022)], Dvořáková, Opočenská, and Pelantová [[16](#ref-dvorakova-opocenska-pelantova2023)], Shallit and Shur [[30](#ref-shallit-shur2019)], Ollinger and Shallit [[24](#ref-ollinger-shallit2024)], and Currie [[14](#ref-currie2026)]. Our substitution test bed draws from Allouche and Shallit [[4](#ref-allouche-shallit2003)], including Prouhet–Thue–Morse [[25](#ref-prouhet1851)], Leech's $13$-uniform squarefree morphism [[20](#ref-leech1957)], Rudin–Shapiro [[29](#ref-rudin1959)], Baum–Sweet [[5](#ref-baum-sweet1976)], and Chacon [[13](#ref-chacon1969), [18](#ref-ferenczi1995)]. For quadratic complexity with squarefreeness, Nicholson and Rampersad [[23](#ref-nicholson-rampersad2016)] analyzed initial non-repetitive complexity using Brandenburg's $18$-uniform squarefree morphism [[6](#ref-brandenburg1983)].

On the Diophantine side, Ridout's theorem [[26](#ref-ridout1957), [27](#ref-ridout1958)] and quantitative subspace bounds already imply superlinear digit complexity for real algebraic irrationals by Adamczewski and Bugeaud [[1](#ref-adamczewski-bugeaud2007)] (exceeding the linear threshold $3$ for algebraic irrationals), while Adamczewski and Rivoal [[2](#ref-adamczewski-rivoal2009)] proved irrationality-measure bounds for certain automatic numbers. Bugeaud and Kim [[10](#ref-bugeaud-kim2017), [11](#ref-bugeaud-kim2019), [12](#ref-bugeaud-kim2025)] and Bugeaud, Kaneko, and Kim [[9](#ref-bugeaud-kaneko-kim2025)] studied repetition complexity for Sturmian numbers, $e$, and real numbers with $\mu(x) \approx 2$. Building on the base $b$ irrationality exponent $\mu_b(\pi) = 1$ [[33](#ref-yu2026-baseb)] and the conditional two-sided Ridout inequality [[34](#ref-yu2026-ridout), Theorem 1.1], our Rauzy-graph analysis lifts the linear complexity bound from slope $2$ to the sharp threshold $3$ across arbitrary finite alphabets and pairs it with a block-annihilation and Padé calculus separating [(1.2)](#eq-1-2) from low-complexity and morphic families.

<a id="fig-1"></a>

<p align="center">
  <img src="figures/complexity-threshold.svg" alt="Figure 1: Complexity threshold three and surplus-two Rauzy contraction" width="720">
</p>

**Figure 1.** Left: the complexity threshold three separates eventually periodic and linear low-complexity regimes from all aperiodic separated words, with equality achieved on $\{0,1\}$. Right: contracting paths through internal vertices of indegree and outdegree one reduces any surplus $2$ strongly connected Rauzy component to at most $4$ vertices and $6$ arcs, forcing a close repetition witness along any stay of length at least $35(p+2)$.

<a id="sec-1-2"></a>
### 1.2. AI Disclosure

The author discloses that artificial intelligence systems assisted in developing the companion formalization and preparing this manuscript. Specifically, Google Gemini (Neon) and OpenAI's GPT-6.2 Astra assisted in deriving the combinatorial arguments, constructing the Padé and block-annihilation certificates, drafting the Lean 4.36.0 proofs, and preparing and cross-checking the LaTeX exposition and bibliography. Yin-Kai Yu formulated the research problem, directed the automated verification workflow, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work.

<a id="sec-2"></a>
## 2. Separation and the Rauzy Graph Surplus-Two Mechanism

<a id="sec-2-1"></a>
### 2.1. Separation, signed separation, and smooth-part bounds

For an infinite word $w = (w_n)_{n \ge 0}$ over a finite alphabet $\Sigma$, write $w[i, i+L)$ for the factor $w_i w_{i+1} \cdots w_{i+L-1}$ of length $L$, and let $p_w(k)$ count the distinct factors of length $k$ in $w$. An infinite word $w$ is *aperiodic* if for every shift $s \ge 1$ and threshold $M \ge 0$ there exists $n \ge M$ with $w_n \ne w_{n+s}$.

Two factors $w[i, i+L)$ and $w[j, j+L)$ ($i < j$) *match* if $w_{i+t} = w_{j+t}$ for all $0 \le t < L$. Recall from [(1.1)](#eq-1-1) that $w$ is separated if for every $\varepsilon > 0$ there exists $N$ such that every match with $j \ge N$ satisfies $L \le (j-i) + \varepsilon j$; every word with critical exponent at most $2$ (meaning $L \le j - i$ for all matches) satisfies [(1.1)](#eq-1-1). For a binary word $w \in \{0,1\}^\mathbb{N}$, its *binary difference word* is $\Delta w(n) = (w_n + w_{n+1}) \bmod 2$; for an irrational $x \in \mathbb{R}$ and base $b \ge 2$, define the fractional digit word $d_{x,b}(n) = \lfloor b^{n+1} x \rfloor \bmod b \in \{0, \dots, b-1\}$.

First, we check when [(1.2)](#eq-1-2) holds from the two-sided Ridout inequality

<a id="eq-2-1"></a>
$$
\left|x - \frac{p'}{q'}\right| > \frac{s_D(q')}{(q')^{2+\varepsilon'}} \qquad \bigl(q' \ge Q_1(\varepsilon'),\; p' \in \mathbb{Z} \setminus \{0\}\bigr) \tag{2.1}
$$

with $D = \{\ell \text{ prime} : \ell \mid b\}$ and $s_D(n) = \prod_{\ell \in D} \ell^{v_\ell(n)}$ denoting the $D$-smooth part of $n$. Suppose $x \in \mathbb{R}$ is irrational and satisfies [(2.1)](#eq-2-1) for every $\varepsilon' > 0$. Fix $\varepsilon > 0$ and put $\varepsilon' = \varepsilon / 2$. Because $x$ is irrational, there is a positive minimum $m_0 = \min\{|x - p'/q'| : 1 \le q' < Q_1(\varepsilon'),\; p' \in \mathbb{Z}\} > 0$. Now take any integer $q \ge Q_0(\varepsilon) = \max\bigl(Q_1(\varepsilon'),\, \lceil 1/|x| \rceil + 1,\, \lceil (1/m_0)^{1/\varepsilon'} \rceil + 1\bigr)$, any $k \ge 0$ with $b^k \mid q$, and any integer $p$. Since $b^k \mid q$ implies every prime factor of $b^k$ lies in $D$ and divides $q$, we have $b^k \le s_D(q)$. If $p = 0$, then $|x - 0/q| = |x| > 1/q \ge b^k / q^{2+\varepsilon}$ (using $b^k \le q$). If $p \ne 0$, write $g = \gcd(|p|, q) \ge 1$, $p = g p'$, and $q = g q'$. Notice $s_D(q) = s_D(g) s_D(q') \le g \, s_D(q')$:

- If $q' \ge Q_1(\varepsilon')$, then $s_D(g) \le g$ gives $s_D(q') = s_D(q) / s_D(g) \ge s_D(q) / g$, so [(2.1)](#eq-2-1) yields
  $$
  \left|x - \frac{p}{q}\right| = \left|x - \frac{p'}{q'}\right| > \frac{s_D(q')}{(q')^{2+\varepsilon'}} = \frac{g^{2+\varepsilon'} s_D(q)}{s_D(g)\, q^{2+\varepsilon'}} \ge \frac{g^{1+\varepsilon'} s_D(q)}{q^{2+\varepsilon'}} \ge \frac{b^k}{q^{2+\varepsilon}}.
  $$

- If $1 \le q' < Q_1(\varepsilon')$, then $g = q / q' \ge q / Q_1(\varepsilon')$, while $q \ge Q_0(\varepsilon)$ ensures $m_0 > q^{-\varepsilon'} > q^{-1-\varepsilon} \cdot b^k$ (since $b^k \le q$), whence $|x - p/q| \ge m_0 > b^k / q^{2+\varepsilon}$.

For every real algebraic irrational $x = \alpha$, Ridout [[27](#ref-ridout1958)] supplies [(2.1)](#eq-2-1) unconditionally (with $P = \varnothing$), while [[34](#ref-yu2026-ridout), Theorem 1.1] supplies [(2.1)](#eq-2-1) conditionally for $x = \pi$.

<a id="lemma-2-1"></a>
> **Lemma 2.1 (Diophantine separation and binary differences).** Let $x \in \mathbb{R}$ be irrational and $b \ge 2$ satisfy the $b$-smooth Ridout bound [(1.2)](#eq-1-2).
>
> 1. The word $d_{x,b}$ is aperiodic and *signed-separated*: for every $\varepsilon > 0$ there exists $N$ such that for all $0 \le i < j$ with $j \ge N$, both direct matches ($d_{x,b}[i,i+L) = d_{x,b}[j,j+L)$) and complemented matches ($d_{x,b}(i+t) + d_{x,b}(j+t) = b - 1$ for $0 \le t < L$) obey $L \le (j-i) + \varepsilon j$. In particular, $d_{x,b}$ is separated.
>
> 2. When $b = 2$, two factors of length $L$ of $\Delta w$ match at starts $i < j$ if and only if either $w[i, i+L+1)$ and $w[j, j+L+1)$ match directly or they are complemented ($w_{i+t} + w_{j+t} = 1$ for $0 \le t \le L$). Hence $\Delta d_{x,2}$ is also aperiodic and separated.

*Proof.* For (1), if $d_{x,b}$ were eventually periodic with shift $s \ge 1$ from index $M$, then $b^M (b^s - 1) x$ would be an integer, contradicting the irrationality of $x$. Fix $\varepsilon > 0$, put $\eta = \min(1, \varepsilon / 2) < \varepsilon$, and choose $j \ge N$ large enough that $b^{N-1} \ge Q_0(\eta)$ and $(1+\eta)\log_b 2 \le (\varepsilon - \eta) N$. Suppose $0 \le i < j$ and $s = j - i \ge 1$. Write $\{b^n x\} = \sum_{t \ge 0} d_{x,b}(n+t) b^{-t-1} \in [0,1]$. For a direct match $d_{x,b}[i,i+L) = d_{x,b}[j,j+L)$, $|\{b^i x\} - \{b^j x\}| \le b^{-L}$. Setting $p = \lfloor b^j x \rfloor - \lfloor b^i x \rfloor \in \mathbb{Z}$ and $q = b^i(b^s - 1)$ gives $b^i \mid q$, $b^{j-1} \le q < b^j$, and $|qx - p| \le b^{-L}$, so [(1.2)](#eq-1-2) at parameter $\eta$ yields

$$
\frac{b^i}{q^{2+\eta}} < \left|x - \frac{p}{q}\right| \le \frac{1}{q b^L}, \qquad b^{i+L} < q^{1+\eta} < b^{(1+\eta)j},
$$

and hence $L < (j - i) + \eta j < (j - i) + \varepsilon j$. For a complemented match $d_{x,b}(i+t) + d_{x,b}(j+t) = b - 1$ ($0 \le t < L$), we have $\{b^i x\} + \{b^j x\} \in [1 - b^{-L}, 1 + b^{-L}]$ (since any tail remainder is at most $b^{-L}$). Setting $p = \lfloor b^j x \rfloor + \lfloor b^i x \rfloor + 1$ and $q = b^i(b^s + 1) \in [b^j, 2b^j]$ gives $b^i \mid q$ and $|qx - p| \le b^{-L}$, whence

$$
b^{i+L} < q^{1+\eta} \le (2b^j)^{1+\eta} \implies L < (j - i) + \eta j + (1 + \eta)\log_b 2 \le (j - i) + \varepsilon j.
$$

For (2), $(w_{n} + w_{n+1}) \equiv (w_{m} + w_{m+1}) \pmod 2$ is equivalent to $w_{n+1} - w_{m+1} \equiv w_n - w_m \pmod 2$. By induction on $t \le L$, $\Delta w[i,i+L) = \Delta w[j,j+L)$ holds if and only if $w_{j+t} - w_{i+t} \bmod 2$ is a constant $\delta \in \{0, 1\}$, meaning either direct equality ($\delta = 0$) or complementation ($\delta = 1$) of length $L+1$. Applying this to $w = d_{x,2}$ gives separatedness of $\Delta d_{x,2}$, and aperiodicity follows from that of $d_{x,2}$ because any eventual period $s$ of $\Delta d_{x,2}$ makes $d_{x,2}$ eventually periodic with period $2s$. $\square$

<a id="sec-2-2"></a>
### 2.2. Surplus-two multigraphs and gap witnesses

For any word $w \in \Sigma^\mathbb{N}$ and length $k \ge 0$, the *Rauzy graph* $G_k$ has vertex set $V_k = \{w[i, i+k) : i \ge 0\}$ of cardinality $p_w(k)$ and directed edge set $E_k = \{w[i, i+k+1) : i \ge 0\}$ of cardinality $p_w(k+1)$, where edge $e = w[i, i+k+1)$ leaves $w[i, i+k)$ and enters $w[i+1, i+k+1)$. The infinite walk $v_t = w[t, t+k)$, $e_t = w[t, t+k+1)$ traverses $G_k$. Every vertex in an infinite word has $\mathrm{outdeg}_{G_k}(v) \ge 1$, and every directed walk enters each strongly connected component (SCC) along at most one contiguous interval because leaving an SCC prevents returning to it.

<a id="lemma-2-2"></a>
> **Lemma 2.2 (Reduced multigraph gap witness).** Let $G = (V, E)$ be a finite strongly connected directed multigraph with $|V| \ge 1$, branching surplus $|E| - |V| \le 2$, and every vertex having $(\mathrm{indeg}(v), \mathrm{outdeg}(v)) \ne (1,1)$ (except possibly when $|V| = 1$). Then $|V| \le 4$ and $|E| \le 6$. Moreover, every directed walk $(v_0, e_0, v_1, \dots, e_{T-1}, v_T)$ of length $T \ge 32$ in $G$ contains a *gap witness*: either
>
> (a) indices $a < b \le 32$ and $h \le a$ with $b - h \le a$, $v_a = v_b$, and $e_{a-1-t} = e_{b-1-t}$ for $0 \le t < h$; or
>
> (b) three triples $(a_r, b_r, h_r)$ ($r = 1, 2, 3$) with $a_r < b_r \le 32$, $h_r \le a_r < b_r - h_r$, $v_{a_r} = v_{b_r}$, $e_{a_r-1-t} = e_{b_r-1-t}$ for $0 \le t < h_r$, such that the three open gap segments $J_r = \{t : a_r \le t < b_r - h_r\}$ are each internally edge-distinct and mutually share no edge ($\{e_t : t \in J_r\}$ pairwise disjoint).

*Proof.* Because $G$ is strongly connected and $|V| \ge 1$, the first conclusion $|V| \le 4$ and $|E| \le 6$ is immediate when $|V| = 1$ (since $|E| \le |V| + 2 = 3$). When $|V| = 1$ and $|E| = 0$, the edgeless graph admits no walk of length $T \ge 32$, so the second claim holds vacuously; we therefore assume $|E| \ge 1$ henceforth. Every vertex in a strongly connected multigraph with $|E| \ge 1$ has $\mathrm{indeg}(v) \ge 1$ and $\mathrm{outdeg}(v) \ge 1$. When $|V| \ge 2$, $(\mathrm{indeg}(v), \mathrm{outdeg}(v)) \ne (1,1)$ implies $\mathrm{indeg}(v) + \mathrm{outdeg}(v) \ge 3$ for every $v \in V$. Summing over $v \in V$ yields $3|V| \le 2|E| \le 2|V| + 4$, hence $|V| \le 4$ and $|E| \le 6$. Ordering vertices by non-increasing out-degree restricts the adjacency-count matrix $(a_{uv})$ (with row sums $\mathrm{outdeg}(u) \ge 1$, column sums $\mathrm{indeg}(v) \ge 1$, strong connectivity, and $\sum_{u,v} a_{uv} \le |V| + 2$) to exactly $34$ matrices: $3$ for $|V|=1$, $7$ for $|V|=2$, $12$ for $|V|=3$, and $12$ for $|V|=4$. Quotienting by vertex permutations leaves $19$ canonical isomorphism classes $M_0, \dots, M_{18}$ grouped by $(|V|, |E|)$ as $3$ types for $|V|=1$, $6$ types for $|V|=2$, $6$ types for $|V|=3$, and $4$ types for $|V|=4$ (Table [1](#tab-1)).

Because any gap witness inside a prefix of length $T_0 \le 32$ remains a witness for any extension of the walk, we test each canonical multigraph $M_m$ ($0 \le m \le 18$) and every start vertex $v_0$ via finite depth-first extension up to step $T = 32$ using the following deterministic pruning rule. Suppose the walk has been extended to $(v_0, e_0, \dots, e_{t-1}, v_t)$ ($1 \le t \le 32$). For each earlier visit $0 \le a < t$ with $v_a = v_t$, let $h \le a$ be the maximal integer such that $e_{a-1-r} = e_{t-1-r}$ for all $0 \le r < h$. If $t - h \le a$, terminate and prune this branch immediately with overlap witness (a) given by $(a, t, h)$. Otherwise $a < t - h$; test whether the open gap edge slice $S(a, t, h) = \{e_s : a \le s < t - h\}$ consists of pairwise distinct edges, and if so add $(a, t, h, S(a, t, h))$ to the accumulated list of recorded edge-distinct gap triples. Whenever three accumulated triples have pairwise disjoint edge sets $S_1 \sqcup S_2 \sqcup S_3$, terminate and prune immediately with triple-gap witness (b). Since at most $6$ distinct edges exist, at any step no walk without witness (a) can defer three disjoint minimal cycle returns beyond a bounded depth: finite backtracking terminates with zero unpruned leaves at depth $\le 4$ across all $|V|=1$ graphs, depth $\le 16$ across $|V|=2$, depth $\le 24$ across $|V|=3$, and depth $\le 32$ across $|V|=4$ (Table [1](#tab-1)), proving Lemma [2.2](#lemma-2-2). $\square$

<a id="tab-1"></a>

**Table 1.** Exact census of all $19$ canonical strongly connected reduced multigraphs ($|E|-|V| \le 2$) and maximum DFS pruning depths verified in Lemma [2.2](#lemma-2-2).

| $\lvert V\rvert$ | Canonical adjacency matrices $M_0, \dots, M_{18}$ | $\lvert E\rvert$ | Classes | Max steps |
| --- | --- | --- | --- | --- |
| $1$ | $[[1]],\ [[2]],\ [[3]]$ | $1,2,3$ | $3$ | $4$ |
| $2$ | $[[0,2],[1,0]],\ [[0,3],[1,0]],\ [[1,2],[1,0]],\ [[0,2],[1,1]],\ [[0,2],[2,0]],\ [[1,1],[1,1]]$ | $3,4$ | $6$ | $16$ |
| $3$ | $[[0,1,2],[1,0,0],[0,1,0]],\ [[0,0,2],[1,0,1],[0,1,0]],\ [[0,0,2],[1,1,0],[0,1,0]],$ | $5$ | $6$ | $24$ |
|  | $[[0,0,2],[2,0,0],[0,1,0]],\ [[0,1,1],[0,1,1],[1,0,0]],\ [[0,1,1],[1,0,1],[0,1,0]]$ |  |  |  |
| $4$ | $[[0,0,0,2],[0,0,2,0],[1,0,0,0],[0,1,0,0]],\ [[0,0,0,2],[1,0,1,0],[0,1,0,0],[0,0,1,0]],$ | $6$ | $4$ | $32$ |
|  | $[[0,0,1,1],[0,0,1,1],[0,1,0,0],[1,0,0,0]],\ [[0,0,1,1],[1,0,0,1],[0,1,0,0],[0,0,1,0]]$ |  |  |  |

<a id="sec-2-3"></a>
### 2.3. Proof of Theorem [1.1](#theorem-1-1)

We convert the surplus $2$ graph witness into an explicit factor-match lower bound on any low-complexity step $(k, k+1)$.

<a id="proposition-2-3"></a>
> **Proposition 2.3 (Window match from low complexity).** Let $w$ be an infinite word over a finite alphabet $\Sigma$, and let $k, A \ge 0$ satisfy $p_w(k+1) \le p_w(k) + 2$. Put $p = p_w(k)$. Then there exist indices $i, j, L$ with
>
> $$
> A \le i < j, \qquad j + L \le A + 110(p + 2) + k, \qquad j - i \le 32(p + 2),
> $$
>
> such that $w[i, i+L) = w[j, j+L)$ and
>
> <a id="eq-2-2"></a>
> $$
> 3L + (p + 2) \ge 3\bigl((j - i) + k\bigr). \tag{2.2}
> $$

*Proof.* Consider the Rauzy walk $(v_t, e_t)_{t \ge 0}$ in $G_k$ on the window $[A, A + 110(p+2))$. Because no directed walk can return to an SCC once it has left it, the walk visits at most $p$ distinct SCCs and therefore traverses at most $p - 1$ inter-SCC edges along the window. Consider any SCC $C$ in which the walk takes at least one internal step and subsequently exits to another SCC via an exit edge out of some vertex $u \in V_C$. Every vertex of an SCC with at least one internal edge has an outgoing edge within $C$, so $u$ possesses both an edge inside $C$ and an inter-SCC exit edge, contributing $\mathrm{outdeg}_{G_k}(u) - 1 \ge 1$ to the global out-degree surplus

$$
\sum_{v \in V_k} \bigl(\mathrm{outdeg}_{G_k}(v) - 1\bigr) = |E_k| - |V_k| \le 2.
$$

Hence at most $2$ exited SCCs, together with at most $1$ terminal unexited SCC, contribute internal steps—at most $3$ SCCs in all. Removing the at most $p - 1$ inter-SCC transition edges leaves at least $110(p+2) - (p-1) = 109p + 221 > 3 \cdot 35(p+2)$ internal steps divided among at most $3$ maximal contiguous intra-SCC stays. By pigeonhole, some contiguous subwalk $[s_C, e_C) \subseteq [A, A + 110(p+2))$ of length $e_C - s_C \ge 35(p + 2)$ lies wholly inside a single SCC $C = (V_C, E_C)$ of $G_k$. Since every vertex outside $C$ has $\mathrm{outdeg}_{G_k}(v) \ge 1$, the subgraph $C$ inherits branching surplus

$$
|E_C| - |V_C| \le |E_k| - |V_k| \le 2,
$$

with $|V_C| \le p$ and $|E_C| \le p + 2$.

If every vertex of $C$ has $\mathrm{outdeg}_C(v) = 1$, then $C$ is a single directed cycle of length $|V_C| \le p$ and the walk on $[s_C, e_C)$ is purely periodic: picking a vertex repeat $v_a = v_b$ with $s_C \le a < b \le s_C + p$ makes edges agree for $e_C - b$ steps, giving a match between $i = a$ and $j = b$ of length $L = k + (e_C - b)$ at gap $j - i = b - a \le p \le 32(p+2)$ and right endpoint $j + L = e_C + k \le A + 110(p+2) + k$. Since $b \le s_C + p$ and $e_C - s_C \ge 35(p+2)$, we have $L \ge k + (j - i)$, so [(2.2)](#eq-2-2) holds immediately.

Otherwise, $C$ contains at least one vertex with $\mathrm{indeg}_C \ge 2$ or $\mathrm{outdeg}_C \ge 2$. Contract every maximal path of non-branching vertices ($\mathrm{indeg}_C = \mathrm{outdeg}_C = 1$) into single reduced arcs; the resulting reduced multigraph $G_{\mathrm{red}} = (V_{\mathrm{red}}, E_{\mathrm{red}})$ is strongly connected with $|E_{\mathrm{red}}| - |V_{\mathrm{red}}| = |E_C| - |V_C| \le 2$ and has no vertex of $(\mathrm{indeg}, \mathrm{outdeg}) = (1, 1)$. Each reduced arc has original edge length $\ell(e) \ge 1$, and summing over all reduced arcs gives $\sum_{e \in E_{\mathrm{red}}} \ell(e) = |E_C| \le p + 2$. Along $[s_C, e_C)$ of length $\ge 35(p+2)$, we discard both the initial partial reduced arc (ending at the first reduced vertex $\tau_0 < s_C + (p+2)$) and the final partial reduced arc (starting at the last reduced vertex inside $[s_C, e_C)$). Because every reduced arc has length at most $|E_C| \le p + 2$, at least $32$ complete reduced arcs lie consecutively inside $[s_C, e_C)$, with reduced-vertex positions $s_C \le \tau_0 < \tau_1 < \dots < \tau_{32} < e_C$ satisfying $\tau_{32} - \tau_0 \le 32(p + 2)$.

Applying Lemma [2.2](#lemma-2-2) to this $32$-arc walk produces either:

- Case (a): a single witness $(a, b, h)$ with $b - h \le a < b \le 32$. Putting $i = \tau_{a-h}$ and $j = \tau_{b-h}$, the matching reduced arcs on $[a-h, a)$ and $[b-h, b)$ have identical physical length $\tau_a - \tau_{a-h} = \tau_b - \tau_{b-h}$ and end at the shared Rauzy vertex $v_{\tau_a} = v_{\tau_b}$ of length $k$. This yields a factor match of length $L = k + (\tau_a - \tau_{a-h}) = k + (\tau_b - \tau_{b-h})$, satisfying $j + L = \tau_b + k \le \tau_{32} + k < e_C + k \le A + 110(p+2) + k$ and $j - i \le \tau_{32} - \tau_0 \le 32(p+2)$. Since $\tau_{b-h} \le \tau_a$, we have $L \ge k + (j - i)$, so [(2.2)](#eq-2-2) holds immediately.

- Case (b): three triples $(a_r, b_r, h_r)$ ($r = 1, 2, 3$) whose open gap segments $J_r = [a_r, b_r - h_r)$ traverse mutually disjoint reduced arcs. Since every reduced arc of length $\ell(e)$ contributes at most once across $J_1 \sqcup J_2 \sqcup J_3$, the physical gap distances $g_r = \tau_{b_r - h_r} - \tau_{a_r}$ satisfy
  $$
  g_1 + g_2 + g_3 \le \sum_{e \in E_{\mathrm{red}}} \ell(e) = |E_C| \le p + 2.
  $$
  Hence at least one $r \in \{1, 2, 3\}$ satisfies $3 g_r \le p + 2$. Setting $i = \tau_{a_r - h_r}$, $j = \tau_{b_r - h_r}$, and $L = k + (\tau_{a_r} - \tau_{a_r - h_r}) = k + (\tau_{b_r} - \tau_{b_r - h_r})$ yields a match $w[i, i+L) = w[j, j+L)$ with $j + L = \tau_{b_r} + k \le \tau_{32} + k < A + 110(p+2) + k$, $j - i \le \tau_{32} - \tau_0 \le 32(p+2)$, and $j - i = (\tau_{a_r} - \tau_{a_r - h_r}) + g_r = (L - k) + g_r$, so $3L + (p+2) \ge 3L + 3g_r = 3((j-i) + k)$, proving [(2.2)](#eq-2-2). $\square$

*Proof of Theorem [1.1](#theorem-1-1).* Let $w$ be aperiodic and separated, and fix $0 < \delta \le 1$. Put $\delta_1 = \delta / 2$ and $\varepsilon = \delta_1 / 3000$, and choose $N_0$ from separatedness [(1.1)](#eq-1-1). Because $w$ is aperiodic, each of the finitely many pairs $0 \le i < j < N_0$ has a finite maximum match length; let $L_{\mathrm{fin}}$ bound all such matches. Choose $K_1 > 12(L_{\mathrm{fin}} + 1000)/\delta_1$.

Suppose first that some $k \ge K_1$ satisfies $p_w(k+1) \le p_w(k) + 2$ and $p_w(k) \le (3 - \delta_1)k$. Put $p = p_w(k)$. Applying Proposition [2.3](#proposition-2-3) with $A = 0$ produces $0 \le i < j$ with $j + L \le 110(p + 2) + k$, $w[i,i+L) = w[j,j+L)$, and $3L + (p+2) \ge 3((j-i) + k)$. Using $p + 2 \le (3-\delta_1)k + 2 \le 3k$, we have $j < 331k$ and

$$
L - (j - i) \ge k - \frac{p+2}{3} \ge \frac{\delta_1 k - 2}{3}.
$$

If $j < N_0$, then $L \le L_{\mathrm{fin}}$, contradicting $L \ge L - (j - i) \ge (\delta_1 k - 2)/3 > L_{\mathrm{fin}}$ for $k \ge K_1$. If $j \ge N_0$, then separatedness gives $L - (j - i) \le \varepsilon j < (\delta_1 / 3000) \cdot 331 k < (\delta_1 k - 2)/3$, again a contradiction. Hence whenever $k \ge K_1$ satisfies $p_w(k) \le (3 - \delta_1)k$, necessarily $p_w(k+1) \ge p_w(k) + 3$.

Put $K_2 = \max\bigl(K_1,\, \lceil 3K_1 / \delta_1 \rceil,\, \lceil 6 / \delta \rceil\bigr)$, and let $k \ge K_2$. If $p_w(m) \le (3 - \delta_1)m$ held for every $m \in [K_1, k]$, then since $p_w(K_1) \ge 1$ and $k \ge 3 K_1 / \delta_1$ implies $3(k - K_1) \ge (3 - \delta_1)k$, summing $p_w(m+1) - p_w(m) \ge 3$ over $K_1 \le m < k$ would yield $p_w(k) \ge p_w(K_1) + 3(k - K_1) \ge 1 + (3 - \delta_1)k > (3 - \delta_1)k$, a strict contradiction. Thus there is a largest index $m_0 \in [K_1, k]$ with $p_w(m_0) > (3 - \delta_1)m_0$. If $m_0 = k$, then $p_w(k) > (3 - \delta_1)k > (3 - \delta)k$. If $m_0 < k$, then $p_w$ being nondecreasing gives $p_w(m_0 + 1) \ge p_w(m_0) > (3 - \delta_1)(m_0 + 1) - 3$, and every step $m \in [m_0 + 1, k - 1]$ satisfies $p_w(m) \le (3 - \delta_1)m$ and thus $p_w(m+1) - p_w(m) \ge 3$, so

$$
\begin{aligned}
p_w(k) &\ge p_w(m_0 + 1) + 3(k - m_0 - 1) \\
&> (3 - \delta_1)(m_0 + 1) - 3 + 3(k - m_0 - 1) \ge (3 - \delta_1)k - 3 \ge (3 - \delta)k.
\end{aligned}
$$

Hence $\liminf_{k\to\infty} p_w(k)/k \ge 3$. Combining this with Lemma [2.1](#lemma-2-1) yields the unconditional bounds for real algebraic irrationals and, under [[34](#ref-yu2026-ridout), Theorem 1.1], the conditional bounds for $d_{\pi,b}$ and $\Delta d_{\pi,2}$. $\square$

<a id="sec-3"></a>
## 3. Binary Sharpness and Quadratic Upper Complexity

<a id="sec-3-1"></a>
### 3.1. Proof of Theorem [1.2](#theorem-1-2)

*Proof of Theorem [1.2](#theorem-1-2).* (1) Let $t \in \{0,1\}^\mathbb{N}$ be the Thue–Morse word ($t_0 = 0$, $t_{2n} = t_n$, $t_{2n+1} = 1 - t_n$). A classic theorem of Thue [[32](#ref-thue1912)] states that $t$ is overlap-free, i.e., for every $s \ge 1$ and $i \ge 0$ some $u \le s$ satisfies $t_{i+u} \ne t_{i+s+u}$. To verify this directly, note first that $t$ contains no cube $t_n = t_{n+1} = t_{n+2}$, because every block $\{2r, 2r+1\}$ is either $01$ or $10$ so consecutive elements at $\{2r, 2r+1\}$ cannot be equal. Suppose for contradiction that $t$ had an overlap $t[i, i+s+1) = t[i+s, i+2s+1)$ with minimal shift $s \ge 1$. If $s = 1$, then $t_i = t_{i+1} = t_{i+2}$ is a cube, impossible. If $s > 1$ is odd, then either $t[i, i+s+1)$ strictly alternates ($t_{i+r} \ne t_{i+r+1}$ for all $0 \le r < s$), forcing $t_{i+s} = 1 - t_i \ne t_i$ and contradicting $t_i = t_{i+s}$, or else $t_{i+r} = t_{i+r+1}$ holds for some $0 \le r < s$; then $t_{i+r+s} = t_{i+r+s+1}$ as well, forcing both $i+r$ and $i+r+s$ to be odd (as even-started adjacent pairs differ) and hence $s$ to be even, contradiction. Thus $s = 2q$ is even ($q \ge 1$). Sampling the overlap equality $t_{i+u'} = t_{i+2q+u'}$ along the even steps $u' = 2u$ ($0 \le u \le q$, all obeying $2u \le s$): if $i = 2k$ is even, then $t_{k+u} = t_{2(k+u)} = t_{2(k+q+u)} = t_{k+q+u}$; if $i = 2k+1$ is odd, then $1 - t_{k+u} = t_{2(k+u)+1} = t_{2(k+q+u)+1} = 1 - t_{k+q+u}$, again giving $t_{k+u} = t_{k+q+u}$ for all $0 \le u \le q$. In both parities, $t$ has an overlap of shift $q < s$, contradicting minimality. Overlap-freeness directly gives critical exponent at most $2$ (hence separatedness), and $t$ is aperiodic because any eventual period would create overlaps. For the complexity upper bound (yielding Brlek's bound $p_t(2^m + 1) \le 3 \cdot 2^m$ [[7](#ref-brlek1989)] directly on paper): first, $p_t(3) \le 6$ because $t$ avoids $000$ and $111$; next, for every $n \ge 1$, any length $(2n+1)$ factor $t[i, i+2n+1)$ is uniquely determined by $i \bmod 2$ and the $n+1$ parent letters $t_{\lfloor i/2 \rfloor}, \dots, t_{\lfloor i/2 \rfloor + n}$ (since each parent bit $t_r$ produces $(t_r, 1 - t_r)$ at positions $(2r, 2r+1)$), giving $p_t(2n+1) \le 2\,p_t(n+1)$. Iterating from $m = 1$ yields $p_t(2^m + 1) \le 3 \cdot 2^m$ for all $m \ge 1$, so $\liminf_{k\to\infty} p_t(k)/k \le 3$; Theorem [1.1](#theorem-1-1) supplies equality.

(2) Consider the $4$-uniform binary morphism $h(0) = 0001$, $h(1) = 0011$, and set $x = h(t)$.

- Direct matches: inside every $4$-block $00 t_k 1$, phase $0$ and phase $1$ equal $0$, while phase $3$ equals $1$. Consequently, the two-letter factor $10$ occurs at index $n$ of $x$ *if and only if* $n \equiv 3 \pmod 4$, and every five consecutive letters contain $10$ (since any five-letter window includes a position $\equiv 3 \pmod 4$ together with its right neighbor). Any match $x[i, i+L) = x[j, j+L)$ ($i < j$) with $L \ge 8$ covers a shared occurrence of $10$ within its first five symbols, forcing $i \equiv j \pmod 4$. Setting $m_0 = \lceil (i-2)/4 \rceil$ and $b - a = (j - i)/4 \ge 1$, the indices $4(m_0 + u) + 2 \in [i, i+L)$ for $0 \le u < \lfloor L/4 \rfloor$ recover $\lfloor L/4 \rfloor$ consecutive matching bits of $t$ starting at $m_0$ and $m_0 + (b - a)$. Since $t$ is overlap-free, $\lfloor L/4 \rfloor \le b - a$, so $L \le 4(b-a) + 3 = (j - i) + 3 \le (j - i) + 7$; when $L < 8$, $L \le 7 < (j - i) + 7$ trivially. Hence $x$ is separated, and any eventual period $s$ of $x$ preserves occurrences of $10$ and thus satisfies $4 \mid s$, inducing an eventual period $s/4$ of $t$ and contradicting aperiodicity of $t$.

- Complemented matches: suppose $x_{i+u} + x_{j+u} = 1$ for $0 \le u < L$, and assume $L \ge 14$. Put $k = \lceil i/4 \rceil$; then $4k + 2$, $4(k+1) + 2$, and $4(k+2) + 2$ all satisfy $4(k+2) + 2 < i + 14$, so the three consecutive triples $[4(k+r), 4(k+r)+3)$ ($r = 0, 1, 2$) lie inside $[i, i+14)$. Because $t$ contains no cube $111$, at least one $r \in \{0,1,2\}$ has $t_{k+r} = 0$, placing $000$ inside $x[i, i+14)$ and therefore $111$ inside $x[j, j+14)$. Yet every $4$-block of $x$ begins with $00$ at phases $\{0,1\}$, so $x$ never contains $111$, contradiction. Thus $L < 14$, and $x$ is signed-separated.

- Complexity upper bound: every factor of $x$ of length $4 \cdot 2^m$ is determined by its starting phase modulo $4$ together with the covering Thue–Morse factor of length $2^m + 1$. Consequently $p_x(4 \cdot 2^m) \le 4 \, p_t(2^m + 1) \le 12 \cdot 2^m$ for all $m \ge 1$, giving $\liminf_{k\to\infty} p_x(k)/k \le 3$, and hence equality $3$ by Theorem [1.1](#theorem-1-1). $\square$

<a id="sec-3-2"></a>
### 3.2. Proof of Proposition [1.5](#proposition-1-5)

*Proof of Proposition [1.5](#proposition-1-5).* We verify linear complexity of $h$, squarefreeness and quadratic complexity of $y$, and separation plus quadratic complexity of $z$.

*Step 1: Linear complexity of Hall's word.* Assign letter weights $\mu(0) = 3$, $\mu(1) = 2$, $\mu(2) = 1$, extending additively to finite words. Because $\mu(\phi(c)) = 2\mu(c)$ for $c \in \{0,1,2\}$, iterating yields $\mu(\phi^m(c)) = 2^m \mu(c)$, whence $2^m \le 3|\phi^m(c)|$ and $|\phi^m(c)| \le 3 \cdot 2^m$. Given $n \ge 1$, pick $m$ minimal with $3n \le 2^m$ (so $2^m < 6n$ and $|\phi^m(c)| \ge n$ for all $c$). Every factor of length $n$ in $h$ lies inside two adjacent level $m$ blocks $\phi^m(c_1)\phi^m(c_2)$, giving at most $9$ pairs $(c_1, c_2)$ and at most $|\phi^m(c_1)| < 18n$ starting offsets each, so $p_h(n) \le 162n$. Note that Hall's word $h$ is squarefree [[32](#ref-thue1912), [23](#ref-nicholson-rampersad2016)].

*Step 2: Squarefreeness of $y$.* First observe that the $2$-adic valuation sequence $(\nu_2(r))_{r \ge 1}$ is squarefree: on any finite nonempty integer interval $[a, b)$, if the maximum valuation $M = \max_{a \le r < b} \nu_2(r)$ occurred at two integers $u < v$, writing $u = 2^M(2p+1)$ and $v = 2^M(2q+1)$ with $p < q$ would place $c = 2^M \cdot 2(p+1) \in (u, v) \subseteq [a, b)$ with $\nu_2(c) \ge M+1$, impossible; hence no factor $[i, i+L) = [i+L, i+2L)$ can preserve a maximum inside $[i, i+2L)$. Now suppose $y = \prod_{r \ge 1} B(\nu_2(r))$ contained a square $U U$ ($|U| \ge 1$). Because markers $3, 4$ strictly alternate along $y$, $U$ cannot contain zero markers (else $UU$ lies inside one $h[0, i)$, contradicting squarefreeness of $h$) and cannot contain exactly one marker (else $UU$ has two consecutive $3$s or two consecutive $4$s). If $U$ contains one $3$ and one $4$ (at offsets $p \ne q$ in $U$), then for $p < q$ the interval between the two $3$s spans one complete block $B(i)$ of length $|U| = 2i + 2$ while the adjacent block $B(j)$ begins with $3 h[0, i) 4$, forcing $j = i$ and contradicting $\nu_2(r) \ne \nu_2(r+1)$; for $q < p$, comparing $3$-to-3 and $4$-to-4 distances yields $2j + 2 = |U| = i + j + 2$, again forcing $j = i$. Otherwise $U$ contains $s \ge 2$ occurrences of $3$, say at offsets $0 \le p_0 < p_1 < \dots < p_{s-1} < |U|$, with $p_0$ beginning block $B(\nu_2(r))$. If $p_0 = 0$, $U = B(\nu_2(r)) \cdots B(\nu_2(r+s-1))$ immediately creates an $s$-square in $\nu_2$. If $p_0 > 0$, then the start of $U$ lies strictly inside $B(\nu_2(r-1))$ ($r \ge 2$) while $p_0$ begins $B(\nu_2(r))$, the interior blocks satisfy $\nu_2(r+t) = \nu_2(r+s+t)$ ($0 \le t \le s-2$), and the wrap-around block $B(k)$ ($k = \nu_2(r+s-1)$) spanning $[p_{s-1}, p_0 + |U|)$ splits into a prefix of length $L_1 = |U| - p_{s-1}$ and suffix of length $p_0$ ($L_1 + p_0 = 2k+2$). Because marker $4$ sits at offset $k+1$ inside $B(k)$, either $L_1 > k+1$ (placing $4$ at offset $k+1$ in $B(\nu_2(r+2s-1))$, forcing $\nu_2(r+2s-1) = k$ and an $s$-square in $\nu_2$ starting at $r$), or $p_0 \ge k+1$ (placing $4$ at distance $k+1$ before $p_0$ inside $B(\nu_2(r-1))$, forcing $\nu_2(r-1) = k$ and an $s$-square starting at $r-1$). Both contradict squarefreeness of $\nu_2$, so $y$ is squarefree.

*Step 3: Quadratic complexity of $y$.* For the lower bound ($n \ge 48$), consider pairs $(i, \ell)$ with $\lfloor n/4 \rfloor + 2 \le i < \lfloor n/3 \rfloor$ and $0 \le \ell \le \lfloor n/4 \rfloor$. Each block $B(i)$ appears at index $r = 2^i$ ($\nu_2(2^i) = i$). Starting a window of length $n$ at offset $i + 1 - \ell$ inside $B(i)$ (at marker $4$ when $\ell = 0$, and at $h_{i-\ell}$ in the first half when $\ell \ge 1$) captures letters in $\{0,1,2\}$ on $[0, \ell)$, marker $4$ at index $\ell$, letters in $\{0,1,2\}$ on $[\ell+1, \ell+i]$, and marker $3$ at index $\ell + i + 1 < n$ (starting the next block $B(0)$ at $r = 2^i + 1$). The positions of $4$ and $3$ recover $\ell$ and $i$ injectively, giving at least $(\lfloor n/3 \rfloor - \lfloor n/4 \rfloor - 2)(\lfloor n/4 \rfloor + 1) \ge \lfloor n/12 \rfloor^2$ distinct factors of length $n$ in $y$.

For the upper bound ($n \ge 2$), choose $m \ge 1$ minimal with $2^m \ge n$ (so $2^{m-1} < n \le 2^m < 2n$). Define the spacer $S_m = \prod_{r=1}^{2^m - 1} B(\nu_2(r))$ ($S_0$ empty); since $S_{m+1} = S_m B(m) S_m$, induction gives $|S_m| = 4 \cdot 2^m - 2m - 4$, so $n \le 2^m \le |S_m| < 8n$. Because large blocks $B(\nu_2(q \cdot 2^m))$ ($q \ge 1$, $\nu_2 \ge m$) are separated by copies of $S_m$ of length $\ge n$, every factor of length $n$ in $y$ overlaps at most one large block $B(i)$ ($i \ge m$) flanked by $S_m$, falling into five cases: (i) inside $S_m B(i) S_m$ with $i < n$ (at most $n(10n+2)$ factors); (ii) straddling $S_m$ and $3\, h[0, i)$ for $i \ge n$ (at most $8n + 1$ offsets, since $h[0, i)$ agrees with the prefix of $h$); (iii) wholly inside the left or right copy of $h[0, i)$ (at most $p_h(n)$ factors); (iv) straddling the center $4$ between a suffix of $h[0, i)$ and a prefix of $h[0, n)$ (at most $n \cdot p_h(n)$ factors); or (v) straddling the right end of $h[0, i)$ and $S_m$ (at most $n \cdot p_h(n)$ factors). Summing gives $p_y(n) \le n(10n+2) + (8n+1) + (2n+1)p_h(n) \le 500n^2$ for all $n \ge 2$.

*Step 4: Comma-free $18$-uniform coding $z = \sigma(y)$.* Encode each letter $c \in \{0, 1, 2, 3, 4\}$ by the word $\sigma(c)$ of length $18$ beginning with $0001$, followed by the five-bit one-hot indicator at indices $4, \dots, 8$ ($1$ at $4+c$ and $2$ elsewhere), and ending with $1^9$. Since $0$ appears exclusively at codeword offsets $0, 1, 2$, the factor $000$ occurs at index $n$ of $z$ if and only if $n \equiv 0 \pmod{18}$. Every match $z[i,i+L) = z[j,j+L)$ ($i < j$) with $L \ge 21$ covers a shared occurrence of $000$ within its first $20$ symbols (even if the window begins at codeword phase $1$, the next $000$ occupies window offsets $17, 18, 19$), forcing $i \equiv j \pmod{18}$. Writing $i = 18a + r$ and $j = 18b + r$ ($a < b, 0 \le r < 18$), the match spans at least $L_y = \lfloor (L - 17)/18 \rfloor$ complete aligned codewords matching in $y$, so squarefreeness of $y$ gives $L_y \le b - a$ and $L \le 18(b-a) + 35 = (j-i) + 35$ (which holds for $L < 21$ as well). Hence $z$ is separated. Finally, for $k \ge 900$, $n = \lfloor k/18 \rfloor \ge 48$ embeds factors of length $n$ in $y$ injectively into factors of $z$ of length $18n \le k$, giving $p_z(k) \ge p_y(n) \ge \lfloor n/12 \rfloor^2 \ge \lfloor k/250 \rfloor^2$, while $n' = \lfloor k/18 \rfloor + 2$ covers every factor of $z$ of length $k$ by a phase in $\{0, \dots, 17\}$ and a factor of $y$ of length $n'$, giving $p_z(k) \le 18 \, p_y(n') \le 100 k^2$. $\square$

<a id="sec-4"></a>
## 4. Uniform Separation from Rote and Episturmian Families

<a id="sec-4-1"></a>
### 4.1. Dyadic-annulus Hamming amplification

A recurring device upgrades dyadic-shell mismatches into uniform $\Omega(\log N)$ Hamming lower bounds.

<a id="lemma-4-1"></a>
> **Lemma 4.1 (Dyadic-annulus amplification).** Let $w \in \Sigma^\mathbb{N}$ and let $\mathcal{S} \subset \Sigma^\mathbb{N}$ be a class of sequences such that for every integer $M \ge 1$ there exists $N_0(M) \ge 1$ for which every $N \ge N_0(M)$ and every $u \in \mathcal{S}$ satisfy $H_{2N}(w, u) - H_N(w, u) \ge M$. Then for every $C \in \mathbb{R}$ there exists $N_1$ such that $H_N(w, u) \ge C \log N$ for all $N \ge N_1$ and all $u \in \mathcal{S}$.

*Proof.* Fix $C > 0$ (the case $C \le 0$ is trivial) and choose $M = \lceil 2C \log 2 \rceil + 1$. Set $N_1 = \max\bigl(2 N_0(M),\, 4 N_0(M)^2\bigr)$. For any $N \ge N_1$, put $K = \lfloor \log_2(N / N_0(M)) \rfloor \ge 1$. Because $N \ge 4 N_0(M)^2$, we have

$$
K > \log_2 N - \log_2\bigl(2 N_0(M)\bigr) = \frac{1}{2}\log_2 N + \frac{1}{2}\log_2\left(\frac{N}{4N_0(M)^2}\right) \ge \frac{\log N}{2 \log 2}.
$$

The $K$ disjoint dyadic shells $[2^r N_0(M), 2^{r+1} N_0(M))$ ($0 \le r < K$) lie wholly inside $[0, N)$, each contributing at least $M$ mismatches, so $H_N(w, u) \ge M K > C \log N$. $\square$

<a id="sec-4-2"></a>
### 4.2. Proof of Theorem [1.3](#theorem-1-3)(1): Rote and linear-complexity words

*Proof of Theorem [1.3](#theorem-1-3)(1).* Fix a separated word $w \in \Sigma^\mathbb{N}$, constants $A \ge 0$ and $k_0 \ge 1$, and an integer $M \ge 1$. Consider any source word $v \in \Sigma_0^\mathbb{N}$ obeying $p_v(k) \le 2k + A$ for all $k \ge k_0$, together with any coding $\tau : \Sigma_0 \to \Sigma$, and set $u = \tau \circ v$. Because factor projection along $\tau$ is non-expanding, $p_u(k) \le p_v(k) \le 2k + A$ for all $k \ge k_0$.

By Lemma [4.1](#lemma-4-1), it suffices to prove that for all sufficiently large $N$ (depending on $w, A, k_0, M$, and independent of $\Sigma_0, v, \tau$), dividing $[N, 2N)$ into $M$ disjoint subintervals $I_r = [N + rW, N + (r+1)W)$ ($0 \le r < M$, $W = \lfloor N/M \rfloor$) forces a mismatch between $w$ and $u$ on every $I_r$. Fix $r$ and set $k_1 = \lfloor W / 2000 \rfloor$. Once $N$ is large enough that $k_1 \ge \max(k_0, 5A + 20)$, examine $k \in [k_1, 4k_1)$. If $p_u(k+1) \ge p_u(k) + 3$ held at every step, then since $p_u(k_1) \ge 1$, summing over $3k_1$ steps would yield $p_u(4k_1) \ge p_u(k_1) + 9k_1 \ge 1 + 9k_1 > 8k_1 + A$, contradicting $p_u(4k_1) \le 2(4k_1) + A$. Hence there exists $k \in [k_1, 4k_1)$ with $p_u(k+1) \le p_u(k) + 2$.

Apply Proposition [2.3](#proposition-2-3) to $u$ on $I_r$ with $A_{\mathrm{win}} = N + rW$ and $p = p_u(k) \le 2k + A \le 8k_1 + A$. Since $110(p+2) + k \le 884 k_1 + 110(A+2) < W$, Proposition [2.3](#proposition-2-3) yields indices $i < j$ and $L$ with $[i, j+L) \subseteq I_r$, $u[i, i+L) = u[j, j+L)$, $N \le j < 2N$, and

$$
L - (j - i) \ge k - \frac{p + 2}{3} \ge \frac{k_1 - A - 2}{3} > \frac{k_1}{6} \ge \frac{W}{13000}
$$

(using $k_1 \ge 5A + 20$ and $W < 2000(k_1 + 1) \le 2100 k_1$). Choosing $\varepsilon = 1 / (40000 M)$ in [(1.1)](#eq-1-1) for $w$ gives $N_0(\varepsilon)$ such that once $N \ge N_0(\varepsilon)$, we have $j \ge N \ge N_0(\varepsilon)$ and $\varepsilon j < 2\varepsilon N \le 3 \varepsilon M W < W / 13000 < L - (j - i)$. Consequently $w$ cannot agree with $u$ on $[i, j+L) \subseteq I_r$: each subinterval $I_r$ contains a mismatch $w_n \ne u_n$, so $H_{2N}(w, u) - H_N(w, u) \ge M$. Finally, by Rote [[28](#ref-rote1994), Theorem 3], every Rote word satisfies $p_v(k) = 2k$ ($k \ge 1$) and falls under $A = 0, k_0 = 1$. $\square$

<a id="sec-4-3"></a>
### 4.3. Proof of Theorem [1.3](#theorem-1-3)(2): Episturmian words

Recall from Justin and Pirillo [[19](#ref-justin-pirillo2002)] that for a directive sequence $\mathbf{d} = (d_m)_{m \ge 0} \in \mathcal{A}_D^\mathbb{N}$ ($\mathcal{A}_D = \{0, \dots, D-1\}$), the standard episturmian prefixes $P_m(\mathbf{d})$ are defined by $P_0 = \varepsilon$ and $P_{m+1} = \mathrm{pal}(P_m d_m)$, the shortest palindrome beginning with $P_m d_m$. A word $v \in \mathcal{A}_D^\mathbb{N}$ is *episturmian* (with directive $\mathbf{d}$) if every finite factor of $v$ appears in $\lim_{m\to\infty} P_m(\mathbf{d})$. Define the Justin–Pirillo morphisms $\mu_a(a) = a$, $\mu_a(x) = a x$ ($x \ne a$), and iterated block morphisms $\tau_n = \mu_{d_0} \circ \cdots \circ \mu_{d_{n-1}}$. We isolate two elementary properties of $P_m(\mathbf{d})$ and $\tau_n$.

<a id="lemma-4-2"></a>
> **Lemma 4.2 (Squarefree bound and episturmian overlap).** 1. Define $S(d) = 2^{d+1} - 2$ ($S(0) = 0$, $S(d+1) = 2 S(d) + 2$). For any directive $\mathbf{d}$ and any $m \ge 0$, every squarefree factor $u$ of $P_m(\mathbf{d})$ using at most $d$ distinct letters satisfies $|u| \le S(d)$. In particular, every squarefree factor of $P_m(\mathbf{d})$ has length at most $S(D) = 2^{D+1} - 2$.
>
> 2. Set $t_n = |P_n(\mathbf{d})| + 1$. For any episturmian word $v$ with directive $\mathbf{d}$ on $\mathcal{A}_D$ and every $n \ge 0$, every factor of $v$ of length $W = (S(D) + 3) t_n$ contains a match $v[i, i+L) = v[j, j+L)$ with $i < j$, $j + L$ inside the window, and $L = (j - i) + (t_n - 1)$ (a square when $n = 0$, and an overlapping match when $n \ge 1$).

*Proof.* (1) Proceed by induction on $d$. For $d = 0$, $u$ is empty and $|u| = 0 = S(0)$. For $d + 1$, if $|u| \le 2$ then $|u| \le 2 \le S(d+1)$. Otherwise $m \ge 1$, and by Justin–Pirillo [[19](#ref-justin-pirillo2002)], $P_m(\mathbf{d}) = \mu_a\bigl(P_{m-1}(T\mathbf{d})\bigr) a$ where $a = d_0$ and $T$ shifts $\mathbf{d}$. In $P_m(\mathbf{d})$, no two letters distinct from $a$ can be adjacent, and since $u$ is squarefree, $aa$ cannot occur in $u$ either. Thus $u$ strictly alternates between $a$ and letters distinct from $a$. Trimming at most one initial letter distinct from $a$ and at most one terminal $a$ from $u$ leaves a factor $u'$ of $u$ ($|u| \le |u'| + 2$) that starts with $a$, ends with a letter distinct from $a$ (when nonempty), and therefore decomposes boundary-to-boundary as $u' = \mu_a(z)$ for a contiguous factor $z$ of $P_{m-1}(T\mathbf{d})$. Any nonempty square $xx$ in $z$ maps to a nonempty square $\mu_a(x)\mu_a(x)$ in $u' \subseteq u$, so $z$ is squarefree. Moreover, $z$ contains no occurrence of $a$: an occurrence of $a$ followed by another letter in $z$ produces $aa$ in $u'$, while a terminal $a$ in $z$ makes $u'$ end in $a$, both excluded. Since $|u'| \le 2|z|$, the inductive hypothesis on $z$ (on at most $d$ letters from $\mathcal{A}_D \setminus \{a\}$) gives $|u| \le |u'| + 2 \le 2S(d) + 2 = S(d+1)$.

(2) Write $\tau_n^{(\mathbf{d})} = \mu_{d_0} \circ \cdots \circ \mu_{d_{n-1}}$. Induction on $n$ via $P_{n+1}(\mathbf{d}) = \mu_{d_0}(P_n(T\mathbf{d})) d_0$ gives two identities. First, for every $c \in \mathcal{A}_D$, either $\tau_n^{(\mathbf{d})}(c)$ is a prefix of $P_n(\mathbf{d})$ or $\tau_n^{(\mathbf{d})}(c) = P_n(\mathbf{d}) c$, so $1 \le |\tau_n^{(\mathbf{d})}(c)| \le t_n$. Second, whenever a word $y$ has length $|y| \ge n$, $\tau_n^{(\mathbf{d})}(y)$ begins with $P_n(\mathbf{d})$: trivial for $n = 0$, while for $|y| \ge n + 1$ writing $y = y_0 y'$ with $|y_0| = n$ and $|y'| \ge 1$ shows inductively that $\tau_n^{(T\mathbf{d})}(y_0)$ begins with $P_n(T\mathbf{d})$ and $\tau_n^{(T\mathbf{d})}(y')$ is nonempty; applying $\mu_{d_0}$ (every letter image of which starts with $d_0$) yields prefix $\mu_{d_0}(P_n(T\mathbf{d})) d_0 = P_{n+1}(\mathbf{d})$. Now take any factor $F$ of $v$ of length $W = (S(D) + 3) t_n$, appearing inside some $P_{n+m}(\mathbf{d}) = \tau_n^{(\mathbf{d})}(P_m(T^n\mathbf{d})) P_n(\mathbf{d})$ at start $\mathrm{pos}$ with at least $n$ remaining symbols of $P_m(T^n\mathbf{d})$ past the window. Stepping to the first tile boundary past $\mathrm{pos}$ gives an aligned start $s_0 < \mathrm{pos} + t_n$. The next $S(D) + 1$ complete tiles span at most $(S(D) + 1) t_n$ letters and correspond to a factor $Y$ of length $S(D) + 1$ in $P_m(T^n\mathbf{d})$. By part (1), $Y$ contains a nonempty square $uu$ ($Y = p u u q$). Writing $U = \tau_n^{(\mathbf{d})}(u)$ ($|U| \ge 1$) and letting $\mathrm{rem}$ be the remaining suffix of $P_m(T^n\mathbf{d})$ of length $\ge n$, both $U \tau_n^{(\mathbf{d})}(\mathrm{rem})$ and $\tau_n^{(\mathbf{d})}(\mathrm{rem})$ start with $P_n(\mathbf{d})$. Thus $U P_n(\mathbf{d})$ repeats at starts $i_1 = s_0 + |\tau_n^{(\mathbf{d})}(p)|$ and $j_1 = i_1 + |U|$ with length $L = |U| + |P_n(\mathbf{d})| = (j_1 - i_1) + (t_n - 1)$ and right endpoint

$$
j_1 + L = s_0 + |\tau_n^{(\mathbf{d})}(p u u)| + |P_n(\mathbf{d})| < (\mathrm{pos} + t_n) + (S(D) + 1)t_n + t_n = \mathrm{pos} + W.
$$ $\square$

*Proof of Theorem [1.3](#theorem-1-3)(2).* Fix a separated word $w \in \Sigma^\mathbb{N}$, an alphabet size $D \ge 1$, and an integer $M \ge 1$. Set $K = S(D) + 3$. For sufficiently large $N$, partition $[N, 2N)$ into $M$ subintervals of length $W = \lfloor N / M \rfloor$. For any $D$-letter episturmian word $v$ (with some directive $\mathbf{d}$) and coding $\tau$, pick the largest level $n$ such that $t_n = |P_n(\mathbf{d})| + 1 \le W / K$. Since $|P_{n+1}(\mathbf{d})| \le 2 |P_n(\mathbf{d})| + 1$, successive tile scales satisfy $t_{n+1} \le 2 t_n$, so $t_n > W / (2K) \ge N / (3 M K)$ for large $N$. Applying Lemma [4.2](#lemma-4-2)(2) inside each subinterval yields a match in $v$ (hence in $\tau \circ v$) of length $L = (j-i) + (t_n - 1)$ with $N \le j < 2N$. Choosing $\varepsilon = 1 / (8 M K)$ in [(1.1)](#eq-1-1) guarantees $\varepsilon j < 2 \varepsilon N < t_n - 1$ for large $N$, forcing at least one mismatch between $w$ and $\tau \circ v$ inside every subinterval, so $H_{2N}(w, \tau \circ v) - H_N(w, \tau \circ v) \ge M$. Lemma [4.1](#lemma-4-1) completes the proof uniformly in $v, \tau$. $\square$

<a id="sec-5"></a>
## 5. Block Annihilators, Formal Padé Bounds, and Morphic Exclusions

<a id="sec-5-1"></a>
### 5.1. Block-coefficient, constant-sum, and formal Padé bounds

Throughout this section, fix $x \in \mathbb{R}$ and $b \ge 2$ satisfying the $b$-smooth Ridout bound [(1.2)](#eq-1-2) with threshold function $Q_0(\eta)$ at precision $\eta > 0$, and write $d_n = d_{x,b}(n)$ and $F_b(z) = \sum_{n=0}^{\infty} d_n z^{n+1}$. For a starting index $i \ge 0$ and block length $t \ge 1$ ($B = b^t$), let $A_m = \sum_{u=0}^{t-1} d_{i + mt + u} b^{t-1-u} \in [0, B-1]$ denote the $m$-th aligned block value starting at $i$.

<a id="proposition-5-1"></a>
> **Proposition 5.1 (Block Ridout and formal Padé bounds).** Fix $\eta > 0$ and integers $g \ge 0$, $t \ge 1$, $i \ge 0$, and write $\|c\|_1 = \sum_{v=0}^{g} |c_v|$ for integer weights $c_0, \dots, c_g \in \mathbb{Z}$ with $P(B) = \sum_{v=0}^{g} c_v B^v \ne 0$ ($B = b^t$).
>
> 1. **Whole-block annihilation bound.** If $\sum_{v=0}^{g} c_v A_{j+v} = 0$ for all $0 \le j < R$ and $q = b^i |P(B)| \ge Q_0(\eta)$, then
>   $$
>   Rt < gt + \eta(i + gt) + (2 + \eta) \log_b \|c\|_1.
>   $$
>
> 2. **Constant digit-sum bound.** If $\sum_{v=0}^{g} c_v d_{i + vt + u} = K$ ($K \in \mathbb{Z}$) for all $0 \le u < r_0$ and $q = (b - 1) b^i |P(B)| \ge Q_0(\eta)$, then
>   $$
>   r_0 < gt + \eta(i + gt) + (1 + \eta) \log_b\bigl((b - 1)\|c\|_1\bigr) + \log_b\bigl((b - 1)\|c\|_1 + |K|\bigr).
>   $$
>
> 3. **Formal Padé non-degeneracy bound.** Let $P(z) = \sum_{n=0}^{d} P_n z^n$ and $Q(z) = \sum_{j=0}^{e} Q_j z^j$ ($e \le d$) have integer coefficients with $\|Q\|_1 = \sum_{j=0}^e |Q_j|$ and $\widehat{Q} = b^d Q(1/b) = \sum_{j=0}^e Q_j b^{d-j}$ satisfying $|\widehat{Q}| \ge Q_0(\eta)$. If $Q(z) F_b(z) - P(z) = O(z^L)$ formally, then
>   $$
>   L < d + e + 1 + \eta d + (2 + \eta) \log_b \|Q\|_1.
>   $$

*Proof.* For (1), write $T_m = \{b^{i+mt} x\} \in [0, 1)$, so $B T_m = A_m + T_{m+1}$. Iterating $j = 0, \dots, R-1$ and using $\sum_{v=0}^g c_v A_{j+v} = 0$ gives

$$
B^R \sum_{v=0}^{g} c_v T_{v} = \sum_{v=0}^{g} c_v T_{R+v}.
$$

Expanding $T_v = b^{i+vt} x - \lfloor b^{i+vt} x \rfloor$ shows that $\sum_{v=0}^g c_v T_v = b^i P(B) x - p_0$ with $p_0 = \sum_{v=0}^g c_v \lfloor b^{i+vt} x \rfloor \in \mathbb{Z}$. Because $|T_{R+v}| \le 1$, we have $|b^i P(B) x - p_0| \le \|c\|_1 B^{-R} = \|c\|_1 b^{-Rt}$. Setting $q = b^i |P(B)| \ge Q_0(\eta)$ (so $b^i \mid q$ and $q \le \|c\|_1 b^{i+gt}$) and adjusting the sign of $p_0$ to match $P(B)$ yields $|x - p/q| \le \|c\|_1 / (q b^{Rt})$. Applying [(1.2)](#eq-1-2) gives $b^i / q^{2+\eta} < \|c\|_1 / (q b^{Rt})$, whence $b^{i + Rt} < \|c\|_1 q^{1+\eta} \le \|c\|_1^{2+\eta} b^{(1+\eta)(i+gt)}$, and taking $\log_b$ yields (1).

For (2), define $G(k) = (b-1) \sum_{v=0}^g c_v \{b^{i+vt+k} x\} - K$ for $0 \le k \le r_0$. Using $b \{b^n x\} = d_n + \{b^{n+1} x\}$ and $\sum_v c_v d_{i+vt+k} = K$, we obtain $b \, G(k) = G(k+1)$ for all $0 \le k < r_0$, hence $b^{r_0} G(0) = G(r_0)$. Now $|G(r_0)| \le (b-1)\|c\|_1 + |K|$, whereas $G(0) = \pm (qx - p)$ with $q = (b-1)b^i |P(B)| \ge Q_0(\eta)$ ($b^i \mid q$, $q \le (b-1)\|c\|_1 b^{i+gt}$) and $p \in \mathbb{Z}$. Applying [(1.2)](#eq-1-2) yields $b^i / q^{2+\eta} < \bigl((b-1)\|c\|_1 + |K|\bigr) / (q b^{r_0})$, so $b^{i+r_0} < \bigl((b-1)\|c\|_1 + |K|\bigr) \bigl((b-1)\|c\|_1 b^{i+gt}\bigr)^{1+\eta}$, and taking $\log_b$ gives (2).

For (3), expand $x - \lfloor x \rfloor = \sum_{m=0}^{L-2} d_m b^{-m-1} + b^{1-L} \theta_{L-1}$ with $\theta_{L-1} \in [0, 1]$. Multiplying $b^{d-j}(x - \lfloor x \rfloor)$ by $Q_j$ and summing $j = 0, \dots, e$ collects the leading sum

$$
\sum_{n=0}^{L-1} \Bigl(\sum_{j < n} Q_j d_{n-1-j}\Bigr) b^{d-n} = \sum_{n=0}^{\min(d, L-1)} P_n b^{d-n} \in \mathbb{Z}
$$

by the formal Padé condition ($P_n = 0$ for $n > d$). Putting $q = |\widehat{Q}| \le \|Q\|_1 b^d$ ($b^{d-e} \mid q$) and $p \in \mathbb{Z}$, the remainder obeys $|qx - p| \le \|Q\|_1 b^{d + 1 - L}$. Applying [(1.2)](#eq-1-2) at $|\widehat{Q}| \ge Q_0(\eta)$ gives $b^{d-e} / q^{2+\eta} < \|Q\|_1 b^{d+1-L} / q$, so $b^{L - 1 - e} < \|Q\|_1 q^{1+\eta} \le \|Q\|_1^{2+\eta} b^{(1+\eta)d}$, yielding (3). $\square$

<a id="sec-5-2"></a>
### 5.2. Proof of Theorem [1.3](#theorem-1-3)(3): Morphic and substitution exclusions

To pass from local block contradictions at dyadic or $k$-adic scales to uniform $\Omega(\log N)$ Hamming divergence via Lemma [4.1](#lemma-4-1), observe that in every orbit-closure family below, any $v \in \overline{\mathcal{O}}(v_0)$ contains full aligned tiles of level $m$ inside any sufficiently long factor of $v_0$.

First, we describe the finite weighted-count filter test for a $k$-uniform substitution $\sigma$ on $\{0, 1, 2\}$, a depth $d$ iterate $u = \sigma^d(\text{seed})$, a start offset $\mathrm{pos}$, and a weight polynomial $P(z) = \sum_{v=0}^g c_v z^v \in \mathbb{Z}[z]$. The finite filter passes when at every shift $0 \le j \le g$, the three weighted letter counts

$$
S_a(j) = \sum_{\substack{0 \le v \le g \\ u_{\mathrm{pos}+j+v} = a}} c_v \qquad (a \in \{0, 1, 2\})
$$

are equal ($S_0(j) = S_1(j) = S_2(j)$), and also vanish ($S_0(j) = 0$) whenever $\sigma$ is not column-bijective (some column map $a \mapsto \sigma(a)_\rho$ fails to be a permutation of $\{0, 1, 2\}$). Because $S_0(j) + S_1(j) + S_2(j) = \sum_{v=0}^g c_v$, equality forces $3 S_0(j) = \sum_{v=0}^g c_v = 3 S_0(0)$ independently of $j$, whence $3 |S_0(0)| \le \|c\|_1$. Now inflate by $m \ge 0$ steps to block length $t = k^m$, and let $\tau : \{0, 1, 2\} \to \{0, \dots, b-1\}$ be any coding. Writing each index $r \in [0, (g+1)t)$ as $r = jt + \rho$ ($0 \le j \le g$, $0 \le \rho < t$), uniformity yields $\sigma^{d+m}(\text{seed})_{(\mathrm{pos}+v)t + r} = \sigma^m(u_{\mathrm{pos}+j+v})_\rho$. Grouping by $a = u_{\mathrm{pos}+j+v} \in \{0, 1, 2\}$ gives

$$
\sum_{v=0}^g c_v \, \tau\bigl(\sigma^{d+m}(\text{seed})_{(\mathrm{pos}+v)t + r}\bigr) = \sum_{a=0}^2 S_a(j)\, \tau\bigl(\sigma^m(a)_\rho\bigr) = S_0(0) \sum_{a=0}^2 \tau\bigl(\sigma^m(a)_\rho\bigr).
$$

If $\sigma$ is column-bijective, induction on $m$ shows $a \mapsto \sigma^m(a)_\rho$ is a composition of column permutations of $\{0,1,2\}$ and hence bijective, so $\sum_{a=0}^2 \tau(\sigma^m(a)_\rho) = \sum_{a=0}^2 \tau(a)$ independently of $\rho$, giving $K = S_0(0) \sum_{a=0}^2 \tau(a)$ with $|K| \le 3|S_0(0)|(b-1) \le (b-1)\|c\|_1$. If $\sigma$ is not column-bijective, $S_0(0) = 0$ gives $K = 0$. Hence the weighted digit sum $\sum_{v=0}^g c_v \, \tau\bigl(\sigma^{d+m}(\text{seed})_{(\mathrm{pos}+v)t + r}\bigr)$ equals the constant $K$ identically across all $0 \le r < (g+1)t$, supplying the hypothesis of Proposition [5.1](#proposition-5-1)(2) across $r_0 = (g+1)t$ consecutive digits (or across $r_0 = (g+1)t - M_0$ digits after trimming an initial prefix of length $M_0 < t$).

- **All $243$ three-letter $2$-uniform substitutions.** Encode normalized tables ($\sigma(0)_0 = 0$) by $\mathrm{tid} \in \{0, \dots, 242\}$. Searching by increasing depth ($d = 1, \dots, 8$) and testing overlaps before constant-sum filters at each depth partitions all $729$ pairs $(\mathrm{tid}, \text{seed})$ into five disjoint classes: $633$ overlap witnesses (shift $s \in \{1,2,3,4\}$ inside $\sigma^d(\text{seed})$), $72$ monic filters of degree $3$ ($-1 + z - z^2 + z^3$), $12$ monic filters of degree $6$ ($-1 + z^2 - z^4 + z^6$), $6$ monic filters of degree $6$ ($1 + z - z^3 + z^5 + z^6$), and $6$ quadratic cases of degree at most $21$ spanning all $3$ seeds of the two normalized tables $(01, 20, 10)$ ($\mathrm{tid}=34$) and $(02, 20, 10)$ ($\mathrm{tid}=35$, relabeling $1 \leftrightarrow 2$). For any fixed $M \ge 1$ and large $N$, choosing $t = 2^m \approx \lfloor N / (512M) \rfloor$ places an aligned level $(8+m)$ tile $\sigma^{8+m}(\text{seed})$ of length $256t$ starting at $i_{\mathrm{tile}} \in [N, 2N)$ (with $256t \le i_{\mathrm{tile}} < 2048 M t$) inside each of $M$ disjoint subintervals of length $512t$ in $[N, 2N)$ for any $v \in \overline{\mathcal{O}}(\sigma^\omega(0))$. Writing $\sigma^{8+m}(\text{seed}) = \sigma^{8+m-d}(\sigma^d(\text{seed}))$, inflating the depth-*d* witness by $m' = 8 + m - d$ steps stretches every letter of $\sigma^d(\text{seed})$ into a block of length $t_d = 2^{8+m-d} \in [t, 256t]$ wholly inside that level $(8+m)$ tile, starting at $i = i_{\mathrm{tile}} + \mathrm{pos}\cdot t_d$ with $t_d \le i \le C t_d$ ($C = 2048 M + 256$). Overlaps of shift $s$ at depth $d$ inflate to overlap matches of excess at least $t_d \ge t$, contradicting separatedness; monic constant-sum filters inflate by the weighted-count argument above to constant digit sums of run length $r_0 = (g+1)t_d \ge (g+1)t$, violating Proposition [5.1](#proposition-5-1)(2) for large $t$ (since $q = (b-1)b^i |P(b^{t_d})| \ge b^i \ge b^{t_d} \ge Q_0(\eta)$ for $t_d \le i \le C t_d$ at $\eta = 1/(4(C+g+1))$).
  For the two exceptional tables $(01, 20, 10)$ and $(02, 20, 10)$, every seed iterate contains the $46$-letter factor $F = w_{34}[42, 88)$ (up to exchanging $1 \leftrightarrow 2$), verified at depth $d = 7$ (offset $42$) for seed $0$ and at depth $d = 8$ (offset $170$) for seeds $1$ and $2$. Inflating by $m' = 8 + m - d$ steps (so $m' = m + 1$ for seed $0$ and $m' = m$ for seeds $1$ and $2$) gives $46$ consecutive aligned base $b$ blocks $A_{k}^{\mathrm{loc}}$ of length $t_d = 2^{m'}$ taking values in $\{A_0, A_1, A_2\}$ according to $F_k \in \{0, 1, 2\}$ starting at $i = i_{\mathrm{tile}} + \mathrm{pos}\cdot t_d$ ($t_d \le i \le (C_i + 256)t_d$, $C_i = 2048 M$) whenever $d_{x,b}$ agrees with $\tau \circ v$ on that subinterval. Notice first that if $A_0 = A_1 = A_2$, all $46$ block values are equal, so the whole-block weight $(1, -1)$ of degree $1$ ($P(B) = 1 - B \ne 0$, $\|c\|_1 = 2$) annihilates all $R = 45$ consecutive shifts, violating Proposition [5.1](#proposition-5-1)(1) ($45t_d < t_d + \eta(i + t_d) + (2+\eta)$). Otherwise $(X, Y) = (A_1 - A_0, A_2 - A_0) \ne (0,0)$, with $|X|, |Y|, |X-Y| \le B - 1$ ($B = b^{t_d}$). Consider the block-dependent polynomial of degree at most $21$ (degree $20$ when $Y = 0$ and $X \ne 0$, degree $21$ when $Y \ne 0$),
  $$
  \begin{aligned}
  P_{X,Y}(z) &= X - Y z + (X - Y) z^3 - X z^4 + X z^5 \\
  &\quad + (Y - X) z^{15} + X z^{16} - X z^{17} - X z^{20} + Y z^{21} = \sum_{v=0}^{21} c_v(X, Y) z^v.
  \end{aligned}
  $$
  Writing $c_v(X, Y) = c_v^{(X)} X + c_v^{(Y)} Y$, finite check across all $25$ shifts $0 \le j < 25$ verifies $\sum_v c_v^{(X)} = \sum_v c_v^{(Y)} = 0$ together with the three quadratic coefficient sums $\sum_v c_v^{(X)} \mathbf{1}_{F_{j+v}=1} = 0$, $\sum_v c_v^{(Y)} \mathbf{1}_{F_{j+v}=2} = 0$, and $\sum_v (c_v^{(X)} \mathbf{1}_{F_{j+v}=2} + c_v^{(Y)} \mathbf{1}_{F_{j+v}=1}) = 0$. Consequently $\sum_{v=0}^{21} c_v(X, Y) A_{j+v}^{\mathrm{loc}} = 0$ identically for all $0 \le j < 25$ ($R = 25$). Moreover $\|c\|_1 \le 10 B < 12 B$, and $P_{X,Y}(B) \ne 0$ for every $B \ge 2$: if $Y = 0$ and $X \ne 0$, factoring $-X$ leaves $B^{20} + B^{17} - B^{16} + B^{15} - B^5 + B^4 - B^3 - 1 > 0$; if $Y \ne 0$, $|Y| B^{21} \ge B^{21} > (B-1)(B^{20} + B^{17} + B^{16} + B^{15} + B^5 + B^4 + B^3 + B + 1)$ bounds the tail strictly below the leading term. Since $q = b^i |P_{X,Y}(B)| \ge b^i \ge b^{t_d} \ge Q_0(\eta)$, choosing $\eta = 1 / (2(C_i + 280))$ in Proposition [5.1](#proposition-5-1)(1) forces $25t_d < 21t_d + \frac{t_d}{2} + 3(t_d + \log_b 12)$, contradiction for large $t_d$. This finite verification does not address whether any constant-coefficient monic filter exists for these two tables.

- **Three-letter $3$-uniform substitutions ($6{,}557/6{,}561$).** Indexing normalized tables ($\sigma(0)_0 = 0$) by $3^8 = 6{,}561$ entries, searching on the seed-0 iterate $\sigma^d(0)$ by increasing depth ($d = 1, \dots, 5$) and testing overlaps before filters at each depth partitions all $6{,}561$ tables into $6{,}525$ overlap witnesses (shift $s \in \{1,\dots,12\}$), $6$ monic constant-sum filters of degree $2$ ($1 + z + z^2$), $26$ monic constant-sum filters of degree $9$ ($-1 + z^3 - z^6 + z^9$), and $4$ remaining open non-bijective tables (Table [2](#tab-2)). All $72$ column-bijective tables ($\sigma(\cdot)_c \in S_3$ for each $c$) lie in the excluded $6{,}557$. Because $\sigma(0)_0 = 0$, the prefix $\sigma^\omega(0)[0, 3^{d+m})$ equals $\sigma^{d+m}(0)$ directly without assuming that seed $0$ ever recurs later. If $d_{x,b}(n) = \tau(\sigma^\omega(0)_n)$ held for all $n \ge M_0$, inflating the depth-*d* witness to level $d+m$ ($t = 3^m > M_0$) places an overlap or constant-sum filter at start $\mathrm{pos}\cdot t$ of block unit $t$. Trimming the first $M_0$ indices shifts the comparison window to $[\mathrm{pos}\cdot t + M_0, \dots)$, where every index is at least $M_0$, while leaving overlap excess at least $t - M_0$ at right endpoint $j = (\mathrm{pos}+s)t + M_0 \le 256t$ (contradicting separatedness at $\varepsilon = 1/1000$ once $t > 2M_0$) or a constant digit-sum run of length $(g+1)t - M_0$ starting at $i = \mathrm{pos}\cdot t + M_0 \le 245t$ (with $q = (b-1)b^i |P(b^t)| \ge b^t \ge Q_0(\eta)$ since $g \ge 2$ and $|P(b^t)| \ge b^t$, contradicting Proposition [5.1](#proposition-5-1)(2) for large $t$ since $(g+1)t - M_0 > (g + 1/2)t$).

- **Leech and generalized Prouhet–Thue–Morse.** Leech's $13$-uniform squarefree morphism $\sigma(a)_c = (a + s_c) \bmod 3$ with shift vector $s = 0121021201210$ contains the five-letter factor $s[2, 7) = 21021$ whose three successive windows of length $3$—namely $(2,1,0)$, $(1,0,2)$, and $(0,2,1)$—are permutations of $\{0,1,2\}$. By column bijectivity, the inflated blocks in $\sigma^{m+1}(\text{seed})$ across offsets $[2 \cdot 13^m, 7 \cdot 13^m)$ obey the constant digit-sum relation $P(z) = 1 + z + z^2$ over $r_0 = 3 \cdot 13^m$ digits; packing $M$ windows of length $26 \cdot 13^m$ inside $[N, 2N)$ for $t = 13^m \approx \lfloor N/(26M) \rfloor$ rules out agreement via Proposition [5.1](#proposition-5-1)(2) and Lemma [4.1](#lemma-4-1). For generalized PTM ($\sigma(a)_c = (a + c) \bmod D$) with fixed $k \ge D \ge 2$, crossing the carry $k^D - 1 \to k^D$ makes the $2D - 1$ symbols of $\sigma^{D+1}(\text{seed})$ on $[k^D - D, k^D + D - 1)$ cycle as $(\text{seed} + 1 + j) \bmod D$, so every $D$-window sums identically under $P(z) = \sum_{v=0}^{D-1} z^v$ across $r_0 = D k^m$ digits, excluded on $M$ windows of length $2k^{D+1+m}$. For $(k, D) = (2, 3)$, all three seeds at depth $6$ carry on $[24, 37)$ ($w[24, 37) = 2001011212202$ for seed $0$) the constant-sum identity under $P(z) = 1 + z - z^3 + z^5 + z^6$ over $r_0 = 7 \cdot 2^m$ digits.

- **Baum–Sweet, Chacon, and Tribonacci.** For the Baum–Sweet fixed point, every index $n$ in the pairwise disjoint geometric intervals $[5 \cdot 2^m, 6 \cdot 2^m)$ ($m \ge 1$) has binary expansion beginning with $101$ followed by $m$ arbitrary bits, which contains an isolated $0$ (a zero run of odd length $1$) between its first two $1$s; hence $v_{\mathrm{BS}}(n) = 0$ identically throughout $[5 \cdot 2^m, 6 \cdot 2^m)$. Dividing each block into $M$ subintervals of length $\lfloor 2^m / M \rfloor$ gives constant segments contradicting separatedness [(1.1)](#eq-1-1) on every piece ($\ge M$ mismatches per block, hence $H_N(d_{x,b}, \tau \circ v_{\mathrm{BS}}) \ge C \log N$ for large $N$). For the binary Chacon word ($B_0 = 0$, $B_{m+1} = B_m B_m 1 B_m$), $B_{m+2} = (B_m B_m 1)(B_m^3)(1 B_m 1 B_{m+1})$ contains an exact cube $B_m^3$ at offset $2|B_m| + 1$ (an overlap match of length $2|B_m|$ at shift $|B_m|$), and $B_{m+2+k}$ tiles into blocks $\{B_{m+2}, B_{m+2} 1\}$ of length at most $|B_{m+2}| + 1$, so every window of length $W_m = 2|B_{m+2}| + 2$ in any $v \in \overline{\mathcal{O}}(v_{\mathrm{Ch}})$ contains $B_{m+2}$. Choosing $m$ maximal with $M W_m \le N$ gives $W_m \le 32|B_m|$ and $W_{m+1} \le 4 W_m$, so separatedness forces a mismatch on each of $M$ disjoint $W_m$-windows in $[N, 2N)$. For Tribonacci ($0 \mapsto 01$, $1 \mapsto 02$, $2 \mapsto 0$, $T_0 = 0$, $T_{m+3} = T_{m+2} T_{m+1} T_m$), direct check gives $T_3 T_3 \prec T_5$; iterating $\sigma^{m-6}$ yields $T_{m-3} T_{m-3} \prec T_{m-1} \prec T_m$ for $m \ge 6$, forcing $T_{m+2} = T_{m+1} T_m T_{m-1} = T_m T_{m-1} T_{m-2} T_m T_{m-1}$ to carry prefix $T_m T_{m-3}$ both at offset $0$ and at offset $|T_m|$ (an overlap match of excess $|T_{m-3}|$). Every $T_{m+2+k} = \sigma^{m+2}(T_k)$ decomposes into $\sigma^{m+2}$-images of the blocks $\{0, 01, 02\}$ partitioning $T_k$, each beginning with $\sigma^{m+2}(0) = T_{m+2}$ and having length at most $|T_{m+3}| \le 2|T_{m+2}|$, so every window of length $W_m = 3|T_{m+2}|$ in any $v \in \overline{\mathcal{O}}(v_{\mathrm{Trib}})$ contains $T_{m+2}$; choosing $m$ maximal with $M W_m \le N$ ($W_{m+1} \le 2W_m$, $W_m \le 12|T_m| \le 96|T_{m-3}|$) again defeats agreement on $M$ disjoint windows in $[N, 2N)$ by separatedness and Lemma [4.1](#lemma-4-1).

<a id="tab-2"></a>

**Table 2.** Status of the $6{,}561$ normalized $3$-letter $3$-uniform substitution tables ($\sigma(0)_0 = 0$) in Theorem [1.3](#theorem-1-3)(3).

| Category | Count | Certificate Breakdown |
| --- | --- | --- |
| Normalized $3$-letter $3$-uniform tables | $6{,}561$ | Exhaustive search at depth $d \le 5$ |
| Excluded (fixed-point $\ne \tau(\cdot)$ i.o.) | $6{,}557$ | $6{,}525$ overlaps, $6$ deg $2$ filters, $26$ deg $9$ filters |
| Column-bijective subset | $72$ | All $72/72$ inside the excluded $6{,}557$ |
| Remaining open tables | $4$ | $(012,102,021),(012,102,120),(021,012,201),(021,210,201)$ |

<a id="tab-3"></a>

**Table 3.** Summary of quantified divergence statements and proof mechanisms in Theorem [1.3](#theorem-1-3).

| Symbolic Family | Fixed Parameters / Scope | Conclusion vs. $w$ or $d_{x,b}$ | Mechanism |
| --- | --- | --- | --- |
| $p_v(k) \le 2k + A$ ($k \ge k_0$) / Rote | Fixed $(A, k_0)$; uniform $v, \tau$ | $H_N \ge C \log N$ | Rauzy surplus $2$ + Lem. [4.1](#lemma-4-1) |
| $D$-letter episturmian | Fixed $D \ge 1$; uniform $v, \tau$ | $H_N \ge C \log N$ | Bound $S(D)$ + tile overlaps |
| $243$ ($2$-uniform) | All $243$, $v \in \overline{\mathcal{O}}$, $\tau$ | $H_N \ge C \log N$ | Overlaps, deg $3/6$, deg $\le 21$ $F$ |
| Leech / Chacon / Tribonacci | Uniform in $v \in \overline{\mathcal{O}}$, $\tau$ | $H_N \ge C \log N$ | `21021` sum, $B_m^3$, $T_{m-3}$ |
| Generalized PTM | Fixed $k \ge D \ge 2$ or $(2,3)$; unif. $v, \tau$ | $H_N \ge C \log N$ | Carry filter or deg $6$ filter |
| Baum–Sweet | Fixed $v_{\mathrm{BS}}$; any $\tau$ | $H_N \ge C \log N$ | Constant $[5\cdot 2^m, 6\cdot 2^m)$ |
| $6{,}557/6{,}561$ ($3$-uniform) | Fixed table; $\sigma^\omega(0)$, any $\tau$ | $d_{x,b} \ne \tau \circ \sigma^\omega(0)$ i.o. | Overlaps, deg $2$, deg $9$ filters |

<a id="sec-6"></a>
## 6. The All-Degree Rudin–Shapiro Rank Obstruction

Why do linear block-annihilator filters of Section [5](#sec-5) fail to exclude the Rudin–Shapiro sequence $(r(n))_{n \ge 0} \subset \{\pm 1\}$ ($r(0) = 1$, $r(2n) = r(n)$, $r(2n+1) = (-1)^n r(n)$) along dyadic half-blocks? We prove Theorem [1.4](#theorem-1-4) directly on paper, showing that the rectangular $(2g+1) \times (g+1)$ half-block matrices with row step $2^{m-1}$ and column step $2^m$ have full column rank over $\mathbb{Q}$ for every scale $m \ge 1$, every degree $g \ge 0$, and every offset $s \ge 0$.

<a id="lemma-6-1"></a>
> **Lemma 6.1 (Half-block product factorization).** For every $n \ge 0$, $r(n) = (-1)^{c_{11}(n)}$, where $c_{11}(n)$ counts overlapping $11$ pairs in the binary representation of $n$. Moreover, for all integers $m \ge 1$, $0 \le r_0 < 2^m$, $M \ge 0$, and $v \ge 0$, putting $h = \lfloor 2 r_0 / 2^m \rfloor \in \{0, 1\}$, we have
>
> <a id="eq-6-1"></a>
> $$
> r\bigl((M + v) 2^m + r_0\bigr) = r(r_0)\, r\bigl(2M + h + 2v\bigr). \tag{6.1}
> $$

*Proof.* Let $c_{11}(0) = 0$. Comparing binary representations gives $c_{11}(2n) = c_{11}(n)$ and $c_{11}(2n+1) = c_{11}(n) + (n \bmod 2)$, so $(-1)^{c_{11}(n)}$ satisfies the recurrence defining $r(n)$. For [(6.1)](#eq-6-1), replacing $M$ by $M + v$ reduces to $r(N \cdot 2^m + r_0) = r(r_0)\, r(2N + \lfloor 2r_0 / 2^m \rfloor)$ for all $N \ge 0$, proved by induction on $m \ge 1$. For $m = 1$, $r_0 \in \{0, 1\}$ gives $h = r_0$, $r(2N) = r(0) r(2N)$, and $r(2N+1) = (-1)^N r(N) = r(1) r(2N+1)$. For $m \to m+1$ ($m \ge 1$), write $r_0 = 2q + \delta$ ($\delta \in \{0, 1\}$, $q < 2^m$), noting $\lfloor 2r_0 / 2^{m+1} \rfloor = \lfloor 2q / 2^m \rfloor$ because $2^m$ is even. If $\delta = 0$, $r(N 2^{m+1} + 2q) = r(N 2^m + q)$ and $r(2q) = r(q)$, reducing directly to $m$. If $\delta = 1$, since $2 \mid 2^m$ gives $(-1)^{N 2^m + q} = (-1)^q$,

$$
\begin{aligned}
r\bigl(N 2^{m+1} + 2q + 1\bigr) &= (-1)^{N 2^m + q} r\bigl(N 2^m + q\bigr) \\
&= (-1)^q r(q) r\bigl(2N + \lfloor 2q/2^m \rfloor\bigr) = r(2q+1)\, r\bigl(2N + \lfloor 2r_0/2^{m+1} \rfloor\bigr).
\end{aligned}
$$ $\square$

<a id="lemma-6-2"></a>
> **Lemma 6.2 (Stride $2$ Rudin–Shapiro full column rank).** For all $g, a \ge 0$ and coefficients $c_0, \dots, c_g \in \mathbb{Q}$, if $\sum_{v=0}^g c_v \, r(a + j + 2v) = 0$ for all $0 \le j \le 2g$, then $c_0 = \dots = c_g = 0$.

*Proof.* We proceed by strong induction on $g$. The base case $g = 0$ holds because $r(a) = \pm 1 \ne 0$. Let $g \ge 1$. Whenever a consecutive even–odd pair $\{2k, 2k+1\}$ lies in $[a, a + 2g]$, evaluating the linear relation at $2k$ and $2k+1$ gives

$$
\sum_{v=0}^{g} c_v \, r(k + v) = 0 \qquad \text{and} \qquad (-1)^k \sum_{v=0}^{g} (-1)^v c_v \, r(k + v) = 0,
$$

using $r(2k+2v) = r(k+v)$ and $r(2k+1+2v) = (-1)^{k+v} r(k+v)$. Adding and subtracting splits into even indices $v = 2u$ and odd indices $v = 2u + 1$:

<a id="eq-6-2"></a>
$$
\sum_{u=0}^{\lfloor g/2 \rfloor} c_{2u}\, r(k + 2u) = 0 \qquad \text{and} \qquad \sum_{u=0}^{\lfloor (g-1)/2 \rfloor} c_{2u+1}\, r(k + 1 + 2u) = 0. \tag{6.2}
$$

If $g = 2d + 1$ is odd ($d \ge 0$), any interval $[a, a + 4d + 2]$ of $4d + 3$ consecutive integers contains at least $2d + 1$ consecutive pairs $\{2k, 2k+1\}$, indexed by $k = k_0, \dots, k_0 + 2d$. Both decoupled sums in [(6.2)](#eq-6-2) have $d + 1$ terms ($0 \le u \le d$), so the inductive hypothesis at $d < g$ gives $c_{2u} = 0$ and $c_{2u+1} = 0$ for all $0 \le u \le d$.

If $g = 2d$ is even ($d \ge 1$), any interval $[a, a + 4d]$ of $4d + 1$ consecutive integers contains at least $2d$ consecutive pairs $\{2k, 2k+1\}$, so the odd-index sum in [(6.2)](#eq-6-2)—which has $d$ terms ($0 \le u \le d - 1$)—vanishes for $2d \ge 2(d-1) + 1$ consecutive values of $k$. By strong induction at $d - 1 < g$, every odd coefficient $c_{2u+1}$ ($0 \le u \le d - 1$) is zero. Substituting $c_{2u+1} = 0$ back into the original system yields

$$
\sum_{u=0}^{d} c_{2u}\, r(a + j + 4u) = 0 \qquad (0 \le j \le 4d).
$$

Whether $n \in [a, a+4d]$ is even ($n = 2k$) or odd ($n = 2k + 1$), we have $r(n + 4u) = \epsilon_n r(k + 2u)$ with $\epsilon_{2k} = 1$ and $\epsilon_{2k+1} = (-1)^k$ (independent of $u$ since $(-1)^{2u} = 1$). Taking $n = a + 2i$ ($0 \le i \le 2d$) covers $2d + 1$ consecutive indices $k_0, \dots, k_0 + 2d$ ($k_0 = \lfloor a/2 \rfloor$), so $\sum_{u=0}^d c_{2u}\, r(k + 2u) = 0$ across $2d + 1$ consecutive values of $k$, and strong induction at $d < g$ forces $c_{2u} = 0$ for all $0 \le u \le d$. $\square$

*Proof of Theorem [1.4](#theorem-1-4).* Write $s = M_0 \cdot 2^m + r_0$ with $0 \le r_0 < 2^m$, set $h = \lfloor 2r_0 / 2^m \rfloor \in \{0, 1\}$, and put $a' = 2M_0 + h$. For every even shift $j = 2i$, Lemma [6.1](#lemma-6-1) factors

$$
r\bigl(s + (2i) \cdot 2^{m-1} + v \cdot 2^m\bigr) = r(r_0)\, r\bigl(a' + 2i + 2v\bigr).
$$

For every odd shift $j = 2i + 1$, set $r_1 = (r_0 + 2^{m-1}) \bmod 2^m$. If $r_0 < 2^{m-1}$ ($h = 0$), then $r_1 = r_0 + 2^{m-1}$ has $\lfloor 2r_1 / 2^m \rfloor = 1 = h + 1$, while if $r_0 \ge 2^{m-1}$ ($h = 1$), then $s + 2^{m-1} = (M_0 + 1)2^m + r_1$ with $r_1 = r_0 - 2^{m-1} < 2^{m-1}$ and $\lfloor 2r_1/2^m \rfloor = 0$; in both cases $2(M_0 + \mathbf{1}_{r_0 \ge 2^{m-1}}) + \lfloor 2r_1/2^m \rfloor = a' + 1$. Dividing each row by $r(r_0) \in \{\pm 1\}$ (even $j$) or $r(r_1) \in \{\pm 1\}$ (odd $j$) yields $\sum_{v=0}^g c_v \, r(a' + j + 2v) = 0$ for all $0 \le j \le 2g$, so Lemma [6.2](#lemma-6-2) forces $c_0 = \dots = c_g = 0$. $\square$

**Remark.** The companion Lean 4.36.0 development (`lean/Main.lean`, 10 cold-built and `leanchecker -v` replayed modules, 49 audited endpoints strictly within $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$) formally verifies: Theorem [1.1](#theorem-1-1) for abstract separated words together with its base $b$ digit and binary difference corollaries under `SmoothPartBound`; the unconditional binary sharpness theorem (Theorem [1.2](#theorem-1-2), requiring no `SmoothPartBound`); Theorem [1.3](#theorem-1-3)(1) at $(A, k_0) = (0, 1)$ (`uniform_rote_hamming`), Theorem [1.3](#theorem-1-3)(2) for fixed $D$, and all substitution bounds of Theorem [1.3](#theorem-1-3)(3) under `SmoothPartBound` at the stated quantifier orderings (with $6{,}557/6{,}561$ $3$-uniform tables as fixed-point infinitely-often disagreement, `ptm_ge_uniform_hamming` and `ptm_2_3_uniform_hamming` fixing $(k, D)$ before $N_1$, and `baumSweet_hamming` fixing each coding $\tau : \{0,1\} \to \Sigma_b$ before $N_1(\tau)$, whose maximum over the $b^2$ codings yields the $\tau$-uniform bound of Theorem [1.3](#theorem-1-3)(3d)); Theorem [1.4](#theorem-1-4) for all $m, g, s$; and the quadratic complexity inequalities $\lfloor k/250 \rfloor^2 \le p_z(k) \le 100k^2$ ($k \ge 900$) together with $p_h(n) \le 162n$ in Proposition [1.5](#proposition-1-5). Deriving [(1.2)](#eq-1-2) for real algebraic irrationals or $\pi$, upgrading Theorem [1.3](#theorem-1-3)(1) to fixed $(A, k_0)$, and verifying squarefreeness of $y$ and separation of $z$ in Proposition [1.5](#proposition-1-5) are completed directly on paper above.

<a id="sec-references"></a>
## References

<a id="ref-adamczewski-bugeaud2007"></a>
1. Boris Adamczewski and Yann Bugeaud. On the complexity of algebraic numbers. I. Expansions in integer bases. *Ann. of Math. (2)*, 165(2):547–565, 2007. [doi:10.4007/annals.2007.165.547](https://doi.org/10.4007/annals.2007.165.547)

<a id="ref-adamczewski-rivoal2009"></a>
2. Boris Adamczewski and Tanguy Rivoal. Irrationality measures for some automatic real numbers. *Math. Proc. Cambridge Philos. Soc.*, 147(3):659–678, 2009. [doi:10.1017/S0305004109002643](https://doi.org/10.1017/S0305004109002643)

<a id="ref-allouche-rampersad-shallit2009"></a>
3. Jean-Paul Allouche, Narad Rampersad, and Jeffrey Shallit. Periodicity, repetitions, and orbits of an automatic sequence. *Theoret. Comput. Sci.*, 410(30–32):2795–2803, 2009. [doi:10.1016/j.tcs.2009.02.006](https://doi.org/10.1016/j.tcs.2009.02.006)

<a id="ref-allouche-shallit2003"></a>
4. Jean-Paul Allouche and Jeffrey Shallit. *Automatic Sequences: Theory, Applications, Generalizations*. Cambridge University Press, Cambridge, 2003. [doi:10.1017/CBO9780511546563](https://doi.org/10.1017/CBO9780511546563)

<a id="ref-baum-sweet1976"></a>
5. Leonard E. Baum and Melvin M. Sweet. Continued fractions of algebraic power series in characteristic $2$. *Ann. of Math. (2)*, 103(3):593–610, 1976. [doi:10.2307/1970953](https://doi.org/10.2307/1970953)

<a id="ref-brandenburg1983"></a>
6. Franz-Josef Brandenburg. Uniformly growing $k$-th power-free homomorphisms. *Theoret. Comput. Sci.*, 23(1):69–82, 1983. [doi:10.1016/0304-3975(88)90009-6](https://doi.org/10.1016/0304-3975(88)90009-6)

<a id="ref-brlek1989"></a>
7. Srećko Brlek. Enumeration of factors in the Thue–Morse word. *Discrete Appl. Math.*, 24(1–3):83–96, 1989. [doi:10.1016/0166-218X(92)90274-E](https://doi.org/10.1016/0166-218X(92)90274-E)

<a id="ref-brown-rampersad-shallit-vasiga2006"></a>
8. Shandy Brown, Narad Rampersad, Jeffrey Shallit, and Troy Vasiga. Squares and overlaps in the Thue–Morse sequence and some variants. *RAIRO Theor. Inform. Appl.*, 40(3):473–484, 2006. [doi:10.1051/ita:2006030](https://doi.org/10.1051/ita:2006030)

<a id="ref-bugeaud-kaneko-kim2025"></a>
9. Yann Bugeaud, Hajime Kaneko, and Dong Han Kim. On the irrationality exponent of real numbers with low complexity expansion. *Monatsh. Math.*, 2026. arXiv:2510.17177. [doi:10.1007/s00605-026-02243-w](https://doi.org/10.1007/s00605-026-02243-w)

<a id="ref-bugeaud-kim2017"></a>
10. Yann Bugeaud and Dong Han Kim. On the $b$-ary expansions of $\log(1+1/a)$ and $e$. *Ann. Sc. Norm. Super. Pisa Cl. Sci. (5)*, 17(3):931–947, 2017. [doi:10.2422/2036-2145.201603_002](https://doi.org/10.2422/2036-2145.201603_002)

<a id="ref-bugeaud-kim2019"></a>
11. Yann Bugeaud and Dong Han Kim. A new complexity function, repetitions in Sturmian words, and irrationality exponents of Sturmian numbers. *Trans. Amer. Math. Soc.*, 371(5):3281–3308, 2019. [doi:10.1090/tran/7378](https://doi.org/10.1090/tran/7378)

<a id="ref-bugeaud-kim2025"></a>
12. Yann Bugeaud and Dong Han Kim. On the $b$-ary expansion of a real number whose irrationality exponent is close to $2$. *Math. Scand.*, 132(2):319–333, 2026. arXiv:2510.02059. [doi:10.2140/mscand.2026.132.319](https://doi.org/10.2140/mscand.2026.132.319)

<a id="ref-chacon1969"></a>
13. R. V. Chacon. Weakly mixing transformations which are not strongly mixing. *Proc. Amer. Math. Soc.*, 22:559–562, 1969. [doi:10.1090/S0002-9939-1969-0247028-5](https://doi.org/10.1090/S0002-9939-1969-0247028-5)

<a id="ref-currie2026"></a>
14. James D. Currie. Words with factor complexity $2n+1$ and minimal critical exponent. *Electron. J. Combin.*, 33(3):#P3.31, 2026. arXiv:2507.09387. [doi:10.37236/14527](https://doi.org/10.37236/14527)

<a id="ref-dolce-dvorakova-pelantova2022"></a>
15. Francesco Dolce, Ľubomíra Dvořáková, and Edita Pelantová. On balanced sequences and their critical exponent. *Theoret. Comput. Sci.*, 939:18–47, 2023. [doi:10.1016/j.tcs.2022.10.014](https://doi.org/10.1016/j.tcs.2022.10.014)

<a id="ref-dvorakova-opocenska-pelantova2023"></a>
16. Ľubomíra Dvořáková, Daniela Opočenská, and Edita Pelantová. Asymptotic repetitive threshold of balanced sequences. *Math. Comp.*, 92(341):1403–1429, 2023. [doi:10.1090/mcom/3816](https://doi.org/10.1090/mcom/3816)

<a id="ref-dvorakova-opocenska-pelantova-shur2022"></a>
17. Ľubomíra Dvořáková, Edita Pelantová, Daniela Opočenská, and Arseny M. Shur. On minimal critical exponent of balanced sequences. *Theoret. Comput. Sci.*, 922:158–169, 2022. [doi:10.1016/j.tcs.2022.04.021](https://doi.org/10.1016/j.tcs.2022.04.021)

<a id="ref-ferenczi1995"></a>
18. Sébastien Ferenczi. Les transformations de Chacon : combinatoire, structure géométrique, lien avec les systèmes de complexité $2n+1$. *Bull. Soc. Math. France*, 123(2):271–292, 1995. [doi:10.24033/bsmf.2260](https://doi.org/10.24033/bsmf.2260)

<a id="ref-justin-pirillo2002"></a>
19. Jacques Justin and Giuseppe Pirillo. Episturmian words and episturmian morphisms. *Theoret. Comput. Sci.*, 276(1–2):281–313, 2002. [doi:10.1016/S0304-3975(01)00207-9](https://doi.org/10.1016/S0304-3975(01)00207-9)

<a id="ref-leech1957"></a>
20. John Leech. A problem on strings of beads. *Math. Gaz.*, 41(338):277–278, 1957. [doi:10.2307/3610126](https://doi.org/10.2307/3610126)

<a id="ref-moothathu2012"></a>
21. T. K. Subrahmonian Moothathu. Eulerian entropy and non-repetitive subword complexity. *Theoret. Comput. Sci.*, 420:80–88, 2012. [doi:10.1016/j.tcs.2011.11.013](https://doi.org/10.1016/j.tcs.2011.11.013)

<a id="ref-morse-hedlund1938"></a>
22. Marston Morse and Gustav A. Hedlund. Symbolic dynamics. *Amer. J. Math.*, 60(4):815–866, 1938. [doi:10.2307/2371264](https://doi.org/10.2307/2371264)

<a id="ref-nicholson-rampersad2016"></a>
23. Jeremy Nicholson and Narad Rampersad. Initial non-repetitive complexity of infinite words. *Discrete Appl. Math.*, 208:114–122, 2016. Preprint version arXiv:1507.08206. [doi:10.1016/j.dam.2016.03.010](https://doi.org/10.1016/j.dam.2016.03.010)

<a id="ref-ollinger-shallit2024"></a>
24. Nicolas Ollinger and Jeffrey Shallit. The repetition threshold for Rote sequences. Preprint, arXiv:2406.17867, 2024. [Link](https://arxiv.org/abs/2406.17867)

<a id="ref-prouhet1851"></a>
25. Eugène Prouhet. Mémoire sur quelques relations entre les puissances des nombres. *C. R. Acad. Sci. Paris*, 33:225, 1851.

<a id="ref-ridout1957"></a>
26. D. Ridout. Rational approximations to algebraic numbers. *Mathematika*, 4(2):125–131, 1957. [doi:10.1112/S0025579300001182](https://doi.org/10.1112/S0025579300001182)

<a id="ref-ridout1958"></a>
27. D. Ridout. The $p$-adic generalization of the Thue–Siegel–Roth theorem. *Mathematika*, 5(1):40–48, 1958. [doi:10.1112/S0025579300001339](https://doi.org/10.1112/S0025579300001339)

<a id="ref-rote1994"></a>
28. Günter Rote. Sequences with subword complexity $2n$. *J. Number Theory*, 46(2):196–213, 1994. [doi:10.1006/jnth.1994.1012](https://doi.org/10.1006/jnth.1994.1012)

<a id="ref-rudin1959"></a>
29. Walter Rudin. Some theorems on Fourier coefficients. *Proc. Amer. Math. Soc.*, 10:855–859, 1959. [doi:10.1090/S0002-9939-1959-0116184-5](https://doi.org/10.1090/S0002-9939-1959-0116184-5)

<a id="ref-shallit-shur2019"></a>
30. Jeffrey Shallit and Arseny M. Shur. Subword complexity and power avoidance. *Theoret. Comput. Sci.*, 792:96–116, 2019. [doi:10.1016/j.tcs.2018.09.010](https://doi.org/10.1016/j.tcs.2018.09.010)

<a id="ref-thue1906"></a>
31. Axel Thue. Über unendliche Zeichenreihen. *Kra. Vidensk. Selsk. Skrifter. I. Mat.-Nat. Kl.*, 1906(7):1–22, 1906.

<a id="ref-thue1912"></a>
32. Axel Thue. Über die gegenseitige Lage gleicher Teile gewisser Zeichenreihen. *Kra. Vidensk. Selsk. Skrifter. I. Mat.-Nat. Kl.*, 1912(1):1–67, 1912.

<a id="ref-yu2026-baseb"></a>
33. Yin-Kai Yu. The base-*b* irrationality exponent of $\pi$ is one. arXiv:2612.06532 [math.NT], version 1.2.1, December 2026. [doi:10.5281/zenodo.24798489](https://doi.org/10.5281/zenodo.24798489)

<a id="ref-yu2026-ridout"></a>
34. Yin-Kai Yu. Ridout's theorem for $\pi$. arXiv:2612.11441 [math.NT], version 1.1.0, December 2026. Online reader at [https://www.yykspace.com/pi-ridout-theorem/](https://www.yykspace.com/pi-ridout-theorem/). [Link](https://arxiv.org/abs/2612.11441)
