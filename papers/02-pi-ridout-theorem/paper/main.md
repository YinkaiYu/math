# Ridout's theorem for $\pi$

**Yin-Kai Yu**  
*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026

[PDF Edition](main.pdf) · [Online HTML Reader](https://www.yykspace.com/pi-ridout-theorem/) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)

---

## Abstract

How much structure in the base-*b* digits of $\pi$ follows from optimal rational approximation, and where do Diophantine methods meet a barrier before normality? Writing $s_S(n) = \prod_{\ell \in S} \ell^{v_\ell(n)}$ for the largest divisor of $n \ge 1$ supported on a finite prime set $S$, we first establish Ridout's theorem for $\pi$: for every pair of finite prime sets $P, D$ and every $\varepsilon > 0$,

$$
\left|\pi - \frac{p}{q}\right| > \frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}}
$$

holds for all sufficiently large integers $q$ and all nonzero integers $p$, including unreduced fractions and overlapping sets $P, D$. Along the simple continued-fraction convergents $p_j/q_j$ to $\pi$, this forces $\log\bigl(s_P(|p_j|) s_D(q_j)\bigr) / \log q_j \to 0$. In every integer base $b \ge 2$, it implies that the first repeated factor position $r_b(k)$ and the subword complexity $p_b(k)$ of $\pi$ satisfy $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$—strictly surpassing what $\mu(\pi) = 2$ alone can force—and that any fifteen consecutive equal-length digit blocks near the start of the expansion take at least three distinct values. Conversely, we construct uncountably many transcendental numbers satisfying all the same Ridout inequalities whose empirical digit measures in every base realize every shift-invariant probability measure as a subsequential limit, showing that finite-prime approximation bounds cannot by themselves resolve the normality of $\pi$.

The arithmetic proof evaluates two complementary expansions of a single cleared interpolation minor—one exposing numerator prime powers and one exposing denominator prime powers—along a convergent subsequence of local valuation profiles. Each prime contributes an arithmetic saving matching its asymptotic valuation weight, so the total valuation weight $\tau$ cancels identically between the analytic and arithmetic bounds.

**2020 Mathematics Subject Classification.** Primary 11J82; Secondary 11A63, 11J61, 11J70, 11K16, 68R15.  
**Keywords.** Ridout's theorem, irrationality exponent, $\pi$, $p$-adic approximation, continued fractions, subword complexity, non-normal numbers.

---

<a id="sec-1"></a>
## 1. Introduction

Borel's conjecture that $\pi$ is normal in every integer base $b \ge 2$ remains wide open, raising a fundamental question: how much digital randomness in $\pi$ can be proved unconditionally from rational approximation, and where do approximation bounds encounter an intrinsic limit? Following the resolution of the unrestricted irrationality exponent $\mu(\pi) = 2$ [[23](#ref-openai2026)] and the fixed-base exponent $\mu_b(\pi) = 1$ [[30](#ref-yu2026)], this paper answers both halves of that question for finite sets of primes. We establish the full Ridout theorem for $\pi$ (the transcendental counterpart for $\pi$ of Ridout's $p$-adic generalization [[25](#ref-ridout1957), [26](#ref-ridout1958)] of Roth's theorem), deduce subword-repetition and block-template laws for the digits of $\pi$ that $\mu(\pi) = 2$ alone provably cannot force, and construct transcendental numbers showing that all finite-prime Ridout bounds remain compatible with maximal digit-frequency oscillation in every base simultaneously.

To state the arithmetic theorem precisely, for a positive integer $n$ and a finite set $S$ of primes, denote the $S$-smooth part of $n$ by

$$
s_S(n) = \prod_{\ell \in S} \ell^{v_\ell(n)}, \qquad s_\varnothing(n) = 1.
$$

Between arbitrary denominators ($\mu(\pi) = 2$) and purely $S$-smooth denominators (exponent $1$) lie general rational approximations $p/q$ whose numerators and denominators carry partial prime powers from prescribed finite sets while the remaining cofactors vary freely.

<a id="theorem-1-1"></a>
> **Theorem 1.1 (Ridout's theorem for $\pi$).** Let $P$ and $D$ be finite sets of primes, and let $\varepsilon > 0$. There exists $Q = Q(P, D, \varepsilon) \ge 1$ such that for every integer $q \ge Q$ and every nonzero integer $p$,
>
> <a id="eq-1-1"></a>
> $$
> \left|\pi - \frac{p}{q}\right| > \frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}}. \tag{1.1}
> $$
>
> The prime sets $P$ and $D$ may overlap, and the fraction $p/q$ may be unreduced.

Equivalently, writing $|\cdot|_\ell = \ell^{-v_\ell(\cdot)}$ for the normalized $\ell$-adic absolute value, the inequality [(1.1)](#eq-1-1) reads

$$
\left|\pi - \frac{p}{q}\right| \prod_{\ell \in P} |p|_\ell \prod_{\ell \in D} |q|_\ell > q^{-2-\varepsilon}
$$

for all $q \ge Q$ and $p \ne 0$. When $P = \varnothing$ and $s_D(q) = q$, Theorem [1.1](#theorem-1-1) recovers the smooth-denominator bound $|\pi - p/q| > q^{-1-\varepsilon}$ [[30](#ref-yu2026), Theorem 1.2]. Crucially, the saving persists even when $q/s_D(q)$ grows unboundedly. For example, if $P = \varnothing$, $D = \{2\}$, and $q = 2^m r$ with $r$ odd and $2^m \le r < 2^{m+1}$, the factor $2^m \gg q^{1/2}$ immediately pushes the lower bound to $|\pi - p/q| > q^{-3/2 - \varepsilon}$, and every prescribed prime divisor of $p$ supplies a further multiplicative improvement. As in Roth's and Ridout's theorems, the proof proceeds by contradiction and yields an ineffective threshold $Q(P, D, \varepsilon)$.

Three applications to continued fractions and base-*b* expansions follow from Theorem [1.1](#theorem-1-1). First, along the simple continued-fraction convergents to $\pi$, fixed primes can contribute only a negligible logarithmic proportion to either the numerator or the denominator.

<a id="corollary-1-2"></a>
> **Corollary 1.2 (Negligible fixed-prime parts in convergents).** Let $p_j/q_j$ denote the $j$-th simple continued-fraction convergent to $\pi$ in lowest terms with $q_j > 0$. For any fixed finite sets of primes $P$ and $D$,
>
> $$
> \lim_{j \to \infty} \frac{\log\bigl(s_P(|p_j|)\, s_D(q_j)\bigr)}{\log q_j} = 0.
> $$

Second, Theorem [1.1](#theorem-1-1) imposes rigid structural constraints on repeating patterns and block templates in the base-*b* fractional digits of $\pi$. Fix an integer base $b \ge 2$ and write the fractional expansion of $\pi$ as $\pi - \lfloor \pi \rfloor = \sum_{k=0}^{\infty} d_k b^{-k-1}$ with $d_k \in \{0, 1, \dots, b-1\}$, indexing the first fractional digit by $0$. For $i, L \ge 0$, denote the length-*L* factor starting at position $i$ by $d[i, i+L) = d_i d_{i+1} \cdots d_{i+L-1}$. Let $r_b(k)$ be the least positive index $r$ such that $d[r, r+k)$ equals $d[i, i+k)$ for some earlier start $i < r$, and let $p_b(k)$ be the total number of distinct length-*k* factors appearing anywhere in the expansion.

<a id="theorem-1-3"></a>
> **Theorem 1.3 (Subword repetitions and complexity of $\pi$).** For every integer base $b \ge 2$,
>
> $$
> \limsup_{k \to \infty} \frac{p_b(k)}{k} \ge \limsup_{k \to \infty} \frac{r_b(k)}{k} \ge 2.
> $$

The lower bound $2$ separates $\pi$ sharply from numbers whose ordinary irrationality exponent alone is $2$. Bugeaud, Kaneko, and Kim [[9](#ref-bugeaud-kaneko-kim2025)] proved that $\mu(x) = 2$ forces $\limsup_{k\to\infty} p_b(k)/k \ge 4/3$, while the Kmošek–Shallit number $\xi = \sum_{m \ge 1} 2^{-2^m}$ satisfies $\mu(\xi) = 2$ yet attains only $\limsup_{k\to\infty} r_2(k)/k = 3/2$ [[10](#ref-bugeaud-kim2017), p. 936] and $\limsup_{k\to\infty} p_2(k)/k = 5/3$ (verified in Section [5](#sec-5)).

A second combinatorial consequence acts uniformly at every sufficiently large scale $t$ near the beginning of the expansion and rules out local repetition of two block templates, yielding a superlogarithmic Hamming distance from any sequence with at most two aligned block types per dyadic or $k$-adic scale.

<a id="theorem-1-4"></a>
> **Theorem 1.4 (Fifteen-block template obstruction).** Fix an integer base $b \ge 2$ and $C > 0$. For all sufficiently large $t \in \mathbb{Z}_{\ge 1}$ and every integer $0 \le i \le Ct$, the fifteen consecutive disjoint length-*t* blocks $d[i + mt, i + (m+1)t)$ ($0 \le m < 15$) of $\pi$ take at least three distinct values.

<a id="corollary-1-5"></a>
> **Corollary 1.5 (Distance from two-template and substitution sequences).** Fix integers $b, k \ge 2$. Consider the class of digit sequences $v = (v_n)_{n \ge 0}$ over $\{0, \dots, b-1\}$ such that at every scale $t = k^j$ ($j \ge 0$), the aligned blocks $v[mt, (m+1)t)$ ($m \ge 0$) assume at most two distinct values. Writing $H_v(N) = \#\{0 \le n < N : v_n \ne d_n\}$ for the Hamming distance to the digits of $\pi$, we have
>
> $$
> \lim_{N \to \infty} \inf_{v} \frac{H_v(N)}{\log N} = +\infty.
> $$
>
> In particular, this uniform divergence holds for all letter-to-digit codings of fixed points of binary $k$-uniform substitutions.

In light of these combinatorial obstructions, it is natural to ask whether knowing all two-sided Ridout bounds [(1.1)](#eq-1-1) already constrains asymptotic digit frequencies or implies normality. Our second main theorem gives a sharp negative answer: all finite-prime approximation bounds remain compatible with maximal frequency oscillation in every base simultaneously.

For $x \in (0, 1)$, write $d_b(x) = (d_{b,k}(x))_{k \ge 0} \in \{0, \dots, b-1\}^{\mathbb{N}}$ for its base-*b* fractional digits (resolving dyadic-style ambiguities arbitrarily, or away from countable grid endpoints), and let $T$ denote the left shift on $\{0, \dots, b-1\}^{\mathbb{N}}$ equipped with the product topology and weak topology on Borel probability measures.

<a id="theorem-1-6"></a>
> **Theorem 1.6 (Arithmetic bounds admit extreme non-normality).** For every countable subset $E \subset \mathbb{R}$, there exists a transcendental number $x \in (0, 1) \setminus E$ satisfying both of the following properties:
>
> 1. For every pair of finite prime sets $P, D$ and every $\varepsilon > 0$, there exists $Q(x, P, D, \varepsilon) \ge 1$ such that
>   $$
>   \left|x - \frac{p}{q}\right| > \frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}}
>   $$
>   for all integers $q \ge Q(x, P, D, \varepsilon)$ and all nonzero integers $p$.
>
> 2. For every integer base $b \ge 2$, the set of subsequential weak limit points of the empirical digit measures
>   $$
>   \eta_{b, N}(x) = \frac{1}{N} \sum_{j=0}^{N-1} \delta_{T^j d_b(x)}
>   $$
>   coincides with the set of all $T$-invariant Borel probability measures on $\{0, \dots, b-1\}^{\mathbb{N}}$.
>
> Consequently, in every base $b \ge 2$, every digit has lower asymptotic frequency $0$ and upper asymptotic frequency $1$ in the expansion of $x$.

The extreme digit oscillation in (2) alone was established by Olsen [[22](#ref-olsen2004)] via Baire category. Theorem [1.6](#theorem-1-6) exhibits a single changing-base Cantor probability measure of full mass on whose typical points extreme non-normality coexists with every two-sided Ridout bound. Finite-prime rational approximation estimates therefore control early word repetitions and local block structure, yet they face a structural barrier before the asymptotic digit-frequency problem of whether $\pi$ is normal.

<a id="sec-1-1"></a>
### 1.1. Background and related work

For algebraic irrational numbers $\alpha$, Roth [[28](#ref-roth1955)] proved $\mu(\alpha) = 2$, and Ridout [[25](#ref-ridout1957), [26](#ref-ridout1958)] incorporated finitely many $p$-adic places on both numerators and denominators (see also Mahler [[20](#ref-mahler1961)] and Bugeaud [[7](#ref-bugeaud2004)]). In the denominator-only form for $\pi$, OpenAI [[23](#ref-openai2026)] resolved $\mu(\pi) = 2$ (culminating a classical sequence of irrationality bounds beginning with Mahler [[19](#ref-mahler1953)] and reaching $7.103205\dots$ in Zeilberger and Zudilin [[31](#ref-zeilberger-zudilin2020)]) via a separated-weight interpolation theorem combined with Laurent's interpolation determinant method [[17](#ref-laurent1991), [18](#ref-laurent2000)], and [[30](#ref-yu2026)] bridged from $\mu_b(\pi) = 1$ (in the notation of Amou and Bugeaud [[3](#ref-amou-bugeaud2010)]) to $S$-smooth denominators, continued-fraction prime factors [[14](#ref-erdos-mahler1939)], and superlogarithmic digit changes [[27](#ref-rivoal2008)].

Early subword repetitions and factor complexity in base-*b* expansions provide finer measures of digital randomness than single digit counts [[8](#ref-bugeaud2012)]. Adamczewski and Bugeaud [[1](#ref-adamczewski-bugeaud2007)] showed that algebraic irrationals have superlinear complexity and cannot be $k$-automatic (see also Bailey, Borwein, Crandall, and Pomerance [[4](#ref-bbcp2004)], Cobham [[12](#ref-cobham1972)], and Allouche and Shallit [[2](#ref-allouche-shallit2003)]). The initial non-repetitive complexity $r_b(k)$ was studied by Nicholson and Rampersad [[21](#ref-nicholson-rampersad2016)] and Bugeaud and Kim [[10](#ref-bugeaud-kim2017), [11](#ref-bugeaud-kim2019)]. While Bugeaud, Kaneko, and Kim [[9](#ref-bugeaud-kaneko-kim2025)] established $\limsup p_b(k)/k \ge 4/3$ under $\mu(x) = 2$, Kempner's [[15](#ref-kempner1916)] and Shallit's [[29](#ref-shallit1979)] lacunary binary number $\sum 2^{-2^m}$ shows that $\mu(x)=2$ falls short of $2$. The $b$-adic spacing bound from partial smoothness supplies the missing factor-separation estimate needed to reach $\limsup r_b(k)/k \ge 2$ and to defeat two-template blocks.

Borel [[6](#ref-borel1909)] proved that Lebesgue-almost every real number is normal in every base, whereas Olsen [[22](#ref-olsen2004)] proved that extremely non-normal numbers form a comeager set. Metric Diophantine constructions on Cantor-type measures—such as Pollington and Velani [[24](#ref-pollington-velani2005)], Das, Fishman, Simmons, and Urbański [[13](#ref-das-fishman-simmons-urbanski2018)], and Becher, Reimann, and Slaman [[5](#ref-becher-reimann-slaman2018)]—usually prescribe either the ordinary exponent or Hausdorff dimension. Theorem [1.6](#theorem-1-6) unites metric $p$-adic approximation across all finite prime sets $(P, D)$ with universal empirical limit behavior across all integer bases $b \ge 2$ on a single measure.

<a id="sec-1-2"></a>
### 1.2. Overview of the proofs

A natural obstacle arises when passing from pure $S$-smooth denominators $q$ to mixed fractions $p/q$: no single base divides all numerators and denominators, and the factor $s_P(|p|)s_D(q)$ may have size $q^\tau$ for any parameter $\tau \in [0, 2]$ (as when $s_D(q)$ scales like $q$, or $q$ is nearly prime while $p$ is $P$-smooth). How can one avoid losing the $\nu + \tau$ balance?

Assuming reduced counterexamples $p/q$ with $|\pi - p/q| \le s_P(|p|) s_D(q) q^{-2-\varepsilon}$, we orient each prime $\ell \in S = P \cup D$ to whichever side carries its valuation (taking denominators for $\ell \in P \cap D$ dividing $q$) and extract a subsequence on which the normalized logarithmic valuations $n_\ell(p, q)\log \ell / \lceil\log q\rceil$ converge to a fixed limit profile $(t_\ell)_{\ell \in S}$ with sum $\tau = \sum_{\ell \in S} t_\ell \in [0, 2]$. The remaining approximation exponent is $\nu = (2 + \varepsilon/2) - \tau > 0$.

Applying the separated-weight interpolation theorem [[23](#ref-openai2026)] along this profile produces a nonsingular $M \times M$ minor $\mathcal{M}_H$ whose rows correspond to centers $c_{ji} = 2\mathrm{i} j p_i/q_i$ ($0 \le j < K$). Proposition [2.3](#proposition-2-3) extends the analytic bound of [[23](#ref-openai2026), [30](#ref-yu2026)] to all $\nu > 0$ (even $\nu < 1$):

$$
\frac{\log|\Delta_H|}{MH} \le E_{\mathrm{an}} + o(1) + \max\left\{-\frac{c\eta^2 M}{H N_A(H)},\; -\nu\bigl(A(1-\eta) - \bar{w}_H\bigr)\right\}.
$$

On the arithmetic side, clearing the $q_i$ and truncated-logarithm denominators turns $\mathcal{M}_H$ into a Gaussian-integer matrix $\widetilde{\mathcal{M}}_H$ whose entries depend on $2\mathrm{i} j p_i + q_i G_i(t) + u_i$. Crucially, the *same* matrix $\widetilde{\mathcal{M}}_H$ admits two different multilinear row expansions:

- regrouping $q_i G_i(t) + u_i$ together expands rows along $j$-independent vectors $u^{\mathrm{num}}_{s', a}$ with coefficients divisible by high powers of each *numerator* prime $\ell$;

- regrouping $2\mathrm{i} j p_i + u_i$ together expands rows along $(j', k, a)$-vectors $u^{\mathrm{den}}_{j', k, a}$ with coefficients divisible by high powers of each *denominator* prime $\ell$.

Because distinct prime powers are coprime in $\mathbb{Z}$, prime-by-prime divisibility multiplies cleanly to bound $\log|\det \widetilde{\mathcal{M}}_H|$, upgrading the arithmetic lower bound to

$$
\frac{\log|\Delta_H|}{MH} \ge -1 + A(1-\eta)\tau_- + (1 - \tau_+)\bar{w}_H - E_{\mathrm{ar}},
$$

where $\tau_- \approx \tau \approx \tau_+$ (Figure [1](#fig-1)). Adding $\nu(A(1-\eta) - \bar{w}_H)$ to this lower bound cancels $\tau$ completely: $(\nu + \tau) - 1 = 1 + \varepsilon/2 > 1$, collapsing all profiles $(\tau, \nu)$ onto the single line $(s_0 - 1)(A(1-\eta) - \theta) > 1 - A(1-\eta)$ slicing across the interior of the admissible wedge $A^2 < \theta < A < 1$.

<a id="fig-1"></a>

<p align="center">
  <img src="figures/dual-expansions.svg" alt="Figure 1: Dual multilinear expansions and collapsed parameter wedge" width="720">
</p>

**Figure 1.** Left: dual multilinear expansions of the single cleared minor $\widetilde{\mathcal{M}}_H$ extracting prime powers from numerators and denominators simultaneously. Right: the sum $s_0 = \nu + \tau = 2 + \varepsilon/2 > 2$ collapses all valuation profiles onto one line $A = (1 + (s_0-1)\theta)/s_0$ entering the admissible wedge $A^2 < \theta < A < 1$.

For the base-*b* digits in Section [5](#sec-5), specializing Theorem [1.1](#theorem-1-1) to $P = \varnothing$ and $D = \{\text{primes dividing } b\}$ shows that whenever $b^k \mid q$, $|\pi - p/q| > b^k q^{-2-\eta}$. Applying this to $q = b^i(b^s - 1)$ rules out long closely separated equal factors $d[i, i+L) = d[i+s, i+s+L)$ once $L > s + \eta(i+s)$, which forces an infinite descent on earlier match positions unless $\limsup r_b(k)/k \ge 2$, and contradicts algebraic cancellation identities across fifteen consecutive length-*t* blocks.

Finally, in Section [6](#sec-6), we construct a Cantor-type measure $\lambda$ on $[0, 1]$ whose stages cycle infinitely often over all bases $b \ge 2$ and finite words $v$, writing periodic segments punctured by a sparse $1/j$ fraction of free digits. Because free digits occur at density $1/j \to 0$ yet diverge cumulatively between scales spaced by ratio $Q^{-\varepsilon}$, empirical measures converge to every invariant law while $\lambda$ enjoys superpolynomial two-scale decay $\exp(-c_\varepsilon u^{3/4})$ near separated rational centers grouped by $(s_P(|p|), s_D(q))$.

<a id="sec-1-3"></a>
### 1.3. Notation and conventions

Throughout the paper, $\mathbb{N} = \{0, 1, 2, \dots\}$, logarithms are natural, and $\log(1+t) = \sum_{k=1}^{\infty} (-1)^{k-1} t^k / k$ denotes the formal power series at $t = 0$. Multi-indices $\alpha \in \mathbb{N}^m$ have length $|\alpha| = \sum_{i=1}^m \alpha_i$, coordinatewise order $\alpha \le \beta$, and $\binom{\alpha}{\beta} = \prod_{i=1}^m \binom{\alpha_i}{\beta_i}$, where $\binom{u}{v} = 0$ if $v > u$. For $w \in (0, \infty)^m$, write $w \cdot \alpha = \sum_{i=1}^m w_i \alpha_i$. Given a real number $y$, write $\lfloor y \rfloor$, $\lceil y \rceil$, $\{y\} = y - \lfloor y \rfloor$, and $\|y\| = \min_{n \in \mathbb{Z}} |y - n|$. When working with $0^0$ inside multilinear expansions, we use the standard polynomial constant-term convention $0^0 = 1$. Empty sums equal $0$, and empty products and empty least common multiples equal $1$.

<a id="sec-1-4"></a>
### 1.4. AI Declaration

The author discloses the following contributions of artificial intelligence systems to this work. Initial derivations extending the fixed-base divisibility method to two-sided prime parts, subword repetitions, and the Cantor counterexample, together with the companion Lean 4 formalization, were produced using OpenAI's GPT-6.2 Astra. Subsequent mathematical restructuring, complete paper-level proofs, bibliographic cross-checking, and the primary drafting of this manuscript were carried out with Google Gemini, with assistance on synchronization tooling. Yin-Kai Yu formulated the research problem, built the AI-automated research environment, reviewed the manuscript with partial understanding of the technical details, and assumes authorial responsibility for the work. Formal correctness of the main statements is supported by the accompanying machine-checked Lean 4.36.0 development.

<a id="sec-2"></a>
## 2. Valuation profiles and the analytic upper bound

Throughout Sections [2](#sec-2)–[4](#sec-4), fix finite sets of primes $P, D$ and a real number $\varepsilon > 0$. Set $S = P \cup D$. We assume towards a contradiction that Theorem [1.1](#theorem-1-1) fails for reduced fractions, so there exist sequences $q \to \infty$ in $\mathbb{Z}_{\ge 1}$ and $p \in \mathbb{Z}$ with $\gcd(|p|, q) = 1$ and

<a id="eq-2-1"></a>
$$
\left|\pi - \frac{p}{q}\right| \le \frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}}. \tag{2.1}
$$

For $q \ge 2$, reducedness prevents $p = 0$. Since $s_P(|p|) \le |p|$ and $s_D(q) \le q$, the right-hand side of [(2.1)](#eq-2-1) is at most $|p/q|\, q^{-\varepsilon}$. Once $q^{-\varepsilon} < 1/2$, the triangle inequality gives $|p/q| - \pi \le |p/q|/2$, hence

$$
|p/q| \le 2\pi < 8 \qquad \text{and} \qquad p > 0, \qquad p/q \longrightarrow \pi.
$$

We orient each prime $\ell \in S$ towards whichever side of $p/q$ carries its valuation: primes in $P \setminus D$ point to the numerator, primes in $D \setminus P$ point to the denominator, and each prime $\ell \in P \cap D$ is assigned to the denominator when $\ell \mid q$ and to the numerator otherwise. Passing to a subsequence on which this finite assignment of $S = S_{\mathrm{num}} \sqcup S_{\mathrm{den}}$ is fixed, define

$$
n_\ell(p, q) = \begin{cases}
v_\ell(|p|), & \text{if } \ell \in S_{\mathrm{num}}, \\
v_\ell(q), & \text{if } \ell \in S_{\mathrm{den}}.
\end{cases}
$$

Because $\gcd(|p|, q) = 1$, no prime $\ell \in P \cap D$ can divide both $|p|$ and $q$, so every $\ell \in P$ with $\ell \mid p$ lies in $S_{\mathrm{num}}$ and every $\ell \in D$ with $\ell \mid q$ lies in $S_{\mathrm{den}}$. Consequently,

$$
\sum_{\ell \in S} n_\ell(p, q) \log \ell = \log\bigl(s_P(|p|)\, s_D(q)\bigr).
$$

Put $w(q) = \lceil \log q \rceil \in \mathbb{Z}_{\ge 1}$. Since $s_P(|p|) s_D(q) \le |p| q < 8q^2$, the nonnegative profile vector $\bigl(n_\ell(p, q) \log \ell / w(q)\bigr)_{\ell \in S}$ has coordinate sum at most $\log(8q^2)/w(q) \to 2$. By compactness, we extract a subsequence along which each coordinate converges to a limit $t_\ell \ge 0$ ($\ell \in S$), with total limit weight

$$
\tau = \sum_{\ell \in S} t_\ell \in [0, 2].
$$

(When $S = \varnothing$, $\tau = 0$.) Define

$$
s_0 = 2 + \frac{\varepsilon}{2}, \qquad \nu = s_0 - \tau \ge \frac{\varepsilon}{2} > 0.
$$

Notice that $\nu$ may be smaller than $1$ whenever $\tau > 1$. Because $w(q)/\log q \to 1$ and $\log(s_P(|p|)s_D(q))/w(q) \to \tau$, [(2.1)](#eq-2-1) yields $|\pi - p/q| \le q^{-2-\varepsilon + \tau + o(1)} \le q^{-\nu}$ along a tail of the subsequence. Moreover, for any prescribed box radius $\delta > 0$, passing to a tail gives

<a id="eq-2-2"></a>
$$
l_\ell w(q) \le n_\ell(p, q) \log \ell \le u_\ell w(q) \qquad (\ell \in S), \tag{2.2}
$$

where $l_\ell = \max(0, t_\ell - \delta)$ and $u_\ell = t_\ell + \delta$.

<a id="sec-2-1"></a>
### 2.1. Separated-weight interpolation

Let $m \ge 1$ be an integer. For positive rational numbers $W = (w_0, w_1, \dots, w_m)$, let $\mathcal{P}_W(H)$ be the complex vector space of polynomials $P(Y, X_1, \dots, X_m)$ supported on monomials $Y^h X^\alpha$ with $w_0 h + w \cdot \alpha \le H$, where $w = (w_1, \dots, w_m)$. For positive rational numbers $V = (v_0, v_1, \dots, v_m)$, let $\mathcal{J}_V(H)$ be the quotient of $\mathbb{C}[[t, u_1, \dots, u_m]]$ by the ideal of series whose monomials $t^s u^\beta$ all satisfy $v_0 s + v \cdot \beta \ge H$, where $v = (v_1, \dots, v_m)$.

<a id="theorem-2-1"></a>
> **Theorem 2.1 (Separated-weight interpolation [[23](#ref-openai2026), Theorem 2.1]).** Fix integers $m, K \ge 1$ and positive rational numbers $w_0, v_0, \theta$ with $0 < \theta < 1$ satisfying
>
> <a id="eq-2-3"></a>
> $$
> K\theta^m < 1 \qquad \text{and} \qquad K\frac{w_0}{v_0}\theta^m < 1. \tag{2.3}
> $$
>
> There exist successive lower thresholds for positive rational numbers $w_1, \dots, w_m$, each depending only on $(m, K, w_0, v_0, \theta)$ and the previously chosen weights $w_1, \dots, w_{i-1}$, with the following property. Set $W = (w_0, w_1, \dots, w_m)$ and $V = (v_0, w_1/\theta, \dots, w_m/\theta)$. For any complex numbers $c_{ji}$ ($0 \le j < K$, $1 \le i \le m$) such that $c_{0i}, \dots, c_{K-1,i}$ are pairwise distinct for each $i$, the linear map
>
> <a id="eq-2-4"></a>
> $$
> \mathcal{P}_W(H) \longrightarrow \bigoplus_{j=0}^{K-1} \mathcal{J}_V(H), \qquad
> P \longmapsto \Bigl(P\bigl(1+t,\; c_{j1} + G_1(t) + u_1, \dots,\; c_{jm} + G_m(t) + u_m\bigr)\Bigr)_{j=0}^{K-1} \tag{2.4}
> $$
>
> with $G_i(t) = \log(1+t)$ is surjective for all sufficiently large, sufficiently divisible integers $H$. The divisibility condition on $H$ depends only on $W$ and $V$, while the lower threshold on $H$ may also depend on the points $c_{ji}$.

<a id="sec-2-2"></a>
### 2.2. Setup of the interpolation matrix

Fix parameters $m, K \ge 1$ and $w_0, v_0, \theta \in \mathbb{Q} \cap (0,\infty)$ with $0 < \theta < 1$ satisfying [(2.3)](#eq-2-3), together with $F > 2/\theta$ and $\delta > 0$. Because the weight thresholds of Theorem [2.1](#theorem-2-1) do not depend on the centers $c_{ji}$, we may pick $m$ pairs $(p_i, q_i)$ ($1 \le i \le m$) successively from our convergent profile tail such that $q_i \ge 2$, $p_i > 0$, $|\pi - p_i/q_i| \le q_i^{-\nu}$, [(2.2)](#eq-2-2) holds for each $(p_i, q_i)$, and the weights $w_i = \lceil \log q_i \rceil \in \mathbb{Z}_{\ge 1}$ satisfy the successive thresholds of Theorem [2.1](#theorem-2-1). Set

$$
w_* = \min_{1 \le i \le m} w_i, \qquad r_i = \frac{2\mathrm{i} p_i}{q_i}, \qquad T_i = \Bigl\lceil \frac{F w_i}{v_0} \Bigr\rceil \ge 1, \qquad G_i(t) = \sum_{1 \le k < T_i} \frac{(-1)^{k-1}}{k} t^k.
$$

Since $F > 2/\theta$, we have $v_0 T_i \ge F w_i > w_i/\theta$, so $G_i(t) - \log(1+t)$ has $V$-weight strictly exceeding $w_i/\theta$. Substituting $u_i \mapsto u_i + G_i(t) - \log(1+t)$ therefore preserves surjectivity in [(2.4)](#eq-2-4) with $G_i(t)$ in place of $\log(1+t)$ and distinct centers $c_{ji} = j r_i$ ($0 \le j < K$).

In the monomial basis of $\mathcal{P}_W(H)$ (columns $\sigma = (h, \alpha)$ with $w_0 h + w \cdot \alpha \le H$) and coefficient basis of $\bigoplus_{j=0}^{K-1} \mathcal{J}_V(H)$ (rows $\rho = (j, s, \beta)$ with $0 \le j < K$ and $v_0 s + (w \cdot \beta)/\theta < H$), this map has $(\rho, \sigma)$-entry

<a id="eq-2-5"></a>
$$
[t^s u^\beta] (1+t)^h \prod_{i=1}^m \bigl(j r_i + G_i(t) + u_i\bigr)^{\alpha_i}. \tag{2.5}
$$

For each surjective degree $H$, choose an $M \times M$ full-row nonsingular submatrix $\mathcal{M}_H$ with determinant $\Delta_H = \det \mathcal{M}_H \ne 0$. Write

$$
\bar{w}_H = \frac{1}{MH} \sum_{\rho} w \cdot \beta_\rho, \qquad N_A(H) = \#\{a \in \mathbb{N}^m : w \cdot a \le A H\} \qquad (0 < A < 1).
$$

<a id="lemma-2-2"></a>
> **Lemma 2.2 (Simplex asymptotics).** With all parameters except $H$ fixed, as $H \to \infty$ we have
>
> $$
> M \sim \frac{K \theta^m H^{m+1}}{(m+1)!\, v_0 \prod_{i=1}^m w_i}, \qquad
> N_A(H) \sim \frac{(AH)^m}{m! \prod_{i=1}^m w_i},
> $$
>
> and $0 \le \bar{w}_H \le \theta$ for every $H > 0$.

*Proof.* Each row satisfies $0 \le w \cdot \beta_\rho < \theta(H - v_0 s_\rho) \le \theta H$, so $0 \le \bar{w}_H \le \theta$. Rescaling the defining inequalities $v_0 s + (w \cdot \beta)/\theta < H$ and $w \cdot a \le AH$ by $H^{-1}$ expresses $M/H^{m+1}$ and $N_A(H)/H^m$ as Riemann sums for the simplices $\{s \ge 0,\, \beta \in [0,\infty)^m : v_0 s + (w \cdot \beta)/\theta \le 1\}$ and $\{a \in [0,\infty)^m : w \cdot a \le A\}$, whose boundaries have measure zero. Evaluating their volumes gives both asymptotics. $\square$

<a id="sec-2-3"></a>
### 2.3. The analytic upper bound

Because [[23](#ref-openai2026)] states its analytic bound under $\nu > 2$ while our mixed exponent $\nu = s_0 - \tau > 0$ can be arbitrarily small, we verify here that the estimate holds for all $\nu > 0$ and all denominators $q_i \ge 2$.

<a id="proposition-2-3"></a>
> **Proposition 2.3 (Analytic upper bound).** Let $0 < A, \eta < 1$, and set $c = (\log 2)/4$. For every degree $H > 0$ at which $\mathcal{M}_H$ is defined,
>
> <a id="eq-2-6"></a>
> $$
> \frac{\log|\Delta_H|}{MH} \le E_{\mathrm{an}} + o(1) + \max\left\{-c \frac{\eta^2 M}{H N_A(H)},\; -\nu\bigl(A(1-\eta) - \bar{w}_H\bigr)\right\}, \tag{2.6}
> $$
>
> where
>
> $$
> E_{\mathrm{an}} = \frac{\nu}{F} + \frac{2\log 2}{v_0} + \frac{100K}{w_0} + \frac{\log 4 + \log(2K) + \nu + \log(200K)}{w_*},
> $$
>
> and $o(1) \to 0$ as $H \to \infty$, uniformly over the choice of the $M$ columns of $\mathcal{M}_H$.

*Proof.* Put $\omega = 2\pi\mathrm{i}$. For each $a \in \mathbb{N}^m$ and each selected column monomial $P(Y, X) = Y^h X^\alpha$, define the entire function $f_{a,P}(z) = [u^a] P(e^z, z + u_1, \dots, z + u_m) = \binom{\alpha}{a} e^{hz} z^{|\alpha|-|a|}$.

*Step 1: Exact row translation.* Set $\epsilon_i = j(r_i - \omega)$ and $\tau_i(t) = G_i(t) - \log(1+t)$. Writing $z = j\omega + \log(1+t)$ gives $e^z = 1+t$ and $j r_i + G_i(t) + u_i = z + u_i + \epsilon_i + \tau_i(t)$. Expanding [(2.5)](#eq-2-5) first in $u$ and then by the binomial theorem in $\epsilon_i + \tau_i(t)$ expresses each entry as

$$
\mathcal{M}_H(\rho, P) = \sum_{\substack{a \ge \beta \\ w \cdot a \le H}} \sum_{0 \le \gamma \le a-\beta} \sum_{k=0}^s \xi_{\rho;\, a, \gamma, k}\, [t^{s-k}] f_{a,P}\bigl(j\omega + \log(1+t)\bigr),
$$

where $\xi_{\rho;\, a, \gamma, k} = \binom{a}{\beta}\binom{a-\beta}{\gamma}\bigl(\prod_{i=1}^m \epsilon_i^{a_i - \beta_i - \gamma_i}\bigr)\bigl([t^k]\prod_{i=1}^m \tau_i(t)^{\gamma_i}\bigr)$ does not depend on $P$. Since $w_i \ge 1$ and $s < H/v_0$, each row $\rho$ is a linear combination of at most $Q_H = (\lfloor H \rfloor + 1)^{2m} (\lfloor H/v_0 \rfloor + 1)$ row vectors $\bigl([t^\ell] f_{a,P}(j\omega + \log(1+t))\bigr)_P$ with $a \ge \beta$, $w \cdot a \le H$, and $0 \le \ell \le s$.

Whenever $\xi_{\rho;\, a, \gamma, k} \ne 0$, vanishing of $\tau_i(t)$ to order $T_i \ge F w_i / v_0$ forces $w \cdot \gamma \le v_0 k / F < H/F$. On $|t| = 1/2$, $|\tau_i(t)| \le \sum_{n \ge T_i} 2^{-n}/n \le 1$, so Cauchy's estimate gives $|[t^k]\prod_i \tau_i(t)^{\gamma_i}| \le 2^k \le \exp(H(\log 2)/v_0)$. Furthermore, $w_i < \log q_i + 1$ and $\nu > 0$ imply $|\epsilon_i| \le 2K q_i^{-\nu} < 2K e^{\nu - \nu w_i}$. Since $\binom{a}{\beta}\binom{a-\beta}{\gamma} \le 4^{|a|}$ and $|a| \le H/w_*$, we obtain

$$
\log |\xi_{\rho;\, a, \gamma, k}| \le -\nu\, w \cdot (a - \beta) + H\left(\frac{\nu}{F} + \frac{\log 2}{v_0} + \frac{\log 4 + \log(2K) + \nu}{w_*}\right).
$$

*Step 2: Degree collisions.* Expanding $\Delta_H$ by multilinearity produces at most $Q_H^M$ terms $(\prod_\rho \xi_\rho)\det\mathcal{T}$, where row $\rho$ of $\mathcal{T}$ is $\bigl([t^{\ell_\rho}] f_{a_\rho, P}(j_\rho\omega + \log(1+t))\bigr)_P$. Let $n_a = \#\{\rho : a_\rho = a\}$. Put $R_0 = 100K$ and $E_{\mathrm{hol}} = 100K/w_0 + \log(200K)/w_*$. For $|z| \le R_0$, every selected column satisfies $|f_{a,P}(z)| \le 2^{|\alpha|} e^{h R_0} R_0^{|\alpha|} \le e^{H E_{\mathrm{hol}}}$. Expanding $f_{a,P}(z) = \sum_{n=0}^{\infty} c_{a,n,P}(z/R_0)^n$, Cauchy's estimate gives $|c_{a,n,P}| \le e^{H E_{\mathrm{hol}}}$, while on $|t| = 1/2$, $|j_\rho \omega + \log(1+t)| \le 2\pi(K-1) + \log 2 < R_0/2$ yields $\bigl|[t^{\ell_\rho}]((j_\rho\omega + \log(1+t))/R_0)^n\bigr| \le 2^{H/v_0} 2^{-n}$. Expanding $\det\mathcal{T}$ over all degree tuples $(n_\rho) \in \mathbb{N}^M$, any tuple with $(a_\rho, n_\rho) = (a_{\rho'}, n_{\rho'})$ for $\rho \ne \rho'$ produces equal rows and vanishes, forcing $\sum_\rho n_\rho \ge \sum_a \binom{n_a}{2} = \frac{1}{2}\sum_a n_a^2 - \frac{M}{2}$. Splitting $2^{-n_\rho} = 2^{-n_\rho/2} 2^{-n_\rho/2}$ and summing freely yields

$$
|\det \mathcal{T}| \le M!\, (1 - 2^{-1/2})^{-M} 2^{M/4} \exp\left(-c\sum_a n_a^2 + MH\Bigl(\frac{\log 2}{v_0} + E_{\mathrm{hol}}\Bigr)\right).
$$

*Step 3: Dichotomy.* If at least $\eta M$ rows have $w \cdot a_\rho \le AH$, Cauchy–Schwarz gives $\sum_a n_a^2 \ge \eta^2 M^2 / N_A(H)$ while $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge 0$. Otherwise, more than $(1-\eta)M$ rows satisfy $w \cdot a_\rho > AH$, yielding $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge MH(A(1-\eta) - \bar{w}_H)$. Taking logarithms and dividing by $MH$ adds $(\log(M!) + M\log Q_H + O(M))/(MH)$, which vanishes as $H \to \infty$ by Lemma [2.2](#lemma-2-2), proving [(2.6)](#eq-2-6). $\square$

<a id="sec-3"></a>
## 3. Dual row decompositions and two-sided divisibility

When every denominator is a power of a single base $b$, one expansion of the cleared interpolation minor suffices [[30](#ref-yu2026)]. In our mixed setting, numerator primes must extract divisors of $p_i$ while denominator primes must extract divisors of $q_i$. The crucial observation is that the *exact same* cleared Gaussian-integer matrix admits two dual row expansions tailored to those two sides.

<a id="sec-3-1"></a>
### 3.1. A multilinear mechanism for dual prime divisibility

Let $d_i = \operatorname{lcm}(1, \dots, T_i - 1)$ (with $d_i = 1$ when $T_i = 1$) and set

$$
D_H = \prod_{i=1}^m d_i^{\lfloor H/w_i \rfloor}, \qquad q^\alpha = \prod_{i=1}^m q_i^{\alpha_i}.
$$

Rescale each column $\sigma = (h, \alpha)$ of $\mathcal{M}_H$ by $q^\alpha$ and each row $\rho = (j, s, \beta)$ by $D_H q^{-\beta}$ to obtain the cleared matrix $\widetilde{\mathcal{M}}_H$:

<a id="eq-3-1"></a>
$$
\widetilde{\mathcal{M}}_H(\rho, \sigma) = D_H\, q^{\alpha - \beta}\, \mathcal{M}_H(\rho, \sigma) = D_H\, [t^s u^\beta] (1+t)^h \prod_{i=1}^m \bigl(2\mathrm{i} j p_i + q_i G_i(t) + u_i\bigr)^{\alpha_i}. \tag{3.1}
$$

To verify the second equality, expand $[u^\beta]\prod_i (j r_i + G_i(t) + u_i)^{\alpha_i} = \binom{\alpha}{\beta}\prod_i (j r_i + G_i(t))^{\alpha_i - \beta_i}$ in [(2.5)](#eq-2-5), absorb $q_i^{\alpha_i - \beta_i}$ via $q_i r_i = 2\mathrm{i} p_i$, and compare with the $u^\beta$ coefficient of the right-hand side.

To see in miniature why a single determinant extracts divisors from *both* $p_i$ and $q_i$, consider an integer $2 \times 2$ row-entry of the form $(2\mathrm{i} j p + q G(t) + u)^\alpha$.

- Viewing $2\mathrm{i} j p$ as the perturbation of $q G(t) + u$ writes row $\rho$ as a combination of $j$-independent vectors built from $(q G(t) + u)^\alpha$ weighted by powers of $2\mathrm{i} j p$; avoiding repeated labels extracts powers of $p$.

- Viewing $q G(t)$ as the perturbation of $2\mathrm{i} j p + u$ writes the *same* row $\rho$ as a combination of monomial vectors built from $(2\mathrm{i} j p + u)^\alpha$ weighted by powers of $q$; avoiding repeated labels extracts powers of $q$.

Because $\det \widetilde{\mathcal{M}}_H \in \mathbb{Z}[\mathrm{i}]$ is a single algebraic number invariant under how we expand it, distinct prime powers dividing it multiply cleanly. We first record the abstract ring divisibility lemma [[30](#ref-yu2026), Lemma 3.1].

<a id="lemma-3-1"></a>
> **Lemma 3.1 (Determinant divisibility over a commutative ring).** Let $R$ be a commutative ring, let $I$ and $J$ be finite index sets, and let $b \in R$. Suppose a matrix $U = (U_{i,k})_{i,k \in I}$ over $R$ admits a row decomposition
>
> $$
> U_i = \sum_{j \in J} b^{e(i, j)} c_{i, j}\, v_j \qquad (i \in I),
> $$
>
> where $c_{i, j} \in R$, $v_j \in R^I$, and $e(i, j) \in \mathbb{N}$. Suppose further that there exist functions $e_0 : I \to \mathbb{N}$ and $e_1 : J \to \mathbb{N}$, an integer $A_0 \in \mathbb{N}$, and a subset $J_{\mathrm{low}} \subseteq J$ such that:
>
> (i) whenever $c_{i, j} \ne 0$, we have $e(i, j) = e_1(j) - e_0(i) \ge 0$, and
>
> (ii) for every $j \in J \setminus J_{\mathrm{low}}$, we have $e_1(j) \ge A_0$.
>
> Then $b^\kappa$ divides $\det U$ in $R$, where $\kappa = \max\bigl\{0,\; (|I| - |J_{\mathrm{low}}|) A_0 - \sum_{i \in I} e_0(i)\bigr\}$.

*Proof.* Expanding $\det U$ by row multilinearity gives $\sum_{\tau : I \to J} \bigl(\prod_{i \in I} b^{e(i, \tau(i))} c_{i, \tau(i)}\bigr) \det(v_{\tau(i)})_{i \in I}$. Non-injective maps $\tau$ repeat a row and vanish, and maps with some $c_{i, \tau(i)} = 0$ also vanish. For every remaining injective map $\tau$, at least $|I| - |J_{\mathrm{low}}|$ elements $i \in I$ satisfy $\tau(i) \notin J_{\mathrm{low}}$, hence $e_1(\tau(i)) \ge A_0$. By (i), each $e(i, \tau(i)) = e_1(\tau(i)) - e_0(i) \ge 0$, so summing over $i \in I$ shows $\sum_{i \in I} e(i, \tau(i)) \ge \max\bigl\{0, (|I| - |J_{\mathrm{low}}|) A_0 - \sum_{i \in I} e_0(i)\bigr\} = \kappa$. Thus $b^\kappa$ divides every surviving term, and hence divides $\det U$. $\square$

<a id="sec-3-2"></a>
### 3.2. The numerator and denominator row decompositions

Let $\mathcal{A}_H = \{a \in \mathbb{N}^m : w \cdot a \le H\}$. Define the two finite label sets

$$
\mathcal{J}^{\mathrm{num}}_H = \{0, 1, \dots, \lfloor H/v_0 \rfloor\} \times \mathcal{A}_H, \qquad
\mathcal{J}^{\mathrm{den}}_H = \{0, 1, \dots, K-1\} \times \{0, 1, \dots, \lfloor H/w_0 \rfloor\} \times \mathcal{A}_H.
$$

For each $(s', a) \in \mathcal{J}^{\mathrm{num}}_H$ and each selected column $\sigma = (h, \alpha)$, put

$$
u^{\mathrm{num}}_{s', a}(\sigma) = D_H\, [t^{s'} u^a] (1+t)^h \prod_{i=1}^m \bigl(q_i G_i(t) + u_i\bigr)^{\alpha_i} \in \mathbb{Z},
$$

since $\alpha_i \le \lfloor H/w_i \rfloor$ and $d_i G_i(t) \in \mathbb{Z}[t]$ guarantee integrality. For each $(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H$ and $\sigma = (h, \alpha)$, define

$$
u^{\mathrm{den}}_{j', k, a}(\sigma) = \begin{cases}
\displaystyle \binom{h}{k} \binom{\alpha}{a} \prod_{i=1}^m (2\mathrm{i} j' p_i)^{\alpha_i - a_i}, & \text{if } a \le \alpha \text{ and } k \le h, \\
0, & \text{otherwise,}
\end{cases}
$$

which lies in $\mathbb{Z}[\mathrm{i}]$ cleanly with our polynomial convention $0^0 = 1$ when $j' = 0$ and $\alpha_i = a_i$.

<a id="lemma-3-2"></a>
> **Lemma 3.2 (Dual row decompositions).** For every prime $\ell \in S$, define the $\ell$-adic weight function $e_\ell(a) = \sum_{i=1}^m n_\ell(p_i, q_i) a_i$ for $a \in \mathbb{N}^m$. Let $\rho = (j, s, \beta)$ be any row of $\mathcal{M}_H$.
>
> (a) **Numerator decomposition.** For $(s', a) \in \mathcal{J}^{\mathrm{num}}_H$, put
>   $$
>   c^{\mathrm{num}}_{\rho;\, s', a} = \begin{cases}
>   \displaystyle \binom{a}{\beta} \prod_{i=1}^m (2\mathrm{i} j)^{a_i - \beta_i} \Bigl(\prod_{i=1}^m p_i^{a_i - \beta_i}\Bigr) \ell^{-\max\{0,\, e_\ell(a) - e_\ell(\beta)\}}, & \text{if } s' = s \text{ and } a \ge \beta, \\
>   0, & \text{otherwise,}
>   \end{cases}
>   $$
>   where $\ell \in S_{\mathrm{num}}$. Then $c^{\mathrm{num}}_{\rho;\, s', a} \in \mathbb{Z}[\mathrm{i}]$ and
>   <a id="eq-3-2"></a>
>   $$
>   \bigl(\widetilde{\mathcal{M}}_H\bigr)_\rho = \sum_{(s', a) \in \mathcal{J}^{\mathrm{num}}_H} \ell^{\max\{0,\, e_\ell(a) - e_\ell(\beta)\}}\, c^{\mathrm{num}}_{\rho;\, s', a}\, u^{\mathrm{num}}_{s', a}. \tag{3.2}
>   $$
>
> (b) **Denominator decomposition.** For $(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H$, put
>   $$
>   c^{\mathrm{den}}_{\rho;\, j', k, a} = \begin{cases}
>   \displaystyle \binom{a}{\beta}\, \ell^{-\max\{0,\, e_\ell(a) - e_\ell(\beta)\}} q^{a - \beta} D_H [t^{s-k}] \prod_{i=1}^m G_i(t)^{a_i - \beta_i}, & \text{if } j' = j,\; k \le s,\; a \ge \beta, \\
>   0, & \text{otherwise,}
>   \end{cases}
>   $$
>   where $\ell \in S_{\mathrm{den}}$. Then $c^{\mathrm{den}}_{\rho;\, j', k, a} \in \mathbb{Z}$ and
>   <a id="eq-3-3"></a>
>   $$
>   \bigl(\widetilde{\mathcal{M}}_H\bigr)_\rho = \sum_{(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H} \ell^{\max\{0,\, e_\ell(a) - e_\ell(\beta)\}}\, c^{\mathrm{den}}_{\rho;\, j', k, a}\, u^{\mathrm{den}}_{j', k, a}. \tag{3.3}
>   $$

*Proof.* For (a), put $Q_{\sigma}(t, u) = D_H (1+t)^h \prod_{i=1}^m (q_i G_i(t) + u_i)^{\alpha_i}$. Since $v_0 s < H$, we have $s \le \lfloor H/v_0 \rfloor$, and $w \cdot \alpha \le H$ forces $[u^a] Q_\sigma(t, u) = 0$ unless $w \cdot a \le H$. Applying the polynomial shift identity $[u^\beta] Q_\sigma(t, u + z) = \sum_{a \ge \beta} \binom{a}{\beta} z^{a-\beta} [u^a] Q_\sigma(t, u)$ with $z_i = 2\mathrm{i} j p_i$ in [(3.1)](#eq-3-1) yields [(3.2)](#eq-3-2). Whenever $\ell \in S_{\mathrm{num}}$ and $a \ge \beta$, we have $n_\ell(p_i, q_i) = v_\ell(p_i)$, so $\ell^{e_\ell(a) - e_\ell(\beta)}$ divides $\prod_{i=1}^m p_i^{a_i - \beta_i}$ in $\mathbb{Z}$, proving $c^{\mathrm{num}}_{\rho;\, s', a} \in \mathbb{Z}[\mathrm{i}]$.

For (b), take $\sigma = (h, \alpha)$. If $\beta_i > \alpha_i$ for some $i$, both sides of [(3.3)](#eq-3-3) vanish. When $\beta \le \alpha$, expanding $[u^\beta]\prod_{i=1}^m (2\mathrm{i} j p_i + q_i G_i(t) + u_i)^{\alpha_i} = \binom{\alpha}{\beta}\prod_{i=1}^m (2\mathrm{i} j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$, expanding $(1+t)^h$, and applying the binomial theorem to each factor $(2\mathrm{i} j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$ with $\binom{\alpha}{\beta}\binom{\alpha-\beta}{a-\beta} = \binom{\alpha}{a}\binom{a}{\beta}$ yields [(3.3)](#eq-3-3) (extending sums over $a \in \mathcal{A}_H$ and $k \le \lfloor H/w_0 \rfloor$ adds only zero terms). Since $a \in \mathcal{A}_H$ gives $a_i - \beta_i \le \lfloor H/w_i \rfloor$ and $d_i G_i(t) \in \mathbb{Z}[t]$, $D_H [t^{s-k}]\prod_{i=1}^m G_i(t)^{a_i - \beta_i}$ is an integer. Moreover, when $\ell \in S_{\mathrm{den}}$, $n_\ell(p_i, q_i) = v_\ell(q_i)$, so $\ell^{e_\ell(a) - e_\ell(\beta)}$ divides $\prod_{i=1}^m q_i^{a_i - \beta_i}$ in $\mathbb{Z}$, showing $c^{\mathrm{den}}_{\rho;\, j', k, a} \in \mathbb{Z}$. $\square$

<a id="sec-3-3"></a>
### 3.3. The two-sided arithmetic lower bound

Write $N_{\mathrm{num}}(H) = (1 + \lfloor H/v_0 \rfloor) N_A(H)$ and $N_{\mathrm{den}}(H) = K (1 + \lfloor H/w_0 \rfloor) N_A(H)$ for the bounds on low-weight labels in $\mathcal{J}^{\mathrm{num}}_H$ and $\mathcal{J}^{\mathrm{den}}_H$, and let $\tau_- = \sum_{\ell \in S} l_\ell$ and $\tau_+ = \sum_{\ell \in S} u_\ell$ from [(2.2)](#eq-2-2).

<a id="proposition-3-3"></a>
> **Proposition 3.3 (Two-sided arithmetic lower bound).** Let $0 < A, \eta < 1$, and put $\Lambda = 4\log 2$. For any degree $H > 0$ at which $\mathcal{M}_H$ is defined and satisfies
>
> <a id="eq-3-4"></a>
> $$
> N_{\mathrm{num}}(H) \le \eta M \qquad \text{and} \qquad N_{\mathrm{den}}(H) \le \eta M, \tag{3.4}
> $$
>
> we have
>
> <a id="eq-3-5"></a>
> $$
> \frac{\log|\Delta_H|}{MH} \ge -1 + A(1-\eta)\tau_- + (1 - \tau_+)\bar{w}_H - E_{\mathrm{ar}}, \tag{3.5}
> $$
>
> where
>
> $$
> E_{\mathrm{ar}} = \frac{\Lambda F m}{v_0} + \frac{\theta}{w_*}.
> $$

*Proof.* Fix any prime $\ell \in S$, and put $A_\ell = \lceil l_\ell A H / \log \ell \rceil \in \mathbb{N}$ (since $l_\ell \ge 0$, $A, H > 0$, $\log \ell > 0$). Let $J_{\mathrm{low}}$ consist of those labels in $\mathcal{J}^{\mathrm{num}}_H$ (if $\ell \in S_{\mathrm{num}}$) or $\mathcal{J}^{\mathrm{den}}_H$ (if $\ell \in S_{\mathrm{den}}$) with $w \cdot a \le A H$. By [(3.4)](#eq-3-4), $|J_{\mathrm{low}}| \le \eta M$. For every high label $w \cdot a > AH$, [(2.2)](#eq-2-2) gives

$$
e_\ell(a) \log \ell = \sum_{i=1}^m a_i n_\ell(p_i, q_i) \log \ell \ge l_\ell \sum_{i=1}^m a_i w_i = l_\ell (w \cdot a) > l_\ell A H,
$$

so $e_\ell(a) \ge A_\ell$. Applying Lemma [3.1](#lemma-3-1) in $R = \mathbb{Z}[\mathrm{i}]$ to $U = \widetilde{\mathcal{M}}_H$ via Lemma [3.2](#lemma-3-2) with $e_0(\rho) = e_\ell(\beta_\rho)$, $e_1 = e_\ell(a)$, and $b = \ell$ shows that $\ell^{b_\ell}$ divides $\det \widetilde{\mathcal{M}}_H$ in $\mathbb{Z}[\mathrm{i}]$, where

$$
b_\ell = \max\Bigl\{0,\; (M - |J_{\mathrm{low}}|) A_\ell - \sum_{\rho} e_\ell(\beta_\rho)\Bigr\}.
$$

Because $\det \widetilde{\mathcal{M}}_H = X + \mathrm{i} Y \in \mathbb{Z}[\mathrm{i}]$ is divisible by $\ell^{b_\ell}$ for each $\ell \in S$, both integers $X, Y \in \mathbb{Z}$ are divisible by $\ell^{b_\ell}$ for every $\ell \in S$, and hence by $\prod_{\ell \in S} \ell^{b_\ell}$. Since $\det \widetilde{\mathcal{M}}_H \ne 0$, at least one of $|X|, |Y|$ is positive, so $|\det \widetilde{\mathcal{M}}_H| \ge \prod_{\ell \in S} \ell^{b_\ell}$ (including when $S = \varnothing$). Using $M - |J_{\mathrm{low}}| \ge (1-\eta)M$, $A_\ell \log \ell \ge l_\ell AH$, and [(2.2)](#eq-2-2) on $\sum_\rho e_\ell(\beta_\rho) \log \ell \le u_\ell \sum_\rho w \cdot \beta_\rho = u_\ell M H \bar{w}_H$, summing over $\ell \in S$ yields

$$
\log|\det \widetilde{\mathcal{M}}_H| \ge \sum_{\ell \in S} b_\ell \log \ell \ge M H \bigl(A(1-\eta)\tau_- - \tau_+ \bar{w}_H\bigr).
$$

On the other hand, undoing the column and row rescalings in [(3.1)](#eq-3-1) gives

$$
\log|\det \widetilde{\mathcal{M}}_H| = M \log D_H - \sum_\rho \sum_{i=1}^m \beta_{\rho,i} \log q_i + \sum_\sigma \sum_{i=1}^m \alpha_{\sigma,i} \log q_i + \log|\Delta_H|.
$$

Here $\sum_\sigma \sum_{i=1}^m \alpha_{\sigma,i}\log q_i \le \sum_\sigma w \cdot \alpha_\sigma \le MH$. Using $\log q_i > w_i - 1$ and $\sum_{i=1}^m \beta_{\rho, i} \le (w \cdot \beta_\rho)/w_*$, we have

$$
\sum_\rho \sum_{i=1}^m \beta_{\rho,i} \log q_i \ge \sum_\rho w \cdot \beta_\rho - \frac{1}{w_*} \sum_\rho w \cdot \beta_\rho = MH\Bigl(\bar{w}_H - \frac{\bar{w}_H}{w_*}\Bigr) \ge MH\Bigl(\bar{w}_H - \frac{\theta}{w_*}\Bigr),
$$

since $\bar{w}_H \le \theta$ by Lemma [2.2](#lemma-2-2).

Finally, to bound $\log D_H$, we recall the elementary bound $\log \operatorname{lcm}(1, \dots, N) \le \Lambda N$ for every integer $N \ge 0$. For $N = 0$ both sides vanish; for $\ell \ge 1$, any prime power $p^r \in (\ell, 2\ell]$ contributes $1$ to $v_p\bigl(\binom{2\ell}{\ell}\bigr) = \sum_{k \ge 1}\bigl(\lfloor 2\ell/p^k \rfloor - 2\lfloor \ell/p^k \rfloor\bigr)$, while at most one power of $p$ lies in $(\ell, 2\ell]$, so $\operatorname{lcm}(1,\dots,2\ell)/\operatorname{lcm}(1,\dots,\ell)$ divides $\binom{2\ell}{\ell} \le 4^\ell$. Multiplying over $\ell = 1, 2, \dots, 2^r$ with $2^r < N \le 2^{r+1}$ gives $\operatorname{lcm}(1,\dots,N) \le 4^{2^{r+1}-1} < 4^{2N}$, so $\log \operatorname{lcm}(1,\dots,N) \le \Lambda N$. Applying this to $T_i - 1 < F w_i / v_0$ yields

$$
\frac{\log D_H}{H} = \sum_{i=1}^m \frac{\lfloor H/w_i \rfloor}{H} \log \operatorname{lcm}(1, \dots, T_i - 1) < \frac{\Lambda F m}{v_0}.
$$

Combining these bounds proves [(3.5)](#eq-3-5). $\square$

<a id="sec-4"></a>
## 4. Parameter selection and proof of Theorem [1.1](#theorem-1-1)

We now choose parameters in strict dependency order (Table [1](#tab-1)) so that the analytic bound [(2.6)](#eq-2-6) and arithmetic bound [(3.5)](#eq-3-5) contradict one another.

<a id="lemma-4-1"></a>
> **Lemma 4.1 (Admissible parameter wedge).** For every real number $s > 1$, there exist rational numbers $\theta, A, B, C, \eta \in (0, 1)$ with $C > 1$ such that
>
> <a id="eq-4-1"></a>
> $$
> A^2 < \theta < A < B < \min\Bigl\{\frac{1}{C},\; C\theta\Bigr\}, \qquad C > \frac{A}{\theta} > 1, \qquad C\theta < 1, \tag{4.1}
> $$
>
> and
>
> $$
> s\bigl(A(1-\eta) - \theta\bigr) - \bigl(1 - A(1-\eta)\bigr) > 0.
> $$

*Proof.* Pick a rational number $\lambda \in \bigl(1/2,\, s/(s+1)\bigr)$, which is nonempty since $s > 1$. For a sufficiently small rational $\delta_0 > 0$, set $\theta = 1 - \delta_0$ and $A = 1 - \lambda \delta_0$. Then $0 < \theta < A < 1$, $\theta - A^2 = (2\lambda - 1)\delta_0 - \lambda^2 \delta_0^2 > 0$, and $s(A - \theta) - (1 - A) = \bigl(s - (s+1)\lambda\bigr)\delta_0 > 0$. Because $A^2 < \theta < A$, the interval $(A/\theta, 1/A)$ is nonempty with $A/\theta > 1$; choose any rational $C$ inside it, forcing $C\theta < 1$ and $A < \min\{1/C, C\theta\}$. Pick any rational $B \in (A, \min\{1/C, C\theta\})$, and finally take a sufficiently small rational $\eta \in (0, 1)$ preserving the strict inequality above. $\square$

<a id="tab-1"></a>

**Table 1.** Strict dependency order of parameter choices in the proof of Theorem [1.1](#theorem-1-1).

| Stage | Parameters chosen | Dependencies and governing constraints |
| --- | --- | --- |
| 1 | $\theta, A, B, C, \eta \in \mathbb{Q}$ | Depends on $s_0 - 1 = 1 + \varepsilon/2$, giving $a > \theta$ and $s_0 a - (s_0 - 1)\theta - 1 > 0$ |
| 2 | Profile box radius $\delta > 0$ | Small enough that $G = (\nu + \tau_-)a - (\nu + \tau_+ - 1)\theta - 1 > 0$ and $\tau_+ - \tau_- \le 1$ |
| 3 | Truncation factor $F > 2/\theta$ | Depends on $\nu, \theta, G$, making $\nu/F < \kappa/4$ |
| 4 | Dimension data $m, K, w_0, v_0$ | Ensures $cL > 2$, $N_{\mathrm{num}}/M < \eta/2$, $N_{\mathrm{den}}/M < \eta/2$, and $(w_0, v_0)$ error $< \kappa/4$ |
| 5 | Pairs $(p_i, q_i)_{i=1}^m$ | Meets Theorem [2.1](#theorem-2-1) thresholds, [(2.2)](#eq-2-2), and $w_*$ budget $< \kappa/4$ |
| 6 | Degree $H \to \infty$ | Full-row minor $\Delta_H \ne 0$ exists and remainder $o(1) \to 0$ |

*Proof of Theorem [1.1](#theorem-1-1).* Recall our reduced counterexample subsequence with limit profile sum $\tau \in [0, 2]$, $s_0 = 2 + \varepsilon/2$, and $\nu = s_0 - \tau > 0$. Write $a = A(1-\eta)$.

*Stages 1–2.* Apply Lemma [4.1](#lemma-4-1) with $s = s_0 - 1 = 1 + \varepsilon/2 > 1$ to obtain rational $\theta, A, B, C, \eta \in (0,1)$ and $C > 1$ satisfying [(4.1)](#eq-4-1) and $(s_0 - 1)(a - \theta) > 1 - a$, or equivalently

$$
s_0 a - (s_0 - 1)\theta - 1 > 0, \qquad a > \theta.
$$

In the box [(2.2)](#eq-2-2), $\tau_- \to \tau$ and $\tau_+ \to \tau$ as $\delta \downarrow 0$. Fix $\delta > 0$ sufficiently small that $\tau_+ - \tau_- \le 1$ and

<a id="eq-4-2"></a>
$$
G := (\nu + \tau_-) a - (\nu + \tau_+ - 1)\theta - 1 > 0, \tag{4.2}
$$

noting also that $\nu + \tau_+ \ge \nu + \tau = s_0 > 2$, so $\nu + \tau_+ - 1 > 1 > 0$. Set $\kappa = \min(G, 1/2) > 0$.

*Stages 3–4.* Choose $F > 2/\theta$ large enough that $\nu/F < \kappa/4$. For candidate integers $m \ge 1$, put $K = \lfloor C^m \rfloor$, $w_0 = B^{-m}$, and $v_0 = 2K \theta^m w_0$. Once $m$ is large enough that $K \ge 1$, [(2.3)](#eq-2-3) holds since $C\theta < 1$. By Lemma [2.2](#lemma-2-2), for fixed $m$,

$$
\begin{aligned}
L := \lim_{H \to \infty} \frac{\eta^2 M}{H N_A(H)} &= \frac{\eta^2}{2(m+1)}\left(\frac{B}{A}\right)^m, \\
\lim_{H \to \infty} \frac{N_{\mathrm{num}}(H)}{M} &= \frac{m+1}{K}\left(\frac{A}{\theta}\right)^m, \qquad
\lim_{H \to \infty} \frac{N_{\mathrm{den}}(H)}{M} = 2(m+1) K A^m.
\end{aligned}
$$

As $m \to \infty$, [(4.1)](#eq-4-1) ensures $B/A > 1$, $A/(C\theta) < 1$, $CA < 1$, $CB < 1$, and $C\theta/B > 1$, so $L \to \infty$, both label ratios tend to $0$, $K/w_0 \le (CB)^m \to 0$, and $v_0 \sim 2(C\theta/B)^m \to \infty$. Pick $m$ large enough that $K \ge 1$, $cL > 2$, both label limits lie below $\eta/2$, and $(\Lambda Fm + 2\log 2)/v_0 + 100K/w_0 < \kappa/4$.

*Stages 5–6 and contradiction.* Select $m$ pairs $(p_i, q_i)$ from the profile tail meeting the successive thresholds of Theorem [2.1](#theorem-2-1), [(2.2)](#eq-2-2), and making all $w_*$-denominator terms in $E_{\mathrm{an}} + E_{\mathrm{ar}}$ sum to less than $\kappa/4$. Then $E_{\mathrm{an}} + E_{\mathrm{ar}} < 3\kappa/4$. Pick a sufficiently large surjective degree $H$ for which $\Delta_H \ne 0$, [(3.4)](#eq-3-4) holds, $c \eta^2 M / (H N_A(H)) > 3/2$, and $|o(1)| < \kappa/4$. Put $D_0 = -1 + a\tau_- + (1 - \tau_+)\bar{w}_H$. Using $0 \le \bar{w}_H \le \theta < a$ and $\tau_+ - \tau_- \le 1$, we have

$$
a\tau_- + (1 - \tau_+)\bar{w}_H = \tau_-(a - \bar{w}_H) + (1 + \tau_- - \tau_+)\bar{w}_H \ge 0,
$$

so $D_0 \ge -1$. At the same time, because $\nu + \tau_+ - 1 > 0$ and $\bar{w}_H \le \theta$,

$$
D_0 + \nu(a - \bar{w}_H) = (\nu + \tau_-)a - (\nu + \tau_+ - 1)\bar{w}_H - 1 \ge (\nu + \tau_-)a - (\nu + \tau_+ - 1)\theta - 1 = G.
$$

Thus $D_0 - \max\{-c\eta^2 M/(H N_A(H)),\, -\nu(a - \bar{w}_H)\} \ge \min(1/2, G) = \kappa > E_{\mathrm{an}} + E_{\mathrm{ar}} + |o(1)|$, making [(2.6)](#eq-2-6) and [(3.5)](#eq-3-5) incompatible. This proves Theorem [1.1](#theorem-1-1) for all reduced fractions $p/q$.

Finally, let $p \ne 0$ and $q \ge 1$ be arbitrary, and write $p = g p'$, $q = g q'$ with $g = \gcd(|p|, q) \ge 1$ and $\gcd(|p'|, q') = 1$. Since $s_P(g) s_D(g) \le g^2$, we have

$$
\frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}} = \frac{s_P(g) s_D(g)}{g^{2+\varepsilon}} \cdot \frac{s_P(|p'|)\, s_D(q')}{(q')^{2+\varepsilon}} \le \frac{s_P(|p'|)\, s_D(q')}{(q')^{2+\varepsilon}}.
$$

Let $Q_0$ be the threshold established for reduced fractions. If $q' \ge Q_0$, the reduced case gives $|\pi - p/q| = |\pi - p'/q'| > s_P(|p'|)s_D(q')(q')^{-2-\varepsilon} \ge s_P(|p|)s_D(q) q^{-2-\varepsilon}$. On the other hand, there are only finitely many reduced fractions $p'/q'$ with $q' < Q_0$ and $|p'/q'| < 8$. Since $\pi$ is irrational, $\mu_0 := \min\{|\pi - p'/q'| : q' < Q_0,\, |p'/q'| < 8\} > 0$, whereas the right-hand side of [(1.1)](#eq-1-1) is at most $|p'/q'| q^{-\varepsilon} \le 8 q^{-\varepsilon}$ (while for $|p'/q'| \ge 8$, $|\pi - p'/q'| \ge 8 - \pi > 4$ while [(1.1)](#eq-1-1) can only fail if the right-hand side exceeds $4$, impossible when $q^{-\varepsilon} < 1/2$ because $|p'/q'| \le 2\pi$ whenever [(2.1)](#eq-2-1) holds). Taking $q$ large enough that $8 q^{-\varepsilon} < \min(\mu_0, 4)$ completes the proof for all unreduced fractions. $\square$

<a id="sec-5"></a>
## 5. Continued fractions, subword repetitions, and block templates

In this section we deduce Corollary [1.2](#corollary-1-2), Theorem [1.3](#theorem-1-3), Theorem [1.4](#theorem-1-4), and Corollary [1.5](#corollary-1-5) from Theorem [1.1](#theorem-1-1).

<a id="sec-5-1"></a>
### 5.1. Prime parts along the convergents

*Proof of Corollary [1.2](#corollary-1-2).* By the classical theory of simple continued fractions [[16](#ref-khinchin1964)], the convergents $p_j/q_j$ satisfy $q_j \to \infty$ and $|\pi - p_j/q_j| < q_j^{-2}$ for all $j \ge 1$. Applying Theorem [1.1](#theorem-1-1) with any fixed $\varepsilon > 0$ gives $1 \le s_P(|p_j|)\, s_D(q_j) < q_j^{\varepsilon}$ for all sufficiently large $j$. Taking logarithms yields $0 \le \log\bigl(s_P(|p_j|)\, s_D(q_j)\bigr)/\log q_j < \varepsilon$, proving the limit. $\square$

When $P = \varnothing$, Corollary [1.2](#corollary-1-2) forces the greatest prime factor of $q_j$ to tend to infinity, recovering [[30](#ref-yu2026), Corollary 1.3] and further showing that even partial fixed-prime powers in both $p_j$ and $q_j$ have exponent $o(1)$.

<a id="sec-5-2"></a>
### 5.2. Separation of equal factors

Fix an integer base $b \ge 2$ and let $d = (d_k)_{k \ge 0} \in \{0, \dots, b-1\}^{\mathbb{N}}$ be the fractional digits of $\pi$ in base $b$. Taking $P = \varnothing$ and $D = \{\text{primes dividing } b\}$ in Theorem [1.1](#theorem-1-1) yields $s_D(q) \ge b^k$ whenever $b^k \mid q$, hence for every $\eta > 0$ and all sufficiently large $q \in \mathbb{Z}_{\ge 1}$,

<a id="eq-5-1"></a>
$$
b^k \mid q \quad \Longrightarrow \quad \left|\pi - \frac{p}{q}\right| > b^k q^{-2-\eta} \qquad (k \in \mathbb{N},\; p \in \mathbb{Z}), \tag{5.1}
$$

where $p = 0$ is immediate from $b^k \le q$.

<a id="lemma-5-1"></a>
> **Lemma 5.1 (Separation of equal factors).** For every $\eta > 0$, if $s \ge 1$, $i + s$ is sufficiently large, and $d[i, i+L) = d[i+s, i+s+L)$, then
>
> $$
> L \le s + \eta(i+s).
> $$
>
> Consequently, for each fixed $C > 0$, equal factors of length $L$ with starts $i < i + s \le Ck$ satisfy $L \le s + o_C(k)$ as $k \to \infty$, uniformly in both starts and in $L$.

*Proof.* Set $q = b^i(b^s - 1)$ and $p = \lfloor b^{i+s}\pi \rfloor - \lfloor b^i\pi \rfloor$. Since $\{b^{i+s}\pi\}$ and $\{b^i\pi\}$ agree in their first $L$ base-*b* digits, $|q\pi - p| = |\{b^{i+s}\pi\} - \{b^i\pi\}| \le b^{-L}$. Because $q \ge b^{i+s}/2$, [(5.1)](#eq-5-1) applies once $i + s$ is sufficiently large (with $\eta/2$ in place of $\eta$, absorbing the constant factor $2$), giving

$$
b^{i+L} \le \frac{b^i}{|\pi - p/q|} < q^{1 + \eta} \le b^{(1+\eta)(i+s)},
$$

whence $L \le s + \eta(i+s)$. For the uniform assertion, fix $\delta_1 > 0$ and take $\eta < \delta_1 / C$. Each of the finitely many pairs of starts $(i, i+s)$ below the threshold from the first part has finite longest common prefix (as $\pi$ is irrational). Hence for all sufficiently large $k$, every pair with $i + s \le Ck$ satisfies $L - s \le \delta_1 k$. $\square$

<a id="sec-5-3"></a>
### 5.3. The first repeated factor

Recall that $r_b(k) \ge 1$ is the least position $r > 0$ at which $d[r, r+k)$ repeats an earlier factor $d[i, i+k)$ with $i < r$. By definition, $d[0, k), d[1, 1+k), \dots, d[r_b(k)-1, r_b(k)-1+k)$ are pairwise distinct, so $p_b(k) \ge r_b(k)$. Clearly $r_b(k)$ is nondecreasing, and $r_b(k) \to \infty$ as $k \to \infty$ (otherwise two fixed starts would match for all lengths, making $\pi$ eventually periodic).

*Proof of Theorem [1.3](#theorem-1-3).* For each $k \ge 1$, let $i(k) < r_b(k)$ be the unique earlier start matching $d[r_b(k), r_b(k)+k)$ (uniqueness follows from minimality of $r_b(k)$). Whenever $r_b(k+1) = r_b(k)$, this uniqueness forces $i(k+1) = i(k)$.

Assume towards a contradiction that $r_b(k) \le \kappa k$ for all sufficiently large $k$, for some fixed $\kappa \in (1, 2)$. At any sufficiently large strict increase $s := r_b(k+1) > r := r_b(k)$, put $j = i(k+1)$, $t = r - i(k)$, and $u = s - j$. By Lemma [5.1](#lemma-5-1) applied to the matches at $(i(k), r)$ of length $k$ and $(j, s)$ of length $k+1$ (noting all starts are at most $\kappa(k+1) = O(k)$), we have

$$
t \ge k - o(k) \qquad \text{and} \qquad u \ge k - o(k).
$$

Consequently, $i(k), j \le (\kappa - 1)k + o(k)$ and $X := s - r \le (\kappa - 1)k + o(k)$.

We claim that $j < i(k)$ at every sufficiently large strict increase. Suppose otherwise that $j \ge i(k)$, and put $Y = j - i(k) \ge 0$; thus $0 < X < k$ and $0 \le Y < k$. On the intersection $[j, i(k)+k)$ of length $k - Y$, shifting by $t$ or by $u$ leaves the digits invariant, so the factors starting at $j + t = r + Y$ and $j + u = s$ agree for length $k - Y$ and start $|X - Y|$ apart. Similarly, on the intersection $[s, r+k)$ of length $k - X$, shifting back by $t$ or by $u$ yields two equal factors starting at $j$ and $i(k) + X$ of length $k - X$ with start difference $|X - Y|$.

- If $X = Y$, then $t = u$ and $0 < j - i(k) < k$, so $j < i(k) + k < j + k + 1$. Comparing position $i(k) + k$ with its shifted counterpart $i(k) + k + u = r + k$ inside $d[j, j+k+1) = d[s, s+k+1)$ gives $d_{i(k)+k} = d_{r+k}$. Together with $d[i(k), i(k)+k) = d[r, r+k)$, this yields $d[i(k), i(k)+k+1) = d[r, r+k+1)$, forcing $r_b(k+1) \le r < s$, a contradiction.

- If $X \ne Y$, applying Lemma [5.1](#lemma-5-1) to the longer of the two equal factors of length $\max(k - X, k - Y) = k - \min(X, Y)$ (with start separation $|X - Y| \ge 1$) yields
  $$
  k - \min(X, Y) \le |X - Y| + o(k),
  $$
  so $k \le |X - Y| + \min(X, Y) + o(k) = \max(X, Y) + o(k) \le (\kappa - 1)k + o(k)$, impossible for large $k$ since $\kappa < 2$.

Therefore, for all sufficiently large $k$, $i(k+1)$ stays constant on every plateau of $r_b(k)$ and decreases strictly at every strict increase of $r_b(k)$. Because $r_b(k) \to \infty$ produces infinitely many strict increases, this forces an infinite strictly decreasing sequence of nonnegative integers $i(k)$, a contradiction. Hence $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$. $\square$

**Comparison with the ordinary irrationality exponent.** To verify that $\mu(x) = 2$ alone cannot force Theorem [1.3](#theorem-1-3), recall the Kmošek–Shallit number $\xi = \sum_{m \ge 1} 2^{-2^m}$ [[15](#ref-kempner1916), [29](#ref-shallit1979)], whose continued-fraction partial quotients are bounded, so $\mu(\xi) = 2$. In our zero-based indexing, the $1$s of $\xi$ occur precisely at positions $2^m - 1$ ($m \ge 1$), namely $1, 3, 7, 15, \dots$. For any $k \ge 1$, pick $A = 2^m$ with $2A \le k + 1 < 4A$.

- If $k < 3A$, then $[A, A+k)$ and $[3A, 3A+k)$ contain only the single $1$ at $2A - 1$ and $4A - 1$ respectively (both at offset $A - 1$), so $r_2(k) \le 3A \le \frac{3}{2}(k+1)$.

- If $k \ge 3A$ (so $k \ge 3$ and $k \le 4A - 2$), then both $[4A, 4A+k)$ and $[4A+1, 4A+1+k)$ lie strictly inside $(4A-1, 8A-1)$ and are all-zero, giving $r_2(k) \le 4A+1 < \frac{3}{2}(k+1)$.

Bugeaud and Kim measure the length of the prefix containing both occurrences, which in our notation is $k+r_2(k)$. Their value $5/2$ for the limit superior of this length divided by $k$ gives $\limsup_{k\to\infty}r_2(k)/k=3/2$ [[10](#ref-bugeaud-kim2017), p. 936]. For total complexity, taking $A = 2^m$ with $2A \le k < 4A$: there are at most $k+1$ factors with at most one $1$, at most $A$ factors starting below $A$, and any factor starting at $i \ge A$ containing two $1$s must cover $2A - 1$ and $4A - 1$, forcing $4A - k \le i < 2A$. Thus $p_2(k) \le k + 1 + A + \min(A, k - 2A) \le 1 + \frac{5}{3}k$. Equality in the limiting ratio follows by taking $k=3A$ with $A$ a power of two tending to infinity. The factors starting at $0,\ldots,2A-1$ are all distinct: for starts below $A$ their last two ones have gap $A$, and for the other starts the gap is $2A$. Within each group the offset of the last one determines the start. Farther along the expansion one finds the all-zero factor and all $k$ factors with a single one. Thus $p_2(3A)\ge 2A+3A+1$.

<a id="sec-5-4"></a>
### 5.4. Fifteen-block certificate and uniform substitutions

We say that a binary word $e_0 e_1 \cdots e_{14} \in \{0, 1\}^{15}$ satisfies a shift relation of type $(h_1, h_2)$ (with degree $g = h_1 + h_2$) at offset $a$ if $a + 2g < 15$ and

<a id="eq-5-2"></a>
$$
e_{a+j+g} + e_{a+j+h_1} = e_{a+j+h_2} + e_{a+j} \qquad (0 \le j \le g). \tag{5.2}
$$

Notice that the coefficients $(1, 1, -1, -1)$ of $T^g + T^{h_1} - T^{h_2} - 1 = (T^{h_1} - 1)(T^{h_2} + 1)$ have sum $0$ and sum of absolute values at most $4$. Let

$$
\mathcal{F} = \{(1,0),\; (2,0),\; (3,0),\; (1,2),\; (1,4),\; (6,0)\}.
$$

Table [2](#tab-2) records the corresponding polynomials $P(T) = (T^{h_1} - 1)(T^{h_2} + 1)$, window lengths $2g+1$, and generating binary patterns (under complement $0 \leftrightarrow 1$ and reversal).

<a id="tab-2"></a>

**Table 2.** The six shift-relation families forcing two-value obstructions within fifteen binary digits.

| Pair $(h_1, h_2)$ | Polynomial $P(T)$ | Window | Generating patterns |
| --- | --- | --- | --- |
| $(1, 0)$ | $2(T - 1)$ | $3$ | `000` |
| $(2, 0)$ | $2(T^2 - 1)$ | $5$ | `01010` |
| $(3, 0)$ | $2(T^3 - 1)$ | $7$ | `0010010`, `0110110` |
| $(1, 2)$ | $(T - 1)(T^2 + 1)$ | $7$ | `0011001` |
| $(1, 4)$ | $(T - 1)(T^4 + 1)$ | $11$ | `00101101001`, `01001011010` |
| $(6, 0)$ | $2(T^6 - 1)$ | $13$ | `0010110010110`, `0011010011010`, `0100110100110` |

*Proof of Theorem [1.4](#theorem-1-4).* First, every binary word of length $15$ satisfies [(5.2)](#eq-5-2) for at least one $(h_1, h_2) \in \mathcal{F}$ and offset $0 \le a < 15 - 2g$. Extending words from the empty string bit by bit and pruning whenever a suffix matches [(5.2)](#eq-5-2) (for any $(h_1, h_2) \in \mathcal{F}$ with $2g + 1 \le m$, testing $a = m - 2g - 1$) yields survivor counts

$$
1, 2, 4, 6, 10, 14, 20, 20, 22, 24, 30, 24, 24, 16, 8, 0
$$

for lengths $m = 0, 1, \dots, 15$; no word survives at $m = 15$, which completes the finite check.

Now put $B = b^t$, and let $W_m \in [0, B)$ be the base-*B* integer value of the block $d[i + mt, i + (m+1)t)$ ($0 \le m < 15$). Suppose for contradiction that $\{W_0, \dots, W_{14}\}$ has cardinality at most $2$, say $W_m = U + (V - U) e_m$ with $e_m \in \{0, 1\}$. Choose $(h_1, h_2) \in \mathcal{F}$ and $a$ satisfying [(5.2)](#eq-5-2) for $e_0 \cdots e_{14}$, and write $P(T) = (T^{h_1} - 1)(T^{h_2} + 1) = \sum_{v=0}^g c_v T^v$, where $g = h_1 + h_2 \le 6$. Because $\sum_v c_v = P(1) = 0$, the exact linear relation $\sum_{v=0}^g c_v W_{a+j+v} = 0$ holds for every $0 \le j \le g$.

For $0 \le v \le g$, set $x_v = \{b^{i + (a+v)t} \pi\} = \sum_{j=0}^{g} W_{a+v+j} B^{-j-1} + \theta_v B^{-g-1}$ with $0 \le \theta_v < 1$. Multiplying by $c_v$ and summing over $v$ cancels all $j$-terms for $0 \le j \le g$:

$$
\sum_{v=0}^g c_v x_v = B^{-g-1} \sum_{v=0}^g c_v \theta_v.
$$

Since $\sum_{v=0}^g |c_v| \le 4$ (when $h_2 = 0$, $P(T) = 2(T^{h_1} - 1)$ has $|c_0| + |c_{h_1}| = 4$; when $h_2 \ge 1$, $h_1 = 1 < h_2$ makes $1, T, T^{h_2}, T^{h_2+1}$ distinct so $|c_v|$ sums to $4$) and $b^{i + (a+v)t} = b^{i+at} B^v$, setting $q = b^{i+at} P(B) \ge 1$ and $p = \sum_{v=0}^g c_v \lfloor b^{i+(a+v)t}\pi \rfloor \in \mathbb{Z}$ yields $q\pi - p = \sum_{v=0}^g c_v x_v$, and therefore

$$
|q\pi - p| \le 4 B^{-g-1}.
$$

On the other hand, $B - 1 \le P(B) \le 2 B^g$ (both when $h_2 = 0$, where $P(B) = 2(B^{h_1}-1) \in [2B-2, 2B^g]$, and when $h_2 \ge 1$, where $P(B) = (B-1)(B^{h_2}+1) \in [B-1, 2B^g]$) and $i + (a+g)t \le (C + 15)t$, so $q \le 2 B^{C+15}$. Applying [(5.1)](#eq-5-1) with $\eta = 1/\bigl(2(C+15)\bigr)$ to $b^{i+at} \mid q$ for sufficiently large $t$ yields

$$
|q\pi - p| > b^{i+at} q^{-1-\eta} = P(B)^{-1} q^{-\eta} \ge \frac{1}{2} B^{-g} \cdot 2^{-\eta} B^{-\eta(C+15)} = 2^{-1-\eta} B^{-g - 1/2},
$$

contradicting $|q\pi - p| \le 4 B^{-g-1}$ for large $t$. $\square$

*Proof of Corollary [1.5](#corollary-1-5).* Fix any integer $M \ge 1$. For large $N$, let $t = k^j$ be the largest power of $k$ at most $N/\bigl(30(M+1)\bigr)$, so $t > N/\bigl(30k(M+1)\bigr)$. Starting from $i_0 = t\lceil N/t \rceil \in [N, N+t)$, the interval $[N, 2N)$ contains $M$ disjoint groups of fifteen aligned length-*t* blocks because $i_0 + 15Mt < N + (15M + 1)t < 2N$. For each group, its start $i_r$ satisfies $i_r \le 2N < 60k(M+1)t$. By Theorem [1.4](#theorem-1-4) (with $C = 60k(M+1)$), once $N$ is large enough that $t$ exceeds the threshold $t_0(b, C)$, no sequence $v$ whose aligned $t$-blocks take at most two values can match all fifteen blocks of any of these $M$ groups, forcing $H_v(2N) - H_v(N) \ge M$. Summing over dyadic scales $[2^s, 2^{s+1})$ yields $\liminf_{N\to\infty} \inf_v H_v(N)/\log N \ge M/\log 2$. Letting $M \to \infty$ proves the divergence. For a binary $k$-uniform substitution fixing an infinite word, its $k^j$-aligned blocks are the $j$-fold substitution images of the two alphabet letters, so any letter-to-digit coding takes at most two values per scale $t = k^j$. $\square$

<a id="sec-6"></a>
## 6. Simultaneous Ridout bounds and extreme non-normality

In this section we prove Theorem [1.6](#theorem-1-6) by constructing a single atomless changing-base Cantor probability measure $\lambda$ on $[0, 1]$ combining maximal empirical digit oscillation in all bases with superpolynomial two-scale decay near separated rational points.

<a id="sec-6-1"></a>
### 6.1. A changing-base Cantor construction

For each base $b \ge 2$, write $\mathcal{A}_b = \{0, 1, \dots, b-1\}$. Choose an infinite job schedule $(b_j, v_j)_{j \ge 1}$ with $2 \le b_j \le j + 2$ and $v_j$ a nonempty finite word over $\mathcal{A}_{b_j}$ such that every valid pair $(b, v)$ occurs infinitely often. (For instance, enumerate all pairs $(b, v)$, run through prefixes $1, \dots, n$ for $n = 1, 2, \dots$, and pad with dummy jobs $(2, 0)$ whenever the next base exceeds $j+2$.)

Begin at level $0$ with $[0, 1]$. At the start of stage $j \ge 1$, suppose all surviving parent intervals have equal width $L > 0$. Write $b = b_j$ and $\ell = |v_j|$, and set

$$
k = \lceil \log_b(2/L) \rceil, \qquad m = j^3 (k + \ell + 1).
$$

Stage $j$ proceeds in two phases (Figure [2](#fig-2)):

(a) *Base alignment.* In each parent interval with left endpoint $a$, retain the single $b$-adic grid cell $[r b^{-k}, (r+1) b^{-k}]$ with $r = \lceil b^k a \rceil$. Since $2b^{-k} \le L$, this cell lies completely inside the parent and has width $b^{-k} > L/(2b)$.

(b) *Periodic-plus-free subdivisions.* Perform $m$ consecutive $b$-adic subdivisions ($1 \le t \le m$): whenever $j \mid t$, allow *all* $b$ child subintervals (*free digits*); whenever $j \nmid t$, retain only the single child dictated cyclically by the next letter of $v_j$ (*forced digits*).

<a id="fig-2"></a>

<p align="center">
  <img src="figures/changing-base-cantor.svg" alt="Figure 2: Stage j of the changing-base Cantor construction" width="720">
</p>

**Figure 2.** Stage $j$ of the changing-base Cantor construction: alignment onto a single $b$-adic cell followed by $m = j^3(k+\ell+1)$ $b$-adic digit steps with free branching at density $1/j$.

Distribute probability mass equally among all retained children at every step. At any level with $M_{\mathrm{cell}}$ surviving grid cells, each cell path has probability $1/M_{\mathrm{cell}}$. Each step shrinks interval widths by at least $b_j \ge 2$, so every infinite path converges to a unique point in $[0, 1]$, pushing forward to a Borel probability measure $\lambda$. Because $M_{\mathrm{cell}} \to \infty$ (every stage contains free digits) and at most two closed grid cells share any boundary point, $\lambda$ is atomless. Removing the countable set $\mathcal{E}_{\mathrm{grid}}$ of all grid endpoints at all levels ensures that $\lambda(\mathcal{E}_{\mathrm{grid}}) = 0$ and that every surviving point $x$ has a unique non-terminating digit expansion matching its stage cells in every base $b$.

<a id="sec-6-2"></a>
### 6.2. Realizing all shift-invariant digit laws

For a finite word $w$ of length $h$ over $\mathcal{A}_b$, let $[w] \subset \mathcal{A}_b^{\mathbb{N}}$ be its cylinder set, and let $\eta_{b,N}(x) = N^{-1}\sum_{t=0}^{N-1} \delta_{T^t d_b(x)}$.

<a id="lemma-6-1"></a>
> **Lemma 6.1 (Empirical measures and invariant laws).** For every $x \in [0, 1] \setminus \mathcal{E}_{\mathrm{grid}}$ and every integer $b \ge 2$, the subsequential weak limit set of $(\eta_{b,N}(x))_{N \ge 1}$ is the set of all $T$-invariant Borel probability measures on $\mathcal{A}_b^{\mathbb{N}}$.

*Proof.* First, for any continuous observable $f$, telescoping gives $\bigl|\int (f \circ T - f)\, d\eta_{b,N}(x)\bigr| \le 2\|f\|_\infty / N \to 0$, so every subsequential limit is $T$-invariant.

Conversely, let $\nu$ be a $T$-invariant Borel probability on $\mathcal{A}_b^{\mathbb{N}}$. Because the space of probability measures is compact metrizable and cylinder functions span a uniformly dense subspace of $C(\mathcal{A}_b^{\mathbb{N}})$, it suffices to show that every periodic orbit measure $\nu_v$ (the uniform empirical distribution of the periodic word $v^\infty$) is a weak limit point of $\eta_{b,N}(x)$, and that cyclic orbit measures $\{\nu_v\}$ are weak-dense among all $T$-invariant laws:

- *Occurrence of $\nu_v$.* Consider any stage $j$ executing job $(b, v)$ with parameters $k, m$, $\ell = |v|$, and put $N = k + m$. Because the stage begins in a $b^{-k}$-grid cell, positions $k, k+1, \dots, k+m-1$ of $d_b(x)$ match $v^\infty$ everywhere except at the $\lfloor m/j \rfloor$ free positions. A word $w$ of length $h$ hits at most $h$ windows per free position, at most $k$ windows from the alignment prefix, and at most $h - 1$ boundary windows, while complete periods in $v^\infty$ differ from $m\nu_v([w])$ by at most $\ell$. Hence
  $$
  \bigl|\eta_{b,N}(x)([w]) - \nu_v([w])\bigr| \le \frac{k + h m / j + h + \ell}{k + m} \longrightarrow 0
  $$
  as $j \to \infty$ along infinitely many $(b, v)$-stages (using $m \ge j^3(k + \ell + 1)$).

- *Density of $\nu_v$.* Given $\nu$, a length bound $h$, and $H \gg h$, approximate the probability vector $(\nu([u]))_{|u|=H}$ in $\ell^1$ within $\eta_1 > 0$ by rational weights $a_u/K$ summing to $1$. Concatenate $a_u$ copies of each $H$-word $u$ into a $KH$-letter word $v$. By shift-invariance of $\nu$, every offset inside an $H$-block where a test word $w$ ($|w| \le h$) fits contributes $\nu([w])$ within error $\eta_1$, while fewer than $h$ offsets per block cross block boundaries (contributing at most $h/H$). Letting $H \to \infty$ and $\eta_1 \to 0$ yields $\nu_v([w]) \to \nu([w])$ simultaneously for all $|w| \le h$. $\square$

Applying Lemma [6.1](#lemma-6-1) to Dirac measures on constant streams $a^\infty$ vs $c^\infty$ ($a \ne c \in \mathcal{A}_b$) yields upper digit frequency $1$ and lower digit frequency $0$ for every digit in every base.

<a id="sec-6-3"></a>
### 6.3. Two spatial scales

<a id="lemma-6-2"></a>
> **Lemma 6.2 (Two-scale measure decay).** For every $\varepsilon > 0$, there exists $c_\varepsilon > 0$ such that for all sufficiently large $Q = 2^u$, all $1/(4Q^2) \le r \le 2$, and every set $Z \subset \mathbb{R}$ of mutually $r$-separated points, putting $\delta = 4r Q^{-\varepsilon}$, we have
>
> $$
> \lambda\left(\bigcup_{z \in Z} [z - \delta, z + \delta]\right) \le \exp\bigl(-c_\varepsilon u^{3/4}\bigr).
> $$

*Proof.* Take $u$ large enough that $\delta \le r$ and $\delta < 1$. Let $c$ and $f$ be the first tree levels whose cell widths satisfy $w_c \le r$ and $w_f \le \delta$ (allowing the root for $c$), with respective cell counts $M_c$ and $M_f$. Let $J \ge 1$ be the stage producing level $f$. Prior to level $f$, every previous stage $1 \le j < J$ completed at least $j^3$ subdivisions, each shrinking width by at least $2$; since $\delta \ge Q^{-(2+\varepsilon)}$,

$$
(\log 2)\sum_{j=1}^{J-1} j^3 \le \log(1/\delta) \le (2 + \varepsilon)\log Q, \qquad J = O_\varepsilon\bigl((u+1)^{1/4}\bigr).
$$

Each individual tree step up through level $f$ reduces cell width by a factor of at most $\max(2b_j) \le 2(J+2)$, so $r \le 2(J+2) w_c$ (also true if $c$ is the root since $r \le 2$) and $\delta \le 2(J+2) w_f$.

Partition the subdivisions between levels $c$ and $f$ by stage. A block of $s_j$ consecutive digit steps in stage $j$ contains at least $\lfloor s_j / j \rfloor \ge s_j/j - 1$ free digits, contributing $(s_j/j - 1)\log b_j$ to $\log(M_f / M_c)$, while base alignment steps shrink widths by factors bounded by $2(J+2)$ and contribute at most $J \log(2(J+2))$ to $\log(w_c/w_f)$. Summing across stages $j \le J$ gives

$$
\log\left(\frac{M_f}{M_c}\right) \ge \frac{1}{J}\log\left(\frac{w_c}{w_f}\right) - O\bigl(J \log(J+2)\bigr) \ge \frac{\varepsilon \log Q - \log(8(J+2))}{J} - O\bigl(J \log(J+2)\bigr),
$$

so $\log(M_f / M_c) \gg_\varepsilon u^{3/4}$ for large $u$.

Each coarse cell expanded by $\delta$ on both sides has length $w_c + 2\delta \le 3r$, so by $r$-separation it meets at most four neighborhoods $[z-\delta, z+\delta]$. Each such neighborhood meets at most $2 + 2\delta/w_f \le 2 + 4(J+2)$ fine cells (ignoring null endpoints). Summing over the $M_c$ coarse cells gives total $\lambda$-measure at most $4(6 + 4J) M_c / M_f \le \exp(-c_\varepsilon u^{3/4})$ for large $u$. $\square$

<a id="sec-6-4"></a>
### 6.4. Grouping rational centers and proof of Theorem [1.6](#theorem-1-6)

*Proof of Theorem [1.6](#theorem-1-6).* Fix finite prime sets $P, D$ and $\varepsilon > 0$. For $u \ge 1$ and $Q = 2^u$, suppose a point $x \in [0, 1]$ fails [(1.1)](#eq-1-1) for some $Q \le q < 2Q$ and $p \ne 0$:

$$
\left|x - \frac{p}{q}\right| \le s_P(|p|)\, s_D(q)\, q^{-2-\varepsilon} \le \frac{|p|}{q} q^{-\varepsilon}.
$$

Once $q^{-\varepsilon} \le 1/2$, we obtain $|p|/q \le 1 + |p|/(2q)$, so $|p| \le 2q < 4Q$. Partition these rational centers $p/q$ into groups indexed by the prime-part pairs $(g_P, g_D) = \bigl(s_P(|p|),\, s_D(q)\bigr)$. Because each prime exponent of an integer at most $4Q$ is at most $u + 2$, there are at most $(u+3)^{|P| + |D|}$ distinct groups.

For any two distinct rational numbers $p/q \ne p'/q'$ belonging to the same group $(g_P, g_D)$, we have $g_P \mid p, p'$ and $g_D \mid q, q'$, so $g_P g_D$ divides $pq' - p'q \ne 0$ even when $P \cap D \ne \varnothing$ or the fractions are unreduced. Thus distinct centers in one group are separated by at least

$$
r = \frac{g_P g_D}{4 Q^2} \in \Bigl[\frac{1}{4Q^2},\; 2\Bigr]
$$

(since $g_P g_D \le |p| q < 8 Q^2$), while every bad interval has radius at most $g_P g_D Q^{-2-\varepsilon} = 4r Q^{-\varepsilon}$. Applying Lemma [6.2](#lemma-6-2) to each group and summing over all $(u+3)^{|P|+|D|}$ groups bounds the $\lambda$-measure of the bad set at scale $Q = 2^u$ by $O_{P, D}\bigl((u+3)^{|P|+|D|} \exp(-c_\varepsilon u^{3/4})\bigr)$, which is summable in $u \ge 1$.

By the first Borel–Cantelli lemma, $\lambda$-almost every $x \in [0, 1]$ satisfies [(1.1)](#eq-1-1) for a given triple $(P, D, \varepsilon)$. Intersecting these full-measure events over the countably many finite prime sets $P, D$ and rational exponents $\varepsilon = 1/n$ ($n \ge 1$), and then excluding the countable set $E \cup (\mathbb{Q} \cap [0,1]) \cup \{\text{real algebraic numbers}\} \cup \mathcal{E}_{\mathrm{grid}}$ of zero $\lambda$-measure, leaves a full-measure (hence uncountable) set of transcendental numbers $x \in (0, 1) \setminus E$ satisfying both (1) and (2) via Lemma [6.1](#lemma-6-1). $\square$

**Remark.** Taking Theorem [2.1](#theorem-2-1) from [[23](#ref-openai2026)] as input, all remaining proofs above are complete on paper. Independently, the companion Lean 4.36.0 development (building on [[23](#ref-openai2026), [30](#ref-yu2026)], with 37 declarations exported in `lean/Main.lean` and kernel-replayed across all 64 follow-up modules) verifies Theorems [1.1](#theorem-1-1), [1.3](#theorem-1-3), [1.4](#theorem-1-4), and [1.6](#theorem-1-6) together with Corollaries [1.2](#corollary-1-2) and [1.5](#corollary-1-5) using only Lean's standard axioms, and a standalone Python script independently reproduces the finite fifteen-block enumeration in Theorem [1.4](#theorem-1-4). The repository and bilingual online HTML edition are available at [https://github.com/YinkaiYu/pi-ridout-theorem](https://github.com/YinkaiYu/pi-ridout-theorem) and [https://www.yykspace.com/pi-ridout-theorem/](https://www.yykspace.com/pi-ridout-theorem/).

<a id="sec-references"></a>
## References

<a id="ref-adamczewski-bugeaud2007"></a>
1. Boris Adamczewski and Yann Bugeaud. On the complexity of algebraic numbers. I. Expansions in integer bases. *Ann. of Math. (2)*, 165(2):547–565, 2007. [doi:10.4007/annals.2007.165.547](https://doi.org/10.4007/annals.2007.165.547)

<a id="ref-allouche-shallit2003"></a>
2. Jean-Paul Allouche and Jeffrey Shallit. *Automatic Sequences: Theory, Applications, Generalizations*. Cambridge University Press, Cambridge, 2003. [doi:10.1017/CBO9780511546563](https://doi.org/10.1017/CBO9780511546563)

<a id="ref-amou-bugeaud2010"></a>
3. Masaaki Amou and Yann Bugeaud. Exponents of Diophantine approximation and expansions in integer bases. *J. Lond. Math. Soc. (2)*, 81(2):297–316, 2010. [doi:10.1112/jlms/jdp070](https://doi.org/10.1112/jlms/jdp070)

<a id="ref-bbcp2004"></a>
4. David H. Bailey, Jonathan M. Borwein, Richard E. Crandall, and Carl Pomerance. On the binary expansions of algebraic numbers. *J. Théor. Nombres Bordeaux*, 16(3):487–518, 2004. [doi:10.5802/jtnb.457](https://doi.org/10.5802/jtnb.457)

<a id="ref-becher-reimann-slaman2018"></a>
5. Verónica Becher, Jan Reimann, and Theodore A. Slaman. Irrationality exponent, Hausdorff dimension and effectivization. *Monatsh. Math.*, 185(2):167–188, 2018. [doi:10.1007/s00605-017-1094-2](https://doi.org/10.1007/s00605-017-1094-2)

<a id="ref-borel1909"></a>
6. Émile Borel. Les probabilités dénombrables et leurs applications arithmétiques. *Rend. Circ. Mat. Palermo*, 27:247–271, 1909. [doi:10.1007/BF03019651](https://doi.org/10.1007/BF03019651)

<a id="ref-bugeaud2004"></a>
7. Yann Bugeaud. *Approximation by Algebraic Numbers*. Volume 160 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2004. [doi:10.1017/CBO9780511542886](https://doi.org/10.1017/CBO9780511542886)

<a id="ref-bugeaud2012"></a>
8. Yann Bugeaud. *Distribution Modulo One and Diophantine Approximation*. Volume 193 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2012. [doi:10.1017/CBO9781139017732](https://doi.org/10.1017/CBO9781139017732)

<a id="ref-bugeaud-kaneko-kim2025"></a>
9. Yann Bugeaud, Hajime Kaneko, and Dong Han Kim. On the irrationality exponent of real numbers with low complexity expansion. Preprint, arXiv:2510.17177. [Link](https://arxiv.org/abs/2510.17177)

<a id="ref-bugeaud-kim2017"></a>
10. Yann Bugeaud and Dong Han Kim. On the $b$-ary expansions of $\log(1+1/a)$ and $e$. *Ann. Sc. Norm. Super. Pisa Cl. Sci. (5)*, 17(3):931–947, 2017. [doi:10.2422/2036-2145.201603_002](https://doi.org/10.2422/2036-2145.201603_002)

<a id="ref-bugeaud-kim2019"></a>
11. Yann Bugeaud and Dong Han Kim. A new complexity function, repetitions in Sturmian words, and irrationality exponents of Sturmian numbers. *Trans. Amer. Math. Soc.*, 371(5):3281–3308, 2019. [doi:10.1090/tran/7378](https://doi.org/10.1090/tran/7378)

<a id="ref-cobham1972"></a>
12. Alan Cobham. Uniform tag sequences. *Math. Systems Theory*, 6(1–2):164–192, 1972. [doi:10.1007/BF01706087](https://doi.org/10.1007/BF01706087)

<a id="ref-das-fishman-simmons-urbanski2018"></a>
13. Tushar Das, Lior Fishman, David Simmons, and Mariusz Urbański. Extremality and dynamically defined measures, part I: Diophantine properties of quasi-decaying measures. *Selecta Math. (N.S.)*, 24(3):2165–2206, 2018. [doi:10.1007/s00029-017-0324-8](https://doi.org/10.1007/s00029-017-0324-8)

<a id="ref-erdos-mahler1939"></a>
14. P. Erdős and K. Mahler. Some arithmetical properties of the convergents of a continued fraction. *J. London Math. Soc.*, s1-14(1):12–18, 1939. [doi:10.1112/jlms/s1-14.1.12](https://doi.org/10.1112/jlms/s1-14.1.12)

<a id="ref-kempner1916"></a>
15. A. J. Kempner. On transcendental numbers. *Trans. Amer. Math. Soc.*, 17(4):476–482, 1916. [doi:10.1090/S0002-9947-1916-1501054-4](https://doi.org/10.1090/S0002-9947-1916-1501054-4)

<a id="ref-khinchin1964"></a>
16. A. Ya. Khinchin. *Continued Fractions*. University of Chicago Press, Chicago, 1964.

<a id="ref-laurent1991"></a>
17. Michel Laurent. Sur quelques résultats récents de transcendance. *Astérisque*, 198–200:209–230, 1991.

<a id="ref-laurent2000"></a>
18. Michel Laurent. Interpolation determinants of exponential polynomials. *Publ. Math. Debrecen*, 56(3–4):457–473, 2000. [doi:10.5486/PMD.2000.2310](https://doi.org/10.5486/PMD.2000.2310)

<a id="ref-mahler1953"></a>
19. Kurt Mahler. On the approximation of $\pi$. *Nederl. Akad. Wetensch. Proc. Ser. A*, 56:30–42, 1953. Also published as Indag. Math. 15 (1953), 30–42.

<a id="ref-mahler1961"></a>
20. Kurt Mahler. *Lectures on Diophantine Approximations. Part 1: $g$-adic Numbers and Roth's Theorem*. Volume 7 of *Notre Dame Mathematical Lectures*. University of Notre Dame Press, Notre Dame, IN, 1961.

<a id="ref-nicholson-rampersad2016"></a>
21. Jeremy Nicholson and Narad Rampersad. Initial non-repetitive complexity of infinite words. *Discrete Appl. Math.*, 208:114–122, 2016. [doi:10.1016/j.dam.2016.03.010](https://doi.org/10.1016/j.dam.2016.03.010)

<a id="ref-olsen2004"></a>
22. Lars Olsen. Extremely non-normal numbers. *Math. Proc. Cambridge Philos. Soc.*, 137(1):43–53, 2004. [doi:10.1017/S0305004104007601](https://doi.org/10.1017/S0305004104007601)

<a id="ref-openai2026"></a>
23. OpenAI. The irrationality exponent of $\pi$ is $2$. Preprint, September 24, 2026, GitHub revision `3344da59991ed94f9ba711217b29c1d760badfa6`. [Link](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf)

<a id="ref-pollington-velani2005"></a>
24. Andrew D. Pollington and Sanju L. Velani. Metric Diophantine approximation and ``absolutely friendly'' measures. *Selecta Math. (N.S.)*, 11(2):297–307, 2005. [doi:10.1007/s00029-005-0007-8](https://doi.org/10.1007/s00029-005-0007-8)

<a id="ref-ridout1957"></a>
25. D. Ridout. Rational approximations to algebraic numbers. *Mathematika*, 4(2):125–131, 1957. [doi:10.1112/S0025579300001182](https://doi.org/10.1112/S0025579300001182)

<a id="ref-ridout1958"></a>
26. D. Ridout. The $p$-adic generalization of the Thue–Siegel–Roth theorem. *Mathematika*, 5(1):40–48, 1958. [doi:10.1112/S0025579300001339](https://doi.org/10.1112/S0025579300001339)

<a id="ref-rivoal2008"></a>
27. Tanguy Rivoal. On the bits counting function of real numbers. *J. Aust. Math. Soc.*, 85(1):95–111, 2008. [doi:10.1017/S1446788708000591](https://doi.org/10.1017/S1446788708000591)

<a id="ref-roth1955"></a>
28. K. F. Roth. Rational approximations to algebraic numbers. *Mathematika*, 2(1):1–20, 1955. Corrigendum, ibid. 2 (1955), 168. [doi:10.1112/S0025579300000644](https://doi.org/10.1112/S0025579300000644)

<a id="ref-shallit1979"></a>
29. Jeffrey O. Shallit. Simple continued fractions for some irrational numbers. *J. Number Theory*, 11(2):209–217, 1979. [doi:10.1016/0022-314X(79)90040-4](https://doi.org/10.1016/0022-314X(79)90040-4)

<a id="ref-yu2026"></a>
30. Yin-Kai Yu. The base-*b* irrationality exponent of $\pi$ is one. arXiv:2612.06532 [math.NT], version 1.2.1. [doi:10.5281/zenodo.24798489](https://doi.org/10.5281/zenodo.24798489)

<a id="ref-zeilberger-zudilin2020"></a>
31. Doron Zeilberger and Wadim Zudilin. The irrationality measure of $\pi$ is at most $7.103205334137…$. *Mosc. J. Comb. Number Theory*, 9(4):407–419, 2020. [doi:10.2140/moscow.2020.9.407](https://doi.org/10.2140/moscow.2020.9.407)
