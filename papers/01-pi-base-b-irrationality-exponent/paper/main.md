# The base-$b$ irrationality exponent of $\pi$ is one

**Yin-Kai Yu**  
*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026

[PDF Edition](main.pdf) · [Online HTML Reader](https://www.yykspace.com/pi-base-b-irrationality-exponent/) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)

---

## Abstract

For every fixed integer $b \ge 2$ and every $\varepsilon > 0$, we prove that

$$
\left|\pi - \frac{p}{b^n}\right| > b^{-(1+\varepsilon)n}
$$

for all sufficiently large integers $n$ and all $p \in \mathbb{Z}$. Nearest-integer rounding gives the reverse exponent bound, so the base-$b$ irrationality exponent of $\pi$ equals $1$. We deduce that $|\pi - p/q| > q^{-1-\varepsilon}$ holds for all sufficiently large integers $q$ whose prime factors lie in a fixed finite set $S$ and all $p \in \mathbb{Z}$. Consequently, the greatest prime factor of the denominator of the $k$-th simple continued-fraction convergent to $\pi$ tends to infinity, and in every base $b \ge 2$ the number of digit changes among the first $N$ base-$b$ digits of $\pi$ grows faster than any constant multiple of $\log N$.

The proof builds on the separated-weight interpolation theorem and analytic collision estimate used to establish $\mu(\pi) = 2$. When all approximation denominators $q_i = b^{n_i}$ are powers of a single base $b$, clearing denominators expands each matrix row as a sum of fixed Gaussian-integer vectors weighted by powers of $b$. Multilinearity forces distinct row labels in every nonvanishing term of the determinant, and counting labels of low weight extracts a large power of $b$ dividing the determinant. This arithmetic divisibility strengthens the determinant lower bound enough to bridge the entire gap from exponent $2$ down to $1$.

**2020 Mathematics Subject Classification.** Primary 11J82; Secondary 11J70, 11K16.  
**Keywords.** Irrationality exponent, rational approximation, $\pi$, smooth denominators, continued fractions, base-$b$ expansion.

---

<a id="sec-1"></a>
## 1. Introduction

How closely can rational numbers with restricted denominators approximate $\pi$? When all denominators $q \ge 1$ are permitted, Dirichlet's theorem gives infinitely many fractions $p/q$ satisfying $|\pi - p/q| < q^{-2}$, and the classical conjecture that the irrationality exponent $\mu(\pi)$ equals $2$ was recently established in [[19](#ref-openai2026)]. If we restrict denominators to powers $q = b^n$ of a fixed integer base $b \ge 2$—which arise directly from truncating the base-$b$ expansion of $\pi$—then rounding $b^n \pi$ to a nearest integer always achieves $|\pi - p/b^n| \le \frac{1}{2} b^{-n}$, dropping the natural threshold from $2$ to $1$.

For a real number $y$, write $\|y\| = \min_{p \in \mathbb{Z}} |y - p|$ for its distance to the nearest integer. Following Rivoal [[22](#ref-rivoal2008), §7], define the base-$b$ irrationality exponent of an irrational real number $x$ by

$$
\mu_b(x) = \sup\Bigl\{\nu \in \mathbb{R} : \left|x - \frac{p}{b^n}\right| \le b^{-n\nu} \text{ for some } p \in \mathbb{Z} \text{ and infinitely many } n \in \mathbb{N}\Bigr\}.
$$

Equivalently,

$$
\mu_b(x) = 1 + \limsup_{n \to \infty} \frac{-\log \|b^n x\|}{n \log b}.
$$

In the notation of Amou and Bugeaud [[3](#ref-amou-bugeaud2010)] and Bugeaud [[9](#ref-bugeaud2012), Ch. 7], the limsup on the right is denoted by $v_b(x)$, so $\mu_b(x) = 1 + v_b(x)$. Nearest-integer rounding guarantees $\mu_b(x) \ge 1$ for every $x$, while $\mu(\pi) = 2$ gives $\mu_b(\pi) \le 2$. Our main result closes the gap between $1$ and $2$ completely.

<a id="theorem-1-1"></a>
> **Theorem 1.1.** For every integer $b \ge 2$, we have $\mu_b(\pi) = 1$. Equivalently, for every integer $b \ge 2$ and every real $\nu > 1$, there exists a threshold $n_0(b,\nu)$ such that
>
> <a id="eq-1-1"></a>
> $$
> \left|\pi - \frac{p}{b^n}\right| > b^{-n\nu} \tag{1.1}
> $$
>
> for all integers $n \ge n_0(b,\nu)$ and all $p \in \mathbb{Z}$.

The inequality [(1.1)](#eq-1-1) holds for all integer numerators $p$, whether or not $p$ is coprime to $b$. As in Roth's theorem [[23](#ref-roth1955)] and Ridout's $p$-adic extension [[20](#ref-ridout1957), [21](#ref-ridout1958)], the proof proceeds by contradiction and does not yield an effective value for $n_0(b,\nu)$.

A covering argument transfers Theorem [1.1](#theorem-1-1) from powers of a single base $b$ to all integers supported on a fixed finite set of primes.

<a id="theorem-1-2"></a>
> **Theorem 1.2.** Let $S$ be a finite set of primes and let $\varepsilon > 0$. There exists $q_0(S,\varepsilon)$ such that every integer $q \ge q_0(S,\varepsilon)$ having all its prime factors in $S$ satisfies
>
> $$
> \left|\pi - \frac{p}{q}\right| > q^{-1-\varepsilon}
> $$
>
> for all $p \in \mathbb{Z}$.

Two direct consequences follow for continued fractions and the digital expansion of $\pi$. Denote by $P(q)$ the greatest prime factor of a positive integer $q$, with $P(1) = 1$.

<a id="corollary-1-3"></a>
> **Corollary 1.3.** Let $(p_k/q_k)_{k \ge 1}$ be any sequence of rational numbers with $q_k \to \infty$ satisfying $|\pi - p_k/q_k| \le q_k^{-1-\delta}$ for some fixed $\delta > 0$. Then $P(q_k) \to \infty$ as $k \to \infty$. In particular, the greatest prime factor of the denominator of the $k$-th simple continued-fraction convergent to $\pi$ tends to infinity.

Write the base-$b$ expansion of $\pi$ as

$$
\pi = d_0 + \sum_{k=1}^{\infty} \frac{d_k}{b^k}, \qquad d_0 = \lfloor \pi \rfloor = 3, \quad d_k \in \{0, 1, \dots, b-1\} \text{ for } k \ge 1,
$$

and let $C_b(N) = \#\{1 \le k \le N : d_k \ne d_{k+1}\}$ count the indices $k \le N$ at which the digit changes from $d_k$ to $d_{k+1}$.

<a id="corollary-1-4"></a>
> **Corollary 1.4.** Let $b \ge 2$ be an integer.
>
> (a) For every $\varepsilon > 0$, there exists $n_1(b,\varepsilon)$ such that for all $n \ge n_1(b,\varepsilon)$, the base-$b$ digits $d_{n+1}, d_{n+2}, \dots, d_{\lfloor(1+\varepsilon)n\rfloor}$ of $\pi$ cannot all be equal.
>
> (b) We have
>   $$
>   \lim_{N \to \infty} \frac{C_b(N)}{\log N} = \infty.
>   $$
>   Consequently, for every fixed digit $d \in \{0, \dots, b-1\}$, the number of positions $1 \le k \le N$ with $d_k \ne d$ divided by $\log N$ tends to infinity. In particular, in base $2$, both the number of zeros and the number of ones among the first $N$ binary digits of $\pi$ exceed any constant multiple of $\log N$ for large $N$.

<a id="sec-1-1"></a>
### 1.1. Background and related work

Borel [[6](#ref-borel1909)] proved that Lebesgue-almost every real number is normal in every integer base $b \ge 2$, and Khinchin's metric theory [[14](#ref-khinchin1964)] implies that almost every real number $x$ satisfies $\mu(x) = 2$ and $\mu_b(x) = 1$ for every $b \ge 2$. More detailed relations between $\mu_b(x)$, $b$-ary expansions, and Cantor sets have been established by Bugeaud [[7](#ref-bugeaud2004), [8](#ref-bugeaud2008), [9](#ref-bugeaud2012)] and Amou and Bugeaud [[3](#ref-amou-bugeaud2010)]. For algebraic irrational numbers $\alpha$, Roth's theorem [[23](#ref-roth1955)] proves $\mu(\alpha) = 2$, and Ridout's $p$-adic theorem [[20](#ref-ridout1957), [21](#ref-ridout1958)] proves $\mu_b(\alpha) = 1$ along with the $S$-unit lower bound $|\alpha - p/q| > q^{-1-\varepsilon}$. Ridout's theorem also yields quantitative digit bounds for algebraic numbers, later sharpened by Bailey, Borwein, Crandall, and Pomerance [[4](#ref-bbcp2004)] and by Adamczewski and Bugeaud [[1](#ref-adamczewski-bugeaud2007)], who proved that the base-$b$ expansion of an irrational algebraic number cannot be generated by a finite automaton.

For classical transcendental constants such as $\pi$, proving normality or even nontrivial digit-complexity bounds remains deeply challenging [[5](#ref-bailey-crandall2002), [26](#ref-waldschmidt2004)]. Rivoal [[22](#ref-rivoal2008)] introduced the base-$2$ exponent $\mu_2(x)$ precisely to study the binary bits-counting function, showed that $\mu_2(\pi) = 1$ implies Corollary [1.4](#corollary-1-4)(b) in base $2$, and noted that the exponent $\mu_2(\pi)$ remained undetermined [[22](#ref-rivoal2008), §§1, 7]. Fischler and Rivoal [[12](#ref-fischler-rivoal2018)] established sharp base-$b$ approximation bounds for values of $G$-functions at rational points $a/b$ when $b$ is sufficiently large, leaving fixed small bases such as $b=2$ out of reach.

Rational approximations to $\pi$ with unrestricted denominators have a long history beginning with Mahler's bound $\mu(\pi) \le 42$ (and $30$ eventually) [[17](#ref-mahler1953)]. Subsequent Padé and integral refinements by Mignotte [[18](#ref-mignotte1974)], Chudnovsky [[10](#ref-chudnovsky1982)], Hata [[13](#ref-hata1993)], Salikhov [[24](#ref-salikhov2008), [25](#ref-salikhov2010)], and Zeilberger and Zudilin [[27](#ref-zeilberger-zudilin2020)] improved the bound to $\mu(\pi) \le 7.103205\dots$. OpenAI [[19](#ref-openai2026)] resolved $\mu(\pi) = 2$ by proving a multivariable separated-weight interpolation theorem on the logarithmic curve and combining it with Laurent's interpolation-determinant framework [[15](#ref-laurent1991), [16](#ref-laurent2000)]. When specialized to power denominators $q = b^n$, $\mu(\pi) = 2$ gives $\mu_b(\pi) \le 2$.

For continued-fraction convergents $p_k/q_k$, Erdős and Mahler [[11](#ref-erdos-mahler1939)] proved that if $P(q_k)$ stays bounded for all $k$, then the number must be a Liouville number, and conjectured the same conclusion if $P(p_k q_k)$ is bounded along an infinite subsequence. Knowing $\mu(\pi) = 2$ rules out Liouville behavior for $\pi$, yet ruling out bounded $P(q_k)$ along a subsequence of convergents requires excluding $S$-smooth denominators with exponent $2$, which lies just beyond $\mu(\pi) = 2$. Allez [[2](#ref-allez2026), §§4, 6.3] posed the convergent prime-factor question for $\pi$, noted extra divisibility by $b$ in small interpolation determinants, and highlighted the competing loss from Taylor truncation of the logarithm.

<a id="sec-1-2"></a>
### 1.2. Overview of the proof

To see clearly why exponent $2$ is a hard barrier for general denominators and how power denominators break through to exponent $1$, consider the determinant comparison in [[19](#ref-openai2026)]. Assume towards a contradiction that infinitely many approximations $|\pi - p/b^n| \le b^{-n\nu}$ exist for some $\nu > 1$. Given $m$ widely separated approximations $p_i/q_i$ with $q_i = b^{n_i}$ and weights $w_i = \lceil \log q_i \rceil$, the separated-weight interpolation theorem produces, for arbitrarily large degree parameter $H$, a nonvanishing $M \times M$ minor $\Delta_H = \det \mathcal{M}_H$ whose rows are indexed by triples $(j, s, \beta)$ with $0 \le j < K$ and $v_0 s + (w \cdot \beta)/\theta < H$.

On the analytic side, translating each row of $\mathcal{M}_H$ to exact logarithmic periods $2\pi\mathrm{i} j$ and applying Laurent's degree-collision principle [[16](#ref-laurent2000)] yields the upper bound

$$
\frac{\log|\Delta_H|}{MH} \le E_{\mathrm{an}} + o(1) + \max\Bigl\{-c \frac{\eta^2 M}{H N_A(H)},\; -\nu\bigl(A(1-\eta) - \bar{w}_H\bigr)\Bigr\},
$$

where $0 < \theta < A < 1$, $\eta \in (0,1)$, $N_A(H) = \#\{a \in \mathbb{N}^m : w \cdot a \le AH\}$, and $\bar{w}_H = \frac{1}{MH}\sum_{\rho} w \cdot \beta_\rho \in [0, \theta]$. As we verify in Proposition [2.3](#proposition-2-3), this analytic upper bound relies solely on $\nu > 0$.

On the arithmetic side, clearing the rational denominators $q_i^{\alpha_i - \beta_i}$ and the Taylor denominators of the truncated logarithms yields a Gaussian-integer matrix $\widetilde{\mathcal{M}}_H$. For general denominators $q_i$, one knows only that $|\det \widetilde{\mathcal{M}}_H| \ge 1$, giving the lower bound

$$
\frac{\log|\Delta_H|}{MH} \ge -(1 - \bar{w}_H) - E_{\mathrm{ar}}.
$$

Comparing this against $-\nu(A(1-\eta) - \bar{w}_H)$ uniformly over $\bar{w}_H \in [0, \theta]$ forces $\nu(A(1-\eta) - \theta) > 1 - \theta$. The geometric volume conditions $K\theta^m < 1$ and $B > A$ constrain $A$ and $\theta$ to the wedge $A^2 < \theta < A < 1$. By the AM–GM inequality, every point $(\theta, A)$ in this wedge satisfies $A < \sqrt{\theta} < (1+\theta)/2$, so

$$
\frac{1 - \theta}{A - \theta} > 1 + \frac{1}{\sqrt{\theta}} > 2,
$$

and the method for general denominators stops at $\nu > 2$.

When every denominator $q_i = b^{n_i}$ is a power of the *same* base $b$, each row $\rho = (j, s, \beta)$ of $\widetilde{\mathcal{M}}_H$ expands as an integer combination of fixed Gaussian-integer row vectors $v_{j,a,\ell}$ multiplied by powers $b^{e(a) - e(\beta)}$ of that single integer $b$, where $e(a) = \sum_{i=1}^m n_i a_i$. By multilinearity, $\det \widetilde{\mathcal{M}}_H$ splits into determinants built from rows $v_{j_\rho, a_\rho, \ell_\rho}$, and any term with a repeated label $(j, a, \ell)$ vanishes. Because at most $\eta M$ labels have $w \cdot a \le A H$, at least $(1-\eta)M$ rows in every surviving term carry weight $w \cdot a_\rho > AH$. Consequently, a large power of $b$ divides $\det \widetilde{\mathcal{M}}_H$ in $\mathbb{Z}[\mathrm{i}]$, even when $b$ is composite. Undoing the row rescalings cancels the row exponents $e(\beta_\rho)$ identically and upgrades the arithmetic lower bound to

$$
\frac{\log|\Delta_H|}{MH} \ge -\bigl(1 - A(1-\eta)\bigr) - E_{\mathrm{ar}}.
$$

Contradicting the analytic bound now requires only $\nu(A(1-\eta) - \theta) > 1 - A(1-\eta)$. Near the upper boundary $A = \sqrt{\theta}$ of the admissible wedge as $\theta$ approaches $1$,

$$
\frac{1 - A}{A - \theta} \longrightarrow \frac{1 - \sqrt{\theta}}{\sqrt{\theta} - \theta} = \frac{1}{\sqrt{\theta}} \longrightarrow 1,
$$

so every $\nu > 1$ enters the wedge (Figure [1](#fig-1)).

<a id="fig-1"></a>

<p align="center">
  <img src="figures/parameter-wedge.svg" alt="Figure 1: Admissible parameter wedge" width="600">
</p>

**Figure 1.** The admissible parameter wedge $A^2 < \theta < A < 1$ near $(1,1)$. For general denominators, the condition $\nu(A-\theta) > 1-\theta$ keeps the threshold line $A = (1+\theta)/2$ (dashed) above $\sqrt{\theta}$ for all $\theta < 1$. Common-base divisibility shifts the threshold to $\nu(A-\theta) > 1-A$, whose boundary lines $A = (1+\nu\theta)/(1+\nu)$ slice across the interior of the wedge for every $\nu > 1$.

<a id="sec-1-3"></a>
### 1.3. Notation and conventions

Throughout the paper, $\mathbb{N} = \{0, 1, 2, \dots\}$ denotes the nonnegative integers, all logarithms are natural, and $\log(1+t) = \sum_{k=1}^{\infty} (-1)^{k-1} t^k / k$ denotes the formal power series at $t = 0$. Multi-indices $\alpha = (\alpha_1, \dots, \alpha_m)$ lie in $\mathbb{N}^m$, with length $|\alpha| = \sum_{i=1}^m \alpha_i$, coordinatewise order $\alpha \le \beta$ meaning $\alpha_i \le \beta_i$ for all $1 \le i \le m$, and $\binom{\alpha}{\beta} = \prod_{i=1}^m \binom{\alpha_i}{\beta_i}$, where $\binom{u}{v} = 0$ if $v > u$. For a formal series $f$, $[t^s u^\beta] f$ denotes the coefficient of $t^s u_1^{\beta_1} \cdots u_m^{\beta_m}$ in $f$. Given a weight vector $w = (w_1, \dots, w_m) \in (0, \infty)^m$, write $w \cdot \alpha = \sum_{i=1}^m w_i \alpha_i$.

<a id="sec-1-4"></a>
### 1.4. AI Declaration

The author discloses the following contributions of artificial intelligence systems to this work. The initial derivation of the common-base divisibility argument and the companion Lean 4 formalization (adapting the upstream separated-weight interpolation library of [[19](#ref-openai2026)]) were produced by OpenAI's GPT-6.2 Astra. Subsequent refinement of the derivation, bibliographic cross-checking, and the primary drafting of the manuscript were carried out by Google's Gemini 4 Neon, with pre-submission review assisted by ChatGPT. Yin-Kai Yu formulated the research problem, built the AI-automated research environment, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work. Rigorous verification of the core results is supported by the accompanying machine-checked Lean 4 formalization.

<a id="sec-2"></a>
## 2. Interpolation input and the analytic upper bound

In this section we recall the separated-weight interpolation theorem from [[19](#ref-openai2026)], set up the minor associated with $m$ approximations to $\pi$, and derive the analytic upper bound on its determinant.

<a id="sec-2-1"></a>
### 2.1. Separated-weight interpolation

Let $m \ge 1$ be an integer. For positive rational numbers $W = (w_0, w_1, \dots, w_m)$, let $\mathcal{P}_W(H)$ be the complex vector space of polynomials $P(Y, X_1, \dots, X_m)$ supported on monomials $Y^h X^\alpha$ with $w_0 h + w \cdot \alpha \le H$, where $w = (w_1, \dots, w_m)$. For positive rational numbers $V = (v_0, v_1, \dots, v_m)$, let $\mathcal{J}_V(H)$ be the quotient of $\mathbb{C}[[t, u_1, \dots, u_m]]$ by the ideal of series whose monomials $t^s u^\beta$ all satisfy $v_0 s + v \cdot \beta \ge H$, where $v = (v_1, \dots, v_m)$. A basis of $\mathcal{J}_V(H)$ is indexed by pairs $(s, \beta) \in \mathbb{N} \times \mathbb{N}^m$ satisfying

$$
v_0 s + \sum_{i=1}^m v_i \beta_i < H.
$$

<a id="theorem-2-1"></a>
> **Theorem 2.1 (Separated-weight interpolation [[19](#ref-openai2026), Theorem 2.1]).** Fix integers $m, K \ge 1$ and positive rational numbers $w_0, v_0, \theta$ with $0 < \theta < 1$ satisfying
>
> <a id="eq-2-1"></a>
> $$
> K\theta^m < 1 \qquad \text{and} \qquad K\frac{w_0}{v_0}\theta^m < 1. \tag{2.1}
> $$
>
> There exist successive lower thresholds for positive rational numbers $w_1, \dots, w_m$, each depending only on $(m, K, w_0, v_0, \theta)$ and the previously chosen weights $w_1, \dots, w_{i-1}$, with the following property. Set $W = (w_0, w_1, \dots, w_m)$ and $V = (v_0, w_1/\theta, \dots, w_m/\theta)$. For any complex numbers $c_{ji}$ ($0 \le j < K$, $1 \le i \le m$) such that $c_{0i}, \dots, c_{K-1,i}$ are pairwise distinct for each $i$, the linear map
>
> <a id="eq-2-2"></a>
> $$
> \mathcal{P}_W(H) \longrightarrow \bigoplus_{j=0}^{K-1} \mathcal{J}_V(H), \qquad
> P \longmapsto \Bigl(P\bigl(1+t,\; c_{j1} + G_1(t) + u_1, \dots,\; c_{jm} + G_m(t) + u_m\bigr)\Bigr)_{j=0}^{K-1} \tag{2.2}
> $$
>
> with $G_i(t) = \log(1+t)$ is surjective for all sufficiently large, sufficiently divisible integers $H$. The divisibility condition on $H$ depends only on $W$ and $V$, while the lower threshold on $H$ may also depend on the points $c_{ji}$.

Crucially, the separation thresholds for the weights $w_1, \dots, w_m$ are independent of the centers $c_{ji}$, which prevents circularity when choosing approximations in Section [4](#sec-4).

<a id="sec-2-2"></a>
### 2.2. Setup of the interpolation matrix

Fix an integer base $b \ge 2$ and a real exponent $\nu > 1$. Assume towards a contradiction that there are arbitrarily large exponents $n \in \mathbb{N}$ and integers $p \in \mathbb{Z}$ satisfying

<a id="eq-2-3"></a>
$$
\left|\pi - \frac{p}{b^n}\right| \le b^{-n\nu}. \tag{2.3}
$$

Throughout Sections [2](#sec-2) and [3](#sec-3), we fix parameters satisfying [(2.1)](#eq-2-1) and a tuple of $m$ approximations, and examine the limit $H \to \infty$.

Let $m, K \ge 1$ be integers, let $w_0, v_0, \theta \in \mathbb{Q} \cap (0,\infty)$ satisfy $0 < \theta < 1$ and [(2.1)](#eq-2-1), and fix $F > 2/\theta$. Choose $m$ pairs $(p_i, q_i)$ from the assumed family [(2.3)](#eq-2-3) so that

$$
q_i = b^{n_i} \ge 2, \qquad \left|\pi - \frac{p_i}{q_i}\right| \le q_i^{-\nu} \qquad (1 \le i \le m).
$$

Since $\nu > 1$ and $q_i \ge 2$, we have $q_i^{-\nu} < 1 < \pi$, which forces $p_i \ne 0$ for every $i$. Put

$$
w_i = \lceil \log q_i \rceil \in \mathbb{Z}_{\ge 1}, \qquad w_* = \min_{1 \le i \le m} w_i, \qquad r_i = \frac{2\mathrm{i} p_i}{q_i} \qquad (1 \le i \le m),
$$

and suppose $w_1, \dots, w_m$ meet the successive lower thresholds of Theorem [2.1](#theorem-2-1). Define the truncation orders and truncated logarithmic polynomials by

$$
T_i = \Bigl\lceil \frac{F w_i}{v_0} \Bigr\rceil \ge 1, \qquad G_i(t) = \sum_{1 \le k < T_i} \frac{(-1)^{k-1}}{k} t^k \qquad (1 \le i \le m),
$$

with an empty sum equal to zero. Since $F > 2/\theta$, we have $v_0 T_i \ge F w_i > 2 w_i / \theta > w_i/\theta$, so $\log(1+t) - G_i(t)$ begins at $V$-weight $v_0 T_i > w_i/\theta$. Substituting $u_i \mapsto u_i + G_i(t) - \log(1+t)$ is therefore an invertible filtered automorphism of $\mathbb{C}[[t, u_1, \dots, u_m]]$ preserving the ideal of series of $V$-weight at least $H$. Moreover, for each $1 \le i \le m$, the centers $c_{ji} = j r_i$ ($0 \le j < K$) are pairwise distinct because $p_i \ne 0$. Theorem [2.1](#theorem-2-1) ensures that the modified map [(2.2)](#eq-2-2), with $G_i(t)$ in place of $\log(1+t)$ and $c_{ji} = j r_i$, is surjective for arbitrarily large integers $H$.

Represent this linear map in the monomial basis of $\mathcal{P}_W(H)$ and the coefficient basis of $\bigoplus_{j=0}^{K-1} \mathcal{J}_V(H)$. The columns are indexed by $\sigma = (h, \alpha) \in \mathbb{N} \times \mathbb{N}^m$ with $w_0 h + w \cdot \alpha \le H$, and the rows are indexed by $\rho = (j, s, \beta)$ with $0 \le j < K$, $s \in \mathbb{N}$, $\beta \in \mathbb{N}^m$, and $v_0 s + (w \cdot \beta)/\theta < H$. The $(\rho, \sigma)$-entry is

<a id="eq-2-4"></a>
$$
[t^s u^\beta] (1+t)^h \prod_{i=1}^m \bigl(j r_i + G_i(t) + u_i\bigr)^{\alpha_i}. \tag{2.4}
$$

For each degree $H$ at which [(2.2)](#eq-2-2) is surjective, select a full-row $M \times M$ submatrix $\mathcal{M}_H$ with $\Delta_H = \det \mathcal{M}_H \ne 0$. Write

$$
\bar{w}_H = \frac{1}{MH} \sum_{\rho} w \cdot \beta_\rho,
$$

where the sum runs over all $M$ rows $\rho = (j_\rho, s_\rho, \beta_\rho)$ of $\mathcal{M}_H$. For $0 < A < 1$, define the low-weight index count

$$
N_A(H) = \#\{a \in \mathbb{N}^m : w \cdot a \le A H\}.
$$

<a id="lemma-2-2"></a>
> **Lemma 2.2.** With all parameters except $H$ fixed, as $H \to \infty$ we have
>
> <a id="eq-2-5"></a>
> $$
> M \sim \frac{K \theta^m H^{m+1}}{(m+1)!\, v_0 \prod_{i=1}^m w_i}, \qquad
> N_A(H) \sim \frac{(AH)^m}{m! \prod_{i=1}^m w_i}, \tag{2.5}
> $$
>
> and $0 \le \bar{w}_H \le \theta$ for every $H > 0$.

*Proof.* Each row satisfies $0 \le w \cdot \beta_\rho < \theta(H - v_0 s_\rho) \le \theta H$, so averaging over the $M$ rows yields $0 \le \bar{w}_H \le \theta$. Rescaling the defining inequalities $v_0 s + (w \cdot \beta)/\theta < H$ and $w \cdot a \le AH$ by $H^{-1}$ identifies $M/H^{m+1}$ and $N_A(H)/H^m$ as Riemann sums for the simplices $\{s \ge 0,\, \beta \in [0,\infty)^m : v_0 s + (w \cdot \beta)/\theta \le 1\}$ and $\{a \in [0,\infty)^m : w \cdot a \le A\}$. Since their boundaries have Lebesgue measure zero, both counts converge to $K$ times the first simplex volume and the second simplex volume, respectively. $\square$

<a id="sec-2-3"></a>
### 2.3. The analytic upper bound

Because [[19](#ref-openai2026), §§3.2–3.4] states the analytic determinant bound under the hypothesis $\nu > 2$, we include its derivation here to verify that every step uses only $\nu > 0$.

<a id="proposition-2-3"></a>
> **Proposition 2.3 (Analytic upper bound).** Let $0 < A < 1$ and $0 < \eta < 1$, and put $c = (\log 2)/4$. For every degree $H > 0$ at which $\mathcal{M}_H$ is defined,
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
> and the $o(1)$ term tends to zero as $H \to \infty$, uniformly in the choice of the $M$ columns of $\mathcal{M}_H$.

*Proof.* Put $\omega = 2\pi\mathrm{i}$. For each $a \in \mathbb{N}^m$ and each selected column monomial $P(Y, X) = Y^h X^\alpha$, define the entire function

$$
f_{a,P}(z) = [u^a] P(e^z, z + u_1, \dots, z + u_m) = \binom{\alpha}{a} e^{hz} z^{|\alpha|-|a|},
$$

which vanishes unless $a \le \alpha$ (in which case $w \cdot a \le w \cdot \alpha \le H$).

*Step 1: Exact row translation.* Set $\epsilon_i = j(r_i - \omega)$ and $\tau_i(t) = G_i(t) - \log(1+t)$. For $z = j\omega + \log(1+t)$, we have $e^z = e^{j\omega}(1+t) = 1+t$ and $j r_i + G_i(t) + u_i = z + u_i + \epsilon_i + \tau_i(t)$. Expanding $P(e^z, z + u + \epsilon + \tau(t))$ first in powers of $u$ and then by the binomial theorem in $\epsilon_i + \tau_i(t)$ expresses every entry [(2.4)](#eq-2-4) as

$$
\mathcal{M}_H(\rho, P)
= \sum_{\substack{a \ge \beta \\ w \cdot a \le H}} \sum_{0 \le \gamma \le a-\beta} \sum_{k=0}^s \xi_{\rho;\, a, \gamma, k} \, [t^{s-k}] f_{a,P}\bigl(j\omega + \log(1+t)\bigr),
$$

where $\tau(t)^\gamma = \prod_{i=1}^m \tau_i(t)^{\gamma_i}$ and the scalar

$$
\xi_{\rho;\, a, \gamma, k} = \binom{a}{\beta} \binom{a-\beta}{\gamma} \Bigl(\prod_{i=1}^m \epsilon_i^{a_i - \beta_i - \gamma_i}\Bigr) \bigl([t^k] \tau(t)^\gamma\bigr)
$$

is independent of the column $P$. Since $w_i \ge 1$ for all $i$, every multi-index $a$ with $w \cdot a \le H$ satisfies $0 \le a_i \le \lfloor H \rfloor$, hence $0 \le \gamma_i \le \lfloor H \rfloor$, while $0 \le k \le s < H/v_0$ implies $k \le \lfloor H/v_0 \rfloor$. Thus each row $\rho$ is a linear combination of at most

$$
Q_H = (\lfloor H \rfloor + 1)^{2m} (\lfloor H/v_0 \rfloor + 1)
$$

row vectors of the form $\bigl([t^\ell] f_{a,P}(j\omega + \log(1+t))\bigr)_P$ with $a \ge \beta$, $w \cdot a \le H$, and $0 \le \ell \le s$.

Suppose $\xi_{\rho;\, a, \gamma, k} \ne 0$. Because $\tau_i(t)$ vanishes at $t = 0$ to order at least $T_i$, the product $\tau(t)^\gamma$ vanishes to order at least $\sum_{i=1}^m \gamma_i T_i \le k \le s < H/v_0$. Since $T_i \ge F w_i / v_0$, this gives $w \cdot \gamma < H/F$. On the circle $|t| = 1/2$, we have $|\tau_i(t)| \le \sum_{n \ge T_i} 2^{-n}/n \le 1$, so Cauchy's estimate gives $|[t^k]\tau(t)^\gamma| \le 2^k \le 2^s \le \exp(H(\log 2)/v_0)$. Furthermore, $w_i = \lceil \log q_i \rceil < \log q_i + 1$ and $\nu > 0$ imply $q_i^{-\nu} < e^{\nu - \nu w_i}$, whence

$$
|\epsilon_i| = 2j \left|\frac{p_i}{q_i} - \pi\right| \le 2K q_i^{-\nu} < 2K e^{\nu - \nu w_i}.
$$

Together with $\binom{a}{\beta}\binom{a-\beta}{\gamma} \le 4^{|a|}$ and $|a| \le (w \cdot a)/w_* \le H/w_*$, we obtain

$$
\begin{aligned}
\log |\xi_{\rho;\, a, \gamma, k}|
&\le |a|\log 4 + \sum_{i=1}^m (a_i - \beta_i - \gamma_i)\bigl(\log(2K) + \nu - \nu w_i\bigr) + \frac{H\log 2}{v_0} \\
&\le -\nu\, w \cdot (a - \beta) + \nu\, w \cdot \gamma + \frac{H\log 2}{v_0} + \frac{H}{w_*}\bigl(\log 4 + \log(2K) + \nu\bigr) \\
&\le -\nu\, w \cdot (a - \beta) + H\left(\frac{\nu}{F} + \frac{\log 2}{v_0} + \frac{\log 4 + \log(2K) + \nu}{w_*}\right).
\end{aligned}
$$

*Step 2: Degree collisions inside each multi-index group.* By multilinearity, $\Delta_H$ expands into at most $Q_H^M$ terms of the form $\bigl(\prod_\rho \xi_\rho\bigr) \det \mathcal{T}$, where each row $\rho$ is assigned a multi-index $a_\rho$ ($a_\rho \ge \beta_\rho$, $w \cdot a_\rho \le H$) and an order $0 \le \ell_\rho \le s_\rho$, and the $\rho$-th row of $\mathcal{T}$ is $\bigl([t^{\ell_\rho}] f_{a_\rho, P}(j_\rho \omega + \log(1+t))\bigr)_P$. Fix one such choice, and let $n_a$ count how many rows satisfy $a_\rho = a$.

Put $R = 100K$ and $E_{\mathrm{hol}} = 100K/w_0 + \log(200K)/w_*$. On $|z| \le R$, any selected column $P = Y^h X^\alpha$ satisfies $h \le H/w_0$, $|\alpha| \le H/w_*$, and $\binom{\alpha}{a} \le 2^{|\alpha|}$, so

$$
|f_{a,P}(z)| \le \binom{\alpha}{a} e^{hR} R^{|\alpha|} \le e^{H E_{\mathrm{hol}}}.
$$

Expand $f_{a,P}(z) = \sum_{d=0}^{\infty} c_{a,d,P} (z/R)^d$. By Cauchy's estimate on $|z| = R$, $|c_{a,d,P}| \le e^{H E_{\mathrm{hol}}}$ for every $d \ge 0$. On $|t| = 1/2$, we have $|j_\rho \omega + \log(1+t)| \le 2\pi(K-1) + \log 2 < 50K = R/2$, so Cauchy's estimate on $|t| = 1/2$ gives

$$
\left|[t^{\ell_\rho}] \left(\frac{j_\rho \omega + \log(1+t)}{R}\right)^d\right| \le 2^{\ell_\rho} 2^{-d} \le 2^{H/v_0} 2^{-d}.
$$

Expanding $\det \mathcal{T}$ by row multilinearity over all degree tuples $(d_\rho) \in \mathbb{N}^M$ yields an absolutely convergent series, since each coefficient matrix $(c_{a_\rho, d_\rho, P})_{\rho, P}$ has determinant at most $M!\, e^{M H E_{\mathrm{hol}}}$ in modulus and $\sum_{d \ge 0} 2^{-d} = 2$. Whenever two distinct rows $\rho$ and $\rho'$ have $(a_\rho, d_\rho) = (a_{\rho'}, d_{\rho'})$, their rows in $(c_{a_\rho, d_\rho, P})$ are equal and the determinant vanishes. In every nonvanishing summand, the $n_a$ rows assigned to a given $a$ must receive pairwise distinct nonnegative integers $d_\rho$, forcing

$$
\sum_{\rho} d_\rho \ge \sum_{a} \binom{n_a}{2} = \frac{1}{2} \sum_a n_a^2 - \frac{M}{2}.
$$

Splitting $2^{-d_\rho} = 2^{-d_\rho/2} 2^{-d_\rho/2}$, bounding the first factor by $2^{-\frac{1}{4}\sum_a n_a^2 + M/4}$, and summing $2^{-d_\rho/2}$ freely over $d_\rho \ge 0$ gives

$$
|\det \mathcal{T}| \le M!\, (1 - 2^{-1/2})^{-M} 2^{M/4} \exp\left(-c \sum_a n_a^2 + MH\Bigl(\frac{\log 2}{v_0} + E_{\mathrm{hol}}\Bigr)\right),
$$

where $c = (\log 2)/4$.

*Step 3: Dichotomy between collisions and large weights.* Combining Steps 1 and 2 and using $\sum_\rho w \cdot \beta_\rho = MH \bar{w}_H$, each of the at most $Q_H^M$ terms has modulus at most

$$
M!\, (1 - 2^{-1/2})^{-M} 2^{M/4} \exp\Bigl(MH E_{\mathrm{an}} - c\sum_a n_a^2 - \nu\sum_\rho w \cdot (a_\rho - \beta_\rho)\Bigr).
$$

We compare the two cases for the indices $a_\rho$:

- If at least $\eta M$ rows satisfy $w \cdot a_\rho \le AH$, then $\sum_{w \cdot a \le AH} n_a \ge \eta M$. Since there are at most $N_A(H)$ indices in this range, the Cauchy–Schwarz inequality gives $\sum_a n_a^2 \ge (\eta M)^2 / N_A(H)$. Discarding $-\nu\sum_\rho w \cdot (a_\rho - \beta_\rho) \le 0$ (which holds since $a_\rho \ge \beta_\rho$ and $\nu > 0$), the exponent contains $-c \eta^2 M^2 / N_A(H)$.

- Otherwise, more than $(1-\eta)M$ rows satisfy $w \cdot a_\rho > AH$, so $\sum_\rho w \cdot a_\rho \ge (1-\eta) MAH$ and hence $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge MH\bigl(A(1-\eta) - \bar{w}_H\bigr)$. Discarding $-c\sum_a n_a^2 \le 0$, the exponent contains $-\nu M H\bigl(A(1-\eta) - \bar{w}_H\bigr)$.

Summing over at most $Q_H^M$ terms, taking logarithms, and dividing by $MH$ adds to $E_{\mathrm{an}} + \max\{\dots\}$ the remainder

$$
\begin{aligned}
&\frac{\log(M!) + M\log Q_H + \tfrac{M}{4}\log 2 - M\log(1-2^{-1/2})}{MH} \\
&\qquad \le \frac{\log M + \log Q_H + \tfrac{1}{4}\log 2 - \log(1-2^{-1/2})}{H}.
\end{aligned}
$$

Because $M = O(H^{m+1})$ and $Q_H = O(H^{2m+1})$ by Lemma [2.2](#lemma-2-2), this remainder tends to zero as $H \to \infty$, uniformly in the choice of columns, proving [(2.6)](#eq-2-6). $\square$

<a id="sec-3"></a>
## 3. Common base divisibility and the arithmetic lower bound

We now turn to the arithmetic side, which supplies the new ingredient needed to pass below exponent $2$. For general denominators $q_i$, clearing denominators produces a Gaussian-integer matrix $\widetilde{\mathcal{M}}_H$ whose nonzero determinant might be as small as $1$. When every $q_i = b^{n_i}$ is a power of the same integer $b$, each row of $\widetilde{\mathcal{M}}_H$ decomposes into fixed Gaussian-integer vectors weighted by powers of $b$, forcing a large common power of $b$ to divide $\det \widetilde{\mathcal{M}}_H$.

<a id="sec-3-1"></a>
### 3.1. Multilinear divisibility by a common power

To see the mechanism in miniature, consider a $2 \times 2$ integer matrix whose rows are $U_1 = c_{1,1} v_1 + b^{10} c_{1,2} v_2 + b^{10} c_{1,3} v_3$ and $U_2 = c_{2,1} v_1 + b^{10} c_{2,2} v_2 + b^{10} c_{2,3} v_3$, where $v_1, v_2, v_3 \in \mathbb{Z}^2$ are fixed vectors. Expanding $\det(U_1, U_2)$ by linearity in each row produces nine determinants $\det(v_{j_1}, v_{j_2})$. Whenever $j_1 = j_2$, the determinant vanishes. Since only $v_1$ lacks the factor $b^{10}$, every surviving pair $(j_1, j_2)$ with $j_1 \ne j_2$ uses at least one of $v_2$ or $v_3$, so $b^{10}$ divides $\det(U_1, U_2)$ even when $b$ is composite. Lemma [3.1](#lemma-3-1) generalizes this observation to an arbitrary matrix over any commutative ring $R$.

<a id="lemma-3-1"></a>
> **Lemma 3.1.** Let $R$ be a commutative ring, let $I$ and $J$ be finite index sets, and let $b \in R$. Suppose a matrix $U = (U_{i,k})_{i,k \in I}$ over $R$ admits a row decomposition
>
> $$
> U_i = \sum_{j \in J} b^{e(i, j)} c_{i, j}\, v_j \qquad (i \in I),
> $$
>
> where $c_{i, j} \in R$, $v_j \in R^I$, and $e(i, j) \in \mathbb{N}$. Suppose further that there exist integer functions $e_0 : I \to \mathbb{N}$ and $e_1 : J \to \mathbb{N}$, an integer $A_0 \in \mathbb{N}$, and a subset $J_{\mathrm{low}} \subseteq J$ satisfying two conditions:
>
> (i) whenever $c_{i, j} \ne 0$, we have $e(i, j) = e_1(j) - e_0(i) \ge 0$, and
>
> (ii) for every $j \in J \setminus J_{\mathrm{low}}$, we have $e_1(j) \ge A_0$.
>
> Then $b^{\kappa}$ divides $\det U$ in $R$, where
>
> $$
> \kappa = \max\left\{0,\; \bigl(|I| - |J_{\mathrm{low}}|\bigr) A_0 - \sum_{i \in I} e_0(i)\right\}.
> $$

*Proof.* By multilinearity of the determinant in the rows of $U$,

$$
\det U = \sum_{\tau : I \to J} \Bigl(\prod_{i \in I} b^{e(i, \tau(i))} c_{i, \tau(i)}\Bigr) \det(v_{\tau(i)})_{i \in I}.
$$

If $\tau : I \to J$ is not injective, two rows $v_{\tau(i)}$ and $v_{\tau(i')}$ coincide, so $\det(v_{\tau(i)})_{i \in I} = 0$. Likewise, if $c_{i, \tau(i)} = 0$ for some $i \in I$, that term vanishes. For every remaining map $\tau$, the image $\tau(I)$ has cardinality $|I|$, so at least $|I| - |J_{\mathrm{low}}|$ indices $i \in I$ satisfy $\tau(i) \notin J_{\mathrm{low}}$, hence $e_1(\tau(i)) \ge A_0$ by (ii). By (i), each exponent $e(i, \tau(i)) = e_1(\tau(i)) - e_0(i)$ is nonnegative, and summing over $i \in I$ gives

$$
\sum_{i \in I} e(i, \tau(i))
\ge \sum_{\substack{i \in I \\ \tau(i) \notin J_{\mathrm{low}}}} e_1(\tau(i)) - \sum_{i \in I} e_0(i)
\ge \bigl(|I| - |J_{\mathrm{low}}|\bigr) A_0 - \sum_{i \in I} e_0(i).
$$

Since the left-hand side is nonnegative, it is at least $\kappa$, so $b^{\kappa}$ divides every nonvanishing term in the sum and hence divides $\det U$. $\square$

<a id="sec-3-2"></a>
### 3.2. Row decomposition of the rescaled minor

Define the base-$b$ exponent of a multi-index $a \in \mathbb{N}^m$ by

$$
e(a) = \sum_{i=1}^m n_i a_i, \qquad \text{so that } b^{e(a)} = \prod_{i=1}^m q_i^{a_i}.
$$

To clear the denominators of the Taylor polynomials $G_i(t)$, define

$$
D_H = \prod_{i=1}^m \operatorname{lcm}(1, \dots, T_i - 1)^{\lfloor H/w_i \rfloor},
$$

with the empty least common multiple equal to $1$ when $T_i = 1$. Construct the rescaled minor matrix $\widetilde{\mathcal{M}}_H$ by multiplying each column $\sigma = (h, \alpha)$ of $\mathcal{M}_H$ by $b^{e(\alpha)}$ and each row $\rho = (j, s, \beta)$ of $\mathcal{M}_H$ by $D_H b^{-e(\beta)}$:

$$
\widetilde{\mathcal{M}}_H(\rho, \sigma) = D_H\, b^{e(\alpha) - e(\beta)}\, \mathcal{M}_H(\rho, \sigma).
$$

Set $\mathcal{A}_H = \{a \in \mathbb{N}^m : w \cdot a \le H\}$ and define the finite label set

$$
\mathcal{J}_H = \{0, 1, \dots, K-1\} \times \mathcal{A}_H \times \{0, 1, \dots, \lfloor H/w_0 \rfloor\}.
$$

For each label $(j', a, \ell) \in \mathcal{J}_H$, define a vector $v_{j', a, \ell}$ indexed by the selected columns $\sigma = (h, \alpha)$ of $\mathcal{M}_H$ by

$$
v_{j', a, \ell}(\sigma) = \begin{cases}
\displaystyle \binom{h}{\ell} \binom{\alpha}{a} \prod_{i=1}^m (2\mathrm{i} j' p_i)^{\alpha_i - a_i}, & \text{if } a \le \alpha \text{ and } \ell \le h, \\
0, & \text{otherwise,}
\end{cases}
$$

with the standard convention $0^0 = 1$ when $j' = 0$ and $\alpha_i = a_i$. Since every exponent $\alpha_i - a_i$ in the first branch is nonnegative, each coordinate $v_{j',a,\ell}(\sigma)$ is a well-defined element of $\mathbb{Z}[\mathrm{i}]$. Crucially, $v_{j',a,\ell}$ depends only on $(j', a, \ell)$ and $\sigma$, and not on $s$ or $\beta$.

<a id="lemma-3-2"></a>
> **Lemma 3.2 (Row decomposition).** For each row $\rho = (j, s, \beta)$ of $\mathcal{M}_H$ and each label $(j', a, \ell) \in \mathcal{J}_H$, define
>
> $$
> c_{\rho;\, j', a, \ell} = \begin{cases}
> D_H \binom{a}{\beta} [t^{s-\ell}] \prod_{i=1}^m G_i(t)^{a_i - \beta_i}, & \text{if } j' = j,\; a \ge \beta,\; \text{and } \ell \le s, \\
> 0, & \text{otherwise.}
> \end{cases}
> $$
>
> Then $c_{\rho;\, j', a, \ell} \in \mathbb{Z}$ for all $\rho$ and $(j', a, \ell) \in \mathcal{J}_H$, and the $\rho$-th row of $\widetilde{\mathcal{M}}_H$ satisfies
>
> <a id="eq-3-1"></a>
> $$
> \bigl(\widetilde{\mathcal{M}}_H\bigr)_\rho = \sum_{(j', a, \ell) \in \mathcal{J}_H} b^{\max\{0,\, e(a) - e(\beta)\}}\, c_{\rho;\, j', a, \ell}\, v_{j', a, \ell}. \tag{3.1}
> $$

*Proof.* Fix a row $\rho = (j, s, \beta)$ and a selected column $\sigma = (h, \alpha)$. If $\beta_i > \alpha_i$ for some $i$, then both $\mathcal{M}_H(\rho, \sigma) = 0$ (as $u^\beta$ cannot appear in [(2.4)](#eq-2-4)) and every summand in [(3.1)](#eq-3-1) vanishes (as $a \ge \beta$ and $a \le \alpha$ cannot hold simultaneously). Assume now that $\beta \le \alpha$.

By [(2.4)](#eq-2-4), expanding $[u^\beta] \prod_{i=1}^m (j r_i + G_i(t) + u_i)^{\alpha_i}$ as $\binom{\alpha}{\beta}\prod_{i=1}^m (j r_i + G_i(t))^{\alpha_i - \beta_i}$ and multiplying by $D_H b^{e(\alpha) - e(\beta)} = D_H \prod_{i=1}^m q_i^{\alpha_i - \beta_i}$ absorbs $q_i$ into each factor via $q_i r_i = 2\mathrm{i} p_i$ and yields

$$
\widetilde{\mathcal{M}}_H(\rho, \sigma) = D_H \binom{\alpha}{\beta} [t^s] (1+t)^h \prod_{i=1}^m \bigl(2\mathrm{i} j p_i + q_i G_i(t)\bigr)^{\alpha_i - \beta_i}.
$$

Expand each factor $(2\mathrm{i} j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$ by the binomial theorem, writing the power of $q_i G_i(t)$ as $a_i - \beta_i$ with $\beta_i \le a_i \le \alpha_i$, and expand $(1+t)^h = \sum_{\ell=0}^h \binom{h}{\ell} t^\ell$. Applying $\binom{\alpha}{\beta}\binom{\alpha-\beta}{a-\beta} = \binom{\alpha}{a}\binom{a}{\beta}$ and $\prod_{i=1}^m q_i^{a_i - \beta_i} = b^{e(a) - e(\beta)}$ gives

$$
\widetilde{\mathcal{M}}_H(\rho, \sigma)
= \sum_{\beta \le a \le \alpha} \sum_{\ell=0}^{\min(s, h)} b^{e(a) - e(\beta)} \left(D_H \binom{a}{\beta} [t^{s-\ell}] \prod_{i=1}^m G_i(t)^{a_i - \beta_i}\right) \binom{h}{\ell} \binom{\alpha}{a} \prod_{i=1}^m (2\mathrm{i} j p_i)^{\alpha_i - a_i}.
$$

Every selected column satisfies $w_0 h + w \cdot \alpha \le H$, so any $a \le \alpha$ satisfies $w \cdot a \le H$ ($a \in \mathcal{A}_H$), and any $\ell \le h$ satisfies $\ell \le \lfloor H/w_0 \rfloor$. Extending the sum to all $(j', a, \ell) \in \mathcal{J}_H$ adds only zero terms and proves [(3.1)](#eq-3-1).

Finally, for any $a \in \mathcal{A}_H$ with $a \ge \beta$, we have $a_i - \beta_i \le a_i \le \lfloor H/w_i \rfloor$ for each $1 \le i \le m$. Because $\operatorname{lcm}(1, \dots, T_i - 1) G_i(t) \in \mathbb{Z}[t]$, the polynomial $\operatorname{lcm}(1, \dots, T_i - 1)^{\lfloor H/w_i \rfloor} G_i(t)^{a_i - \beta_i}$ has integer coefficients. Multiplying over $1 \le i \le m$ shows that $D_H [t^{s-\ell}] \prod_{i=1}^m G_i(t)^{a_i - \beta_i} \in \mathbb{Z}$, hence $c_{\rho;\, j', a, \ell} \in \mathbb{Z}$. $\square$

<a id="sec-3-3"></a>
### 3.3. The improved arithmetic lower bound

Combining Lemmas [3.1](#lemma-3-1) and [3.2](#lemma-3-2) yields an arithmetic lower bound in which the cost $1 - \bar{w}_H$ from [[19](#ref-openai2026)] is replaced by $1 - A(1-\eta)$.

<a id="proposition-3-3"></a>
> **Proposition 3.3 (Arithmetic lower bound).** Let $0 < A < 1$ and $0 < \eta < 1$, and set $\Lambda = 4\log 2$. For any degree $H > 0$ at which $\mathcal{M}_H$ is defined and satisfies
>
> <a id="eq-3-2"></a>
> $$
> K\bigl(1 + \lfloor H/w_0 \rfloor\bigr) N_A(H) \le \eta M, \tag{3.2}
> $$
>
> we have
>
> <a id="eq-3-3"></a>
> $$
> \frac{\log|\Delta_H|}{MH} \ge -\bigl(1 - A(1-\eta)\bigr) - E_{\mathrm{ar}}, \tag{3.3}
> $$
>
> where
>
> $$
> E_{\mathrm{ar}} = \frac{\Lambda F m}{v_0} + \frac{1}{w_*}.
> $$

*Proof.* Define the subset of low-weight labels

$$
\mathcal{J}_{\mathrm{low}} = \{(j', a, \ell) \in \mathcal{J}_H : w \cdot a \le A H\}.
$$

By definition of $N_A(H)$ and $\mathcal{J}_H$, we have $|\mathcal{J}_{\mathrm{low}}| \le K(1 + \lfloor H/w_0 \rfloor) N_A(H) \le \eta M$. Every label $(j', a, \ell) \in \mathcal{J}_H \setminus \mathcal{J}_{\mathrm{low}}$ satisfies $w \cdot a > AH$. Since $w_i = \lceil \log q_i \rceil < \log q_i + 1$ and $\log q_i = n_i \log b$, we obtain

$$
e(a) \log b = \sum_{i=1}^m a_i \log q_i > \sum_{i=1}^m a_i (w_i - 1) = w \cdot a - |a| \ge w \cdot a - \frac{w \cdot a}{w_*} \ge A H - \frac{H}{w_*},
$$

because $w \cdot a \le H$. Putting $A_0 = \max\bigl\{0,\, \lceil (A H - H/w_*)/\log b \rceil\bigr\} \in \mathbb{N}$, every $(j', a, \ell) \in \mathcal{J}_H \setminus \mathcal{J}_{\mathrm{low}}$ satisfies $e(a) \ge A_0$, because $e(a) \in \mathbb{N}$ and $e(a) > (A H - H/w_*)/\log b$.

Apply Lemma [3.1](#lemma-3-1) in $R = \mathbb{Z}[\mathrm{i}]$ to $U = \widetilde{\mathcal{M}}_H$ via Lemma [3.2](#lemma-3-2), with $e_0(\rho) = e(\beta_\rho)$, $e_1(j', a, \ell) = e(a)$, and $e(\rho; j', a, \ell) = \max\{0, e(a) - e(\beta_\rho)\}$. Whenever $c_{\rho;\, j', a, \ell} \ne 0$, we have $a \ge \beta_\rho$, so $e(a) - e(\beta_\rho) \ge 0$ and condition (i) holds. Thus $b^{\kappa}$ divides $\det \widetilde{\mathcal{M}}_H$ in $\mathbb{Z}[\mathrm{i}]$, where

$$
\kappa = \max\Bigl\{0,\; (M - |\mathcal{J}_{\mathrm{low}}|) A_0 - \sum_\rho e(\beta_\rho)\Bigr\}.
$$

Since $\mathcal{M}_H$ is nonsingular and $D_H, b > 0$, we have $\det \widetilde{\mathcal{M}}_H \ne 0$. Every nonzero Gaussian integer has modulus at least $1$, so $|\det \widetilde{\mathcal{M}}_H| \ge b^{\kappa}$, and therefore

$$
\log |\det \widetilde{\mathcal{M}}_H| \ge \kappa \log b \ge (M - |\mathcal{J}_{\mathrm{low}}|) A_0 \log b - \sum_\rho e(\beta_\rho) \log b.
$$

On the other hand, undoing the row and column rescalings gives

$$
\log |\det \widetilde{\mathcal{M}}_H| = M \log D_H - \sum_\rho e(\beta_\rho) \log b + \sum_\sigma e(\alpha_\sigma) \log b + \log|\Delta_H|.
$$

The row terms $\sum_\rho e(\beta_\rho)\log b$ cancel identically. For each of the $M$ selected columns $\sigma = (h_\sigma, \alpha_\sigma)$, we have $e(\alpha_\sigma)\log b = \sum_{i=1}^m \alpha_{\sigma,i} \log q_i \le w \cdot \alpha_\sigma \le H$, so $\sum_\sigma e(\alpha_\sigma)\log b \le MH$. Moreover, $M - |\mathcal{J}_{\mathrm{low}}| \ge (1-\eta)M$, $A_0 \ge 0$, and $A_0 \log b \ge A H - H/w_*$, whence

$$
(M - |\mathcal{J}_{\mathrm{low}}|) A_0 \log b \ge (1-\eta) M A_0 \log b \ge (1-\eta) M \Bigl(A H - \frac{H}{w_*}\Bigr) \ge (1-\eta) M A H - \frac{M H}{w_*}.
$$

Combining these estimates yields

<a id="eq-3-4"></a>
$$
\frac{\log|\Delta_H|}{MH} \ge -\bigl(1 - A(1-\eta)\bigr) - \frac{1}{w_*} - \frac{\log D_H}{H}. \tag{3.4}
$$

To bound $\log D_H$, recall the elementary estimate $\log \operatorname{lcm}(1,\dots,N) \le \Lambda N$ for every integer $N \ge 0$. For $N = 0$, $\operatorname{lcm}(\varnothing) = 1$ gives $0 \le 0$. For $N \ge 1$ and any $\ell \ge 1$, the $p$-adic valuation of $\operatorname{lcm}(1,\dots,2\ell)/\operatorname{lcm}(1,\dots,\ell)$ equals $1$ if a power $p^k$ lies in $(\ell, 2\ell]$ (at most one power of $p$ can lie in $(\ell, 2\ell]$ since $p \ge 2$) and $0$ otherwise. Whenever $p^k \in (\ell, 2\ell]$, the $k$-th term of Legendre's formula $v_p\bigl(\binom{2\ell}{\ell}\bigr) = \sum_{r \ge 1} \bigl(\lfloor 2\ell/p^r \rfloor - 2\lfloor \ell/p^r \rfloor\bigr)$ equals $1 - 0 = 1$ and all other terms are nonnegative, so $\operatorname{lcm}(1,\dots,2\ell)/\operatorname{lcm}(1,\dots,\ell)$ divides $\binom{2\ell}{\ell} \le 4^\ell$. Multiplying over $\ell = 1, 2, 4, \dots, 2^r$ with $2^r < N \le 2^{r+1}$ gives

$$
\operatorname{lcm}(1,\dots,N) \le \operatorname{lcm}(1,\dots,2^{r+1}) \le \prod_{j=0}^r 4^{2^j} = 4^{2^{r+1}-1} < 4^{2N},
$$

so $\log \operatorname{lcm}(1,\dots,N) \le (4\log 2) N = \Lambda N$. Applying this to $T_i - 1$ and noting that $T_i = \lceil F w_i / v_0 \rceil$ satisfies $T_i - 1 < F w_i / v_0$ strictly for every $i$ (so $\log \operatorname{lcm}(1,\dots,T_i-1) < \Lambda F w_i / v_0$, including when $T_i = 1$), we obtain

$$
\frac{\log D_H}{H} = \sum_{i=1}^m \frac{\lfloor H/w_i \rfloor}{H} \log \operatorname{lcm}(1, \dots, T_i - 1) \le \Lambda \sum_{i=1}^m \frac{T_i - 1}{w_i} < \frac{\Lambda F m}{v_0}.
$$

Substituting this bound into [(3.4)](#eq-3-4) proves [(3.3)](#eq-3-3). $\square$

<a id="sec-4"></a>
## 4. Choice of parameters and proof of Theorem [1.1](#theorem-1-1)

We now choose the parameters in strict order (Table [1](#tab-1)) so that the arithmetic lower bound of Proposition [3.3](#proposition-3-3) and the analytic upper bound of Proposition [2.3](#proposition-2-3) become incompatible for every $\nu > 1$.

<a id="lemma-4-1"></a>
> **Lemma 4.1.** For every real $\nu > 1$, there exist positive rational numbers $\theta, A, B, C, \eta$ with $\theta, A, B, \eta \in (0, 1)$ and $C > 1$ such that
>
> <a id="eq-4-1"></a>
> $$
> A^2 < \theta < A < B < \min\Bigl\{\frac{1}{C},\; C\theta\Bigr\}, \qquad C > \frac{A}{\theta} > 1, \qquad C\theta < 1, \tag{4.1}
> $$
>
> and
>
> <a id="eq-4-2"></a>
> $$
> g := \nu\bigl(A(1-\eta) - \theta\bigr) - \bigl(1 - A(1-\eta)\bigr) > 0. \tag{4.2}
> $$

*Proof.* Choose a rational number $\lambda$ strictly between $1/2$ and $\nu/(\nu+1)$, which is nonempty because $\nu > 1$. For a sufficiently small positive rational $\delta$, put $\theta = 1 - \delta$ and $A = 1 - \lambda\delta$. Then $0 < \theta < A < 1$, and

$$
\theta - A^2 = (2\lambda - 1)\delta - \lambda^2 \delta^2 > 0, \qquad
\nu(A - \theta) - (1 - A) = \bigl(\nu - (\nu + 1)\lambda\bigr)\delta > 0
$$

for $\delta > 0$ sufficiently small. Since $A^2 < \theta < A$, the interval $(A/\theta, 1/A)$ is nonempty and satisfies $A/\theta > 1$. Choose any rational $C \in (A/\theta, 1/A)$. Then $C\theta < \theta/A < 1$ and $A < \min\{1/C, C\theta\}$ because $CA < 1$ and $A < C\theta$. Choose any rational $B \in (A, \min\{1/C, C\theta\})$, verifying [(4.1)](#eq-4-1). Finally, the strict inequality $\nu(A - \theta) - (1-A) > 0$ persists for a sufficiently small rational $\eta \in (0, 1)$, proving [(4.2)](#eq-4-2). $\square$

<a id="tab-1"></a>

**Table 1.** Strict dependency order of parameter choices in the proof of Theorem [1.1](#theorem-1-1).

| Stage | Parameters chosen | Dependencies and governing constraints |
| --- | --- | --- |
| 1 | $\theta, A, B, C, \eta \in \mathbb{Q}$ | Depends only on $\nu$, satisfying [(4.1)](#eq-4-1) and gap $g > 0$ in [(4.2)](#eq-4-2) |
| 2 | $F > 2/\theta$ | Depends on $\nu, \theta, g$, making $\nu/F < \varepsilon_0/3$ |
| 3 | $m, K, w_0, v_0$ | Ensures $cL > 2$, $2(m+1)KA^m < \eta/2$, and $v_0, w_0$ budget $< \varepsilon_0/3$ |
| 4 | $(p_i, q_i)_{i=1}^m$, $w_i$ | Meets Theorem [2.1](#theorem-2-1) thresholds and $w_*$ budget $< \varepsilon_0/3$ |
| 5 | $H \to \infty$ | Full-row minor $\Delta_H \ne 0$ exists and remainder $o(1) \to 0$ |

*Proof of Theorem [1.1](#theorem-1-1).* Taking $p = \lfloor b^n\pi \rfloor$ gives $0 \le b^n\pi - p < 1$, hence $|\pi - p/b^n| \le b^{-n}$ for all $n \in \mathbb{N}$ and $\mu_b(\pi) \ge 1$. Suppose towards a contradiction that $\mu_b(\pi) > 1$. Then there exist a real number $\nu > 1$ and infinitely many pairs $(p, q)$ with $q = b^n$ satisfying [(2.3)](#eq-2-3).

Let $\theta, A, B, C, \eta$ be the parameters given by Lemma [4.1](#lemma-4-1), and set $\varepsilon_0 = \min\{g/2, 1/2\} > 0$. Recall $c = (\log 2)/4$ and $\Lambda = 4\log 2$. We fix the remaining data in five stages as summarized in Table [1](#tab-1):

1. Choose $F > 2/\theta$ sufficiently large that $\nu/F < \varepsilon_0/3$.

2. For each candidate dimension $m \ge 1$, put
  $$
  K = \lfloor C^m \rfloor, \qquad w_0 = B^{-m}, \qquad v_0 = 2K\theta^m w_0.
  $$
  Since $C > 1$, we have $K \ge 1$ once $m$ is large enough. Since $C\theta < 1$ and $K \le C^m$, we have $K\theta^m < 1$ and $K w_0 \theta^m / v_0 = 1/2 < 1$, so [(2.1)](#eq-2-1) holds. At fixed $m$, Lemma [2.2](#lemma-2-2) evaluates the $H \to \infty$ limits of the collision ratio in [(2.6)](#eq-2-6) and the low-weight label ratio in [(3.2)](#eq-3-2):
  $$
  \begin{aligned}
  L := \lim_{H \to \infty} \frac{\eta^2 M}{H N_A(H)} &= \frac{\eta^2}{2(m+1)} \left(\frac{B}{A}\right)^m, \\
  \lim_{H \to \infty} \frac{K(1 + \lfloor H/w_0 \rfloor) N_A(H)}{M} &= 2(m+1) K A^m.
  \end{aligned}
  $$
  As $m \to \infty$, since $B > A$ and $CA < 1$ by [(4.1)](#eq-4-1), we have $L \to \infty$ and $2(m+1)K A^m \le 2(m+1)(CA)^m \to 0$. Moreover, $K/w_0 \le (CB)^m \to 0$ (since $CB < 1$) and $v_0 = 2K(\theta/B)^m \sim 2(C\theta/B)^m \to \infty$ (since $B < C\theta$), so $(\Lambda Fm + 2\log 2)/v_0 \to 0$ as well. Fix an integer $m \ge 1$ sufficiently large that $K \ge 1$,
  $$
  cL > 2, \qquad 2(m+1)K A^m < \frac{\eta}{2}, \qquad \frac{\Lambda Fm + 2\log 2}{v_0} + \frac{100K}{w_0} < \frac{\varepsilon_0}{3}.
  $$

3. With $m, K, w_0, v_0, \theta, F$ now fixed, the total error budget from Propositions [2.3](#proposition-2-3) and [3.3](#proposition-3-3) is
  $$
  E_{\mathrm{an}} + E_{\mathrm{ar}} = \frac{\nu}{F} + \left(\frac{\Lambda Fm + 2\log 2}{v_0} + \frac{100K}{w_0}\right) + \frac{1 + \log 4 + \log(2K) + \nu + \log(200K)}{w_*}.
  $$
  Because [(2.3)](#eq-2-3) holds for arbitrarily large powers $q = b^n$, we can choose $m$ pairs $(p_i, q_i)$ with $q_i = b^{n_i} \ge 2$ and $p_i \ne 0$ successively so that $w_i = \lceil \log q_i \rceil$ satisfy all successive thresholds of Theorem [2.1](#theorem-2-1), and simultaneously $w_* = \min_{1 \le i \le m} w_i$ is large enough that
  $$
  \frac{1 + \log 4 + \log(2K) + \nu + \log(200K)}{w_*} < \frac{\varepsilon_0}{3}.
  $$
  Adding the three bounds gives $E_{\mathrm{an}} + E_{\mathrm{ar}} < \varepsilon_0$.

Now let $H \to \infty$ through the unbounded sequence of degrees supplied by Theorem [2.1](#theorem-2-1) for which the modified map [(2.2)](#eq-2-2) is surjective and the full-row minor $\Delta_H \ne 0$ exists. For all sufficiently large $H$, the label-count ratio in [(3.2)](#eq-3-2) is below $\eta$ (since its limit is $2(m+1)KA^m < \eta/2$), so Proposition [3.3](#proposition-3-3) gives

$$
\frac{\log|\Delta_H|}{MH} \ge -\bigl(1 - A(1-\eta)\bigr) - E_{\mathrm{ar}}.
$$

Comparing this with [(2.6)](#eq-2-6) from Proposition [2.3](#proposition-2-3), at least one of two inequalities must hold for arbitrarily large $H$:

- If the first term in the maximum in [(2.6)](#eq-2-6) dominates, then
  $$
  c\frac{\eta^2 M}{H N_A(H)} \le 1 - A(1-\eta) + E_{\mathrm{an}} + E_{\mathrm{ar}} + o(1) < 1 + \varepsilon_0 + o(1) \le \frac{3}{2} + o(1),
  $$
  contradicting $c(\eta^2 M)/(H N_A(H)) \to cL > 2$.

- If the second term in the maximum dominates, then
  $$
  \nu\bigl(A(1-\eta) - \bar{w}_H\bigr) - \bigl(1 - A(1-\eta)\bigr) \le E_{\mathrm{an}} + E_{\mathrm{ar}} + o(1) < \varepsilon_0 + o(1) \le \frac{g}{2} + o(1),
  $$
  whereas $\bar{w}_H \le \theta$ by Lemma [2.2](#lemma-2-2) forces the left-hand side to be at least $\nu(A(1-\eta) - \theta) - (1 - A(1-\eta)) = g > 0$, again a contradiction.

Both alternatives fail for large $H$. Thus [(2.3)](#eq-2-3) has only finitely many solutions for every $\nu > 1$, so $\mu_b(\pi) = 1$. $\square$

<a id="sec-5"></a>
## 5. Smooth denominators, continued fractions, and base-$b$ digits

In this section we deduce Theorem [1.2](#theorem-1-2) and Corollaries [1.3](#corollary-1-3) and [1.4](#corollary-1-4) from Theorem [1.1](#theorem-1-1).

<a id="sec-5-1"></a>
### 5.1. Covering smooth integers by bounded bases

<a id="lemma-5-1"></a>
> **Lemma 5.1.** Let $S$ be a nonempty finite set of primes, put $P_S = \prod_{r \in S} r$, and let $J \ge 1$ be an integer. For any integer $q = \prod_{r \in S} r^{e_r}$ with $e_r \ge 0$, set $|e| = \sum_{r \in S} e_r$ and $k = \lfloor |e|/J \rfloor + 1$. Then there exists an integer $\tilde{b}$ satisfying $1 \le \tilde{b} \le P_S^J$, $q \mid \tilde{b}^k$, and $q \le \tilde{b}^k \le q P_S^k$.

*Proof.* Define $\tilde{b} = \prod_{r \in S} r^{\lfloor e_r/k \rfloor + 1}$. Because $e_r \le |e| < J k$, we have $\lfloor e_r/k \rfloor + 1 \le J$ for every $r \in S$, and hence $1 \le \tilde{b} \le P_S^J$. Moreover,

$$
e_r \le \bigl(\lfloor e_r/k \rfloor + 1\bigr) k \le e_r + k
$$

for every $r \in S$, which gives $q \mid \tilde{b}^k$ and $q \le \tilde{b}^k \le q P_S^k$. $\square$

*Proof of Theorem [1.2](#theorem-1-2).* If $S = \varnothing$, the only integer with all prime factors in $S$ is $q = 1$, so the statement holds vacuously for $q_0 = 2$. Assume $S \ne \varnothing$ and put $P_S = \prod_{r \in S} r \ge 2$. Given $\varepsilon > 0$, set $\nu = 1 + \varepsilon/2$ and choose $\delta > 0$ small enough that $\nu(1 + \delta) < 1 + \varepsilon$. Fix an integer $J \ge 1$ such that

$$
\frac{\log P_S}{J \log 2} < \frac{\delta}{2}.
$$

Because Theorem [1.1](#theorem-1-1) holds for each of the finitely many integer bases $2 \le \tilde{b} \le P_S^J$, there exists a uniform threshold $k_0$ such that $|\pi - m/\tilde{b}^k| > (\tilde{b}^k)^{-\nu}$ for all $k \ge k_0$, all $2 \le \tilde{b} \le P_S^J$, and all $m \in \mathbb{Z}$.

Now let $q = \prod_{r \in S} r^{e_r} \ge 2$ have all prime factors in $S$, and let $|e| = \sum_{r \in S} e_r$ and $k = \lfloor |e|/J \rfloor + 1$ be as in Lemma [5.1](#lemma-5-1), yielding $\tilde{b}$ with $1 \le \tilde{b} \le P_S^J$, $q \mid \tilde{b}^k$, and $q \le \tilde{b}^k \le q P_S^k$. Since $q \ge 2$, we necessarily have $\tilde{b} \ge 2$. Furthermore, $\tilde{b}^k \ge q$ implies $k \ge (\log q)/(J \log P_S)$, so $k \ge k_0$ for all sufficiently large $q$. Since every prime in $S$ is at least $2$, we have $2^{|e|} \le q$, hence $|e| \le (\log q)/\log 2$ and

$$
k \le \frac{|e|}{J} + 1 \le \frac{\log q}{J \log 2} + 1.
$$

Using $\tilde{b}^k \le q P_S^k$, we deduce that for all sufficiently large $q$,

$$
\log(\tilde{b}^k) \le \log q + \left(\frac{\log q}{J \log 2} + 1\right)\log P_S \le \left(1 + \frac{\delta}{2}\right)\log q + \log P_S \le (1 + \delta)\log q,
$$

that is, $\tilde{b}^k \le q^{1+\delta}$. Writing $p/q = (p \tilde{b}^k / q) / \tilde{b}^k$ with integer numerator $p \tilde{b}^k / q$, Theorem [1.1](#theorem-1-1) gives

$$
\left|\pi - \frac{p}{q}\right| > (\tilde{b}^k)^{-\nu} \ge q^{-\nu(1+\delta)} > q^{-1-\varepsilon}
$$

for all $p \in \mathbb{Z}$ and all sufficiently large $S$-smooth integers $q$. $\square$

<a id="sec-5-2"></a>
### 5.2. Prime factors of denominators and base-$b$ digits

*Proof of Corollary [1.3](#corollary-1-3).* Suppose for contradiction that there exists a bound $P_0$ such that $P(q_k) \le P_0$ along an infinite subsequence of indices $k$. Letting $S$ be the finite set of all primes at most $P_0$, every $q_k$ in this subsequence has all its prime factors in $S$. Since $q_k \to \infty$, applying Theorem [1.2](#theorem-1-2) with $\varepsilon = \delta/2$ gives $|\pi - p_k/q_k| > q_k^{-1-\delta/2} > q_k^{-1-\delta}$ for sufficiently large $q_k$ in the subsequence, contradicting the hypothesis.

For the simple continued-fraction convergents $p_k/q_k$ of $\pi$, it is classical [[14](#ref-khinchin1964)] that $q_k \to \infty$ and $|\pi - p_k/q_k| < 1/(q_k q_{k+1}) < q_k^{-2}$ for all $k \ge 1$, so the first part applies with $\delta = 1$. $\square$

*Proof of Corollary [1.4](#corollary-1-4).* Write $\pi = d_0 + \sum_{k=1}^{\infty} d_k b^{-k}$ with $d_0 = \lfloor \pi \rfloor$ and $d_k \in \{0, 1, \dots, b-1\}$. To prove (a), suppose that for some integers $m > n \ge 1$ and some digit $d \in \{0, \dots, b-1\}$, we have $d_{n+1} = d_{n+2} = \dots = d_m = d$. Put

$$
p = (b-1)\Bigl(d_0 b^n + \sum_{k=1}^n d_k b^{n-k}\Bigr) + d \in \mathbb{Z}.
$$

Then $p/\bigl((b-1)b^n\bigr) = d_0 + \sum_{k=1}^n d_k b^{-k} + \sum_{k=n+1}^{\infty} d\, b^{-k}$, and therefore

$$
\left|\pi - \frac{p}{(b-1)b^n}\right| = \left|\sum_{k=m+1}^{\infty} \frac{d_k - d}{b^k}\right| \le \sum_{k=m+1}^{\infty} \frac{b-1}{b^k} = b^{-m}.
$$

Every denominator $(b-1)b^n$ has all its prime factors in the fixed finite set $S$ of prime divisors of $b(b-1)$. Applying Theorem [1.2](#theorem-1-2) to $S$ with $\varepsilon/4$ shows that for all sufficiently large $n$,

$$
\left|\pi - \frac{p}{(b-1)b^n}\right| > \bigl((b-1)b^n\bigr)^{-1-\varepsilon/4} \ge b^{-(1+\varepsilon/2)n},
$$

where the second inequality holds once $b^{\varepsilon n / 4} \ge (b-1)^{1+\varepsilon/4}$. Comparing the upper and lower bounds yields $b^{-m} > b^{-(1+\varepsilon/2)n}$, so $m < (1+\varepsilon/2)n$. On the other hand, once $n > 2/\varepsilon$, we have

$$
\lfloor (1+\varepsilon)n \rfloor > (1+\varepsilon)n - 1 > \left(1 + \frac{\varepsilon}{2}\right)n,
$$

so $d_{n+1}, \dots, d_{\lfloor(1+\varepsilon)n\rfloor}$ cannot all be equal for large $n$, proving (a).

For (b), because $\pi$ is irrational, its base-$b$ expansion is not eventually periodic, so the sequence $1 \le m_1 < m_2 < \dots$ of indices $m$ where $d_m \ne d_{m+1}$ is infinite. Between two consecutive change indices $m_j$ and $m_{j+1}$, the digits $d_{m_j + 1}, d_{m_j + 2}, \dots, d_{m_{j+1}}$ are all equal. Fix any $\varepsilon > 0$. By part (a), for all sufficiently large $j$ we must have $m_{j+1} < (1+\varepsilon) m_j$. It follows that

$$
\limsup_{j \to \infty} \frac{\log m_j}{j} \le \log(1 + \varepsilon),
$$

and letting $\varepsilon \to 0$ gives $(\log m_j)/j \to 0$ as $j \to \infty$. For any $N \ge m_1$, let $j = C_b(N)$ so that $m_j \le N < m_{j+1}$. As $N \to \infty$, we have $j \to \infty$ and

$$
\frac{\log N}{C_b(N)} < \frac{\log m_{j+1}}{j} = \frac{\log m_{j+1}}{j+1} \cdot \frac{j+1}{j} \longrightarrow 0,
$$

whence $C_b(N)/\log N \to \infty$.

Finally, fix any digit $d \in \{0, \dots, b-1\}$. For each change index $m_j \le N - 1$, we have $\{m_j, m_j + 1\} \subseteq \{1, \dots, N\}$ and $d_{m_j} \ne d_{m_j + 1}$, so at least one of $d_{m_j}$ and $d_{m_j + 1}$ is not equal to $d$. Every position $k \in \{1, \dots, N\}$ appears in at most two pairs $\{k-1, k\}$ and $\{k, k+1\}$, so

$$
\#\{1 \le k \le N : d_k \ne d\} \ge \frac{1}{2} C_b(N-1).
$$

Dividing by $\log N$ and letting $N \to \infty$ proves that the count of digits different from $d$ grows faster than any constant multiple of $\log N$. In base $2$, taking $d = 1$ bounds the count of zeros and taking $d = 0$ bounds the count of ones. $\square$

**Remark.** Taking Theorem [2.1](#theorem-2-1) from [[19](#ref-openai2026)] as input, all remaining proofs above are complete on paper. Independently, every numbered result in this paper, together with the orbit-distance characterization in the Introduction, has been formalized and verified in Lean 4.36.0 (incorporating the upstream formalization of Theorem [2.1](#theorem-2-1) from [[19](#ref-openai2026)]) using only Lean's standard axioms. The formalization and an online HTML edition are available at [https://github.com/YinkaiYu/pi-base-b-irrationality-exponent](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent) and [https://www.yykspace.com/pi-base-b-irrationality-exponent/](https://www.yykspace.com/pi-base-b-irrationality-exponent/).

<a id="sec-references"></a>
## References

<a id="ref-adamczewski-bugeaud2007"></a>
1. Boris Adamczewski and Yann Bugeaud. On the complexity of algebraic numbers. I. Expansions in integer bases. *Ann. of Math. (2)*, 165(2):547–565, 2007. [doi:10.4007/annals.2007.165.547](https://doi.org/10.4007/annals.2007.165.547)

<a id="ref-allez2026"></a>
2. Gregory Allez. La conjecture de Allez Gregory : synthèse des travaux de PI. Public research note, November 2026, §§4, 6.3. [Link](https://fr.linkedin.com/pulse/la-conjecture-de-allez-gregory-synth%C3%A8se-des-travaux-pi-gregory-allez-pb6ye)

<a id="ref-amou-bugeaud2010"></a>
3. Masaaki Amou and Yann Bugeaud. Exponents of Diophantine approximation and expansions in integer bases. *J. Lond. Math. Soc. (2)*, 81(2):297–316, 2010. [doi:10.1112/jlms/jdp070](https://doi.org/10.1112/jlms/jdp070)

<a id="ref-bbcp2004"></a>
4. David H. Bailey, Jonathan M. Borwein, Richard E. Crandall, and Carl Pomerance. On the binary expansions of algebraic numbers. *J. Théor. Nombres Bordeaux*, 16(3):487–518, 2004. [doi:10.5802/jtnb.457](https://doi.org/10.5802/jtnb.457)

<a id="ref-bailey-crandall2002"></a>
5. David H. Bailey and Richard E. Crandall. Random generators and normal numbers. *Experiment. Math.*, 11(4):527–546, 2002. [doi:10.1080/10586458.2002.10504704](https://doi.org/10.1080/10586458.2002.10504704)

<a id="ref-borel1909"></a>
6. Émile Borel. Les probabilités dénombrables et leurs applications arithmétiques. *Rend. Circ. Mat. Palermo*, 27:247–271, 1909. [doi:10.1007/BF03019651](https://doi.org/10.1007/BF03019651)

<a id="ref-bugeaud2004"></a>
7. Yann Bugeaud. *Approximation by Algebraic Numbers*. Volume 160 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2004. [doi:10.1017/CBO9780511542886](https://doi.org/10.1017/CBO9780511542886)

<a id="ref-bugeaud2008"></a>
8. Yann Bugeaud. Diophantine approximation and Cantor sets. *Math. Ann.*, 341(3):677–684, 2008. [doi:10.1007/s00208-008-0209-4](https://doi.org/10.1007/s00208-008-0209-4)

<a id="ref-bugeaud2012"></a>
9. Yann Bugeaud. *Distribution Modulo One and Diophantine Approximation*. Volume 193 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2012. [doi:10.1017/CBO9781139017732](https://doi.org/10.1017/CBO9781139017732)

<a id="ref-chudnovsky1982"></a>
10. G. V. Chudnovsky. Hermite–Padé approximations to exponential functions and elementary estimates of the measure of irrationality of $\pi$. In *The Riemann Problem, Complete Integrability and Arithmetic Applications*, volume 925 of *Lecture Notes in Math.*, pages 299–322. Springer, Berlin–Heidelberg, 1982. [doi:10.1007/BFb0093516](https://doi.org/10.1007/BFb0093516)

<a id="ref-erdos-mahler1939"></a>
11. P. Erdős and K. Mahler. Some arithmetical properties of the convergents of a continued fraction. *J. London Math. Soc.*, s1-14(1):12–18, 1939. [doi:10.1112/jlms/s1-14.1.12](https://doi.org/10.1112/jlms/s1-14.1.12)

<a id="ref-fischler-rivoal2018"></a>
12. Stéphane Fischler and Tanguy Rivoal. Rational approximation to values of $G$-functions, and their expansions in integer bases. *Manuscripta Math.*, 155:579–595, 2018. [doi:10.1007/s00229-017-0933-8](https://doi.org/10.1007/s00229-017-0933-8)

<a id="ref-hata1993"></a>
13. Masayoshi Hata. Rational approximations to $\pi$ and some other numbers. *Acta Arith.*, 63(4):335–349, 1993. [doi:10.4064/aa-63-4-335-349](https://doi.org/10.4064/aa-63-4-335-349)

<a id="ref-khinchin1964"></a>
14. A. Ya. Khinchin. *Continued Fractions*. University of Chicago Press, Chicago, 1964.

<a id="ref-laurent1991"></a>
15. Michel Laurent. Sur quelques résultats récents de transcendance. *Astérisque*, 198–200:209–230, 1991.

<a id="ref-laurent2000"></a>
16. Michel Laurent. Interpolation determinants of exponential polynomials. *Publ. Math. Debrecen*, 56(3–4):457–473, 2000. [doi:10.5486/PMD.2000.2310](https://doi.org/10.5486/PMD.2000.2310)

<a id="ref-mahler1953"></a>
17. Kurt Mahler. On the approximation of $\pi$. *Nederl. Akad. Wetensch. Proc. Ser. A*, 56:30–42, 1953. Also published as Indag. Math. 15 (1953), 30–42.

<a id="ref-mignotte1974"></a>
18. Maurice Mignotte. Approximations rationnelles de $\pi$ et quelques autres nombres. *Bull. Soc. Math. France Mém.*, 37:121–132, 1974. [doi:10.24033/msmf.139](https://doi.org/10.24033/msmf.139)

<a id="ref-openai2026"></a>
19. OpenAI. The irrationality exponent of $\pi$ is $2$. Preprint, September 24, 2026, GitHub revision `3344da59991ed94f9ba711217b29c1d760badfa6`. [Link](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf)

<a id="ref-ridout1957"></a>
20. D. Ridout. Rational approximations to algebraic numbers. *Mathematika*, 4(2):125–131, 1957. [doi:10.1112/S0025579300001182](https://doi.org/10.1112/S0025579300001182)

<a id="ref-ridout1958"></a>
21. D. Ridout. The $p$-adic generalization of the Thue–Siegel–Roth theorem. *Mathematika*, 5(1):40–48, 1958. [doi:10.1112/S0025579300001339](https://doi.org/10.1112/S0025579300001339)

<a id="ref-rivoal2008"></a>
22. Tanguy Rivoal. On the bits counting function of real numbers. *J. Aust. Math. Soc.*, 85(1):95–111, 2008. [doi:10.1017/S1446788708000591](https://doi.org/10.1017/S1446788708000591)

<a id="ref-roth1955"></a>
23. K. F. Roth. Rational approximations to algebraic numbers. *Mathematika*, 2(1):1–20, 1955. Corrigendum, ibid. 2 (1955), 168. [doi:10.1112/S0025579300000644](https://doi.org/10.1112/S0025579300000644)

<a id="ref-salikhov2008"></a>
24. V. Kh. Salikhov. On the irrationality measure of $\pi$. *Russian Math. Surveys*, 63(3):570–572, 2008. [doi:10.1070/RM2008v063n03ABEH004543](https://doi.org/10.1070/RM2008v063n03ABEH004543)

<a id="ref-salikhov2010"></a>
25. V. Kh. Salikhov. On the measure of irrationality of the number $\pi$. *Math. Notes*, 88(4):563–573, 2010. [doi:10.1134/S0001434610090294](https://doi.org/10.1134/S0001434610090294)

<a id="ref-waldschmidt2004"></a>
26. Michel Waldschmidt. Open Diophantine problems. *Mosc. Math. J.*, 4(1):245–305, 2004.

<a id="ref-zeilberger-zudilin2020"></a>
27. Doron Zeilberger and Wadim Zudilin. The irrationality measure of $\pi$ is at most $7.103205334137…$. *Mosc. J. Comb. Number Theory*, 9(4):407–419, 2020. [doi:10.2140/moscow.2020.9.407](https://doi.org/10.2140/moscow.2020.9.407)
