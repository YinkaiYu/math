# Polynomial Weyl sums up to degree $o(\sqrt{\log B})$

**Yin-Kai Yu**  
*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026

[PDF Edition](main.pdf) · [Online HTML Reader](https://www.yykspace.com/math/papers/04-uniform-vinogradov-multibase/) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)

---

## Abstract

How far can polynomial Weyl sums $B^{-1}\sum_{t=1}^{B} e(\alpha P(t))$ be bounded uniformly in the degree $d = \deg P$ when $\alpha$ is a fixed irrational of finite irrationality type $\tau$, and what does such uniformity imply for the base $b$ expansions of $\alpha$ as the base varies across $2 \le b \le B$? Classical single-coefficient uniform bounds break down at $d^3\log(2d) = o(\log B)$, and even an ideal diagonal factorial prefactor caps single-coefficient shift-box arguments at $d^2\log(2d) = o(\log B)$. By exploiting simultaneous Diophantine separation across a positive proportion of high integer Taylor coefficients $G_j(t) = P^{(j)}(t)/j!$ inside an all-degree uniform Vinogradov mean-value theorem, we prove a degree-independent prefactor bound

$$
\frac{1}{B}\left|\sum_{t=1}^{B} e\bigl(\alpha P(t)\bigr)\right| \le C \exp\!\left(-c_\tau \frac{\log B}{d^2}\right)
$$

valid for all $B \ge 2$ and all $P \in \mathbb{Z}[X]$ of degree $1 \le d \le \log B$ and nonconstant height at most $B^{1/(32\lceil\tau\rceil)}$, with an explicit constant $c_\tau > 0$ depending only on $\lceil\tau\rceil$ and $C = C(\alpha, \tau)$ independent of $B$, $d$, and $P$. For $\pi$, Zeilberger and Zudilin's irrationality measure $\mu(\pi) < 7.11$ yields $c = 2^{-30}$ and height exponent $1/10000$ without appealing to $\mu(\pi) = 2$.

Applying this uniform Weyl bound to polynomial combinations of powers $b^n$ yields quantitative discrepancy, fluctuation, and word-frequency laws for base $b$ expansions of $\alpha$ across varying integer bases $b \in \{2, \dots, B\}$. First, the interval discrepancy $D_N(b;\alpha)$ converges to $0$ in $L^1$ and in probability throughout $N = o(\sqrt{\log B})$. Second, in the window $N^2 \log(2N) = o(\log B)$, every normalized Weyl sum $\sqrt{N}\, W_{b,h}(\alpha; N)$ ($h \ne 0$) obeys a complex Gaussian central limit theorem with mixed moments converging to $\delta_{u,v} u!$, while $r \le 4$ joint box discrepancy and dyadic fourth-moment chaining establish the sharp expected discrepancy $\mathbb{E}_b[D_N(b;\alpha)] \le 100/\sqrt{N}$, matched from below by Koksma's inequality. Third, the same window exhibits a two-resolution word-frequency dichotomy: the first $N$ base $b$ digits are pairwise distinct outside a superpolynomially small $O_A(N^{-A})$ fraction of bases (yielding exact fine word-law total-variation distance $1 - (N - k + 1)/b^k$), while for every fixed coarse bin count $a \ge 2$ and $\gamma \in (0, 1/2)$, rescaled $a$-ary bin words concentrate simultaneously at $a^{-k}(1 + o(1))$ across all lengths $1 \le k \le \lfloor(\frac{1}{2} - \gamma)\log N / \log\log(N + 3)\rfloor$.

**2020 Mathematics Subject Classification.** Primary 11L15; Secondary 11K06, 11K16, 11K38, 11J82, 11A63.  
**Keywords.** Vinogradov mean value theorem, polynomial Weyl sums, irrationality measure, multi-base equidistribution, discrepancy, Erdős–Turán–Koksma inequality, normal numbers.

---

<a id="sec-1"></a>
## 1. Introduction

Establishing Borel normality [[8](#ref-borel1909)] of classical constants such as $\pi$, $\log 2$, or $\sqrt{2}$ in a single fixed integer base $b \ge 2$ remains wide open [[11](#ref-bugeaud2012), [2](#ref-bailey-crandall2001), [3](#ref-bailey-crandall2002)]. Recent Diophantine advances for $\pi$ establish the exact irrationality exponent $\mu(\pi) = 2$ [[31](#ref-openai2026)], the base $b$ irrationality exponent $\mu_b(\pi) = 1$ [[46](#ref-yu2026-baseb)], and the full two-sided Ridout inequality [[47](#ref-yu2026-ridout)], ruling out ultimate periodicity and extreme digit repetitions in every fixed base while also exposing a changing-base Cantor barrier before asymptotic normality. Here we ask an orthogonal question that shifts the averaging variable from the real point $x$ to the base $b$: for a *fixed* constant $\alpha$ (such as $\pi$) of finite irrationality type, how uniformly are the first $N$ base $b$ digits of $\alpha$ distributed as the integer base $b$ varies over $\{2, \dots, B\}$?

By Weyl's equidistribution criterion [[42](#ref-weyl1916)], controlling the base $b$ orbit $\{b^n\alpha\}_{0 \le n < N}$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ averaged over $b \in \{2, \dots, B\}$ begins by expanding the second moment of its trigonometric average $W_{b,h}(\alpha; N) := N^{-1}\sum_{n=0}^{N-1} e(h b^n \alpha)$ ($e(\theta) := e^{2\pi\mathrm{i}\theta}$):

$$
\mathbb{E}_b\bigl[|W_{b,h}(\alpha; N)|^2\bigr] = \frac{1}{N} + \frac{1}{N^2}\sum_{0 \le n \ne n' < N} \mathbb{E}_b\!\left[e\bigl(\alpha h(b^n - b^{n'})\bigr)\right].
$$

Each off-diagonal term is a polynomial exponential sum $B^{-1}\sum_{t=1}^{B} e(\alpha P(t))$ for $P(X) = h(X^n - X^{n'})$ (and higher moments or $k$-dimensional averages yield sparse sums $P(X) = \sum_{j=1}^{r} h_j X^{e_j}$) whose degree $d = \deg P$ grows up to $N$ simultaneously with $B$. To push the orbit length $N$ as far as possible relative to $B$, the mean-value bound must be *uniform in the degree* $d$ with explicit dependence on $d$, and the cancellation must overcome the superexponential congruencing prefactor even when $d$ grows like $\sqrt{\log B}$.

Classical polynomial Weyl bounds for arbitrary real phases $\sum_{j=1}^{d}\beta_j t^j$ [[40](#ref-vinogradov1954), [36](#ref-stechkin1975), [5](#ref-baker1986), [17](#ref-ford2002)] use rational approximation to a single coefficient $\beta_j$. In that single-coefficient framework, classical uniform congruencing takes $s \asymp d^2\log(2d)$ with prefactor $\exp(C d^3\log(2d))$, confining nontrivial cancellation to $d^3\log(2d) = o(\log B)$. Even under an ideal single-coefficient shift-box argument at the critical moment $s = D := d(d + 1)/2$, counting permutations of injective $D$-tuples gives $J_{D, d}(M) \ge D!\, M(M - 1)\cdots(M - D + 1)$, forcing any bound $J_{D, d}(M) \le C(D, d) M^D$ to satisfy $C(D, d) \ge D!$ and hence $(C(D, d))^{1/(2D)} \ge (D!)^{1/(2D)} \asymp d$. Paired with a single-coefficient minor-arc factor $(q^{-1} + B^{-1} + q B^{-j})^{1/(2D)} \ge B^{-1/(2D)}$, the product $d\exp(-\log B / (d(d + 1)))$ decays only in the window $d^2\log(2d) = o(\log B)$. Meanwhile, the landmark resolutions of the Main Conjecture in Vinogradov's mean value theorem by Wooley [[43](#ref-wooley2012), [18](#ref-ford-wooley2014), [44](#ref-wooley2016), [45](#ref-wooley2019)] and Bourgain, Demeter, and Guth [[10](#ref-bourgain-demeter-guth2016)] (see also Parsell, Prendiville, and Wooley [[32](#ref-parsell-prendiville-wooley2013)] and Bourgain's Weyl-sum deduction [[9](#ref-bourgain2017), Theorem 5]) deliver the sharp $B^\varepsilon$ exponent for every *fixed* degree $d$, leaving the degree dependence of the implicit constant uncontrolled as $d \to \infty$.

Our key observation is that for the structured family $\alpha P(t)$ with $P \in \mathbb{Z}[X]$ and a single fixed irrational $\alpha$, *every* translated Taylor coefficient $\alpha G_j(t)$ ($G_j(t) = P^{(j)}(t)/j! \in \mathbb{Z}$) is an integer multiple of the same constant $\alpha$. Across a positive proportion of high indices $j \ge (1 - K_\tau^{-1})d$, the integer height $|G_j(t)|$ stays small relative to $M^j$ ($M = \lfloor B^{1/4}\rfloor$), so a finite irrationality type forces *simultaneous* Diophantine separation $q_j \ge M^{d/(2\lceil\tau\rceil)}$ in at least $d/K_\tau$ distinct coordinates of Vinogradov's bilinear product. Multiplying those at least $d/K_\tau$ coordinate savings produces a *quadratic-in-degree* saving $M^{-d^2/(2\lceil\tau\rceil K_\tau)}$. Taking the $2s^2$-th root at $s = (R+12)d^2$ absorbs both the uniform congruencing prefactor $(2d)^{O(R^2 d^3)}$ (since $\frac{d^3\log(2d)}{d^4} \to 0$) and the residual exponent $2 d^2 e^{-R}$, producing a *degree-independent* prefactor $C = C(\alpha, \tau)$ (improving to the numerical constant $34$ for $d \ge 2$ beyond a threshold $B_0(\alpha, \tau)$) and exponential decay $\exp(-c_\tau \log B / d^2)$ valid throughout $1 \le d \le \log B$.

<a id="sec-1-1"></a>
### 1.1. Main theorems

For $x \in \mathbb{R}$, write $\{x\} = x - \lfloor x\rfloor \in [0, 1)$ for its fractional part and $\|x\| := \min(\{x\}, 1 - \{x\}) \in [0, 1/2]$ for its distance to the nearest integer. Call a real number $\alpha$ of *finite irrationality type* $\tau \ge 2$ if there exists $\kappa > 0$ such that

<a id="eq-1-1"></a>
$$
\left|\alpha - \frac{p}{q}\right| \ge \kappa\, q^{-\tau} \qquad \text{for all integers } q \ge 1 \text{ and } p \in \mathbb{Z}. \tag{1.1}
$$

Equivalently, $\|q\alpha\| \ge \kappa\, q^{-(\tau - 1)}$ for all $q \ge 1$. For any $\tau \ge 2$, define the explicit positive constants

<a id="eq-1-2"></a>
$$
T := \lceil\tau\rceil, \quad K_\tau := \max(1024,\, 64 T), \quad R_\tau := \lfloor\log_2(8 T K_\tau)\rfloor + 1, \quad c_\tau := \frac{1}{40\, T K_\tau (R_\tau + 12)^2}. \tag{1.2}
$$

Our first main theorem gives a uniform-in-degree polynomial Weyl sum bound with a degree-independent prefactor for every real number of finite irrationality type.

<a id="theorem-1-1"></a>
> **Theorem 1.1 (Uniform-in-degree polynomial Weyl sum bound).** Let $\alpha \in \mathbb{R}$ satisfy [(1.1)](#eq-1-1) with finite irrationality type $\tau \ge 2$, and define $c_\tau > 0$ by [(1.2)](#eq-1-2). There exists a constant $C = C(\alpha, \tau) > 0$, independent of $B$, $d$, and $P$, such that for every integer $B \ge 2$ and every polynomial $P(X) = \sum_{i=0}^{d} P_i X^i \in \mathbb{Z}[X]$ of degree $d = \deg P$ satisfying $1 \le d \le \log B$ and nonconstant coefficient height $\max_{1 \le i \le d} |P_i| \le B^{1/(32\lceil\tau\rceil)}$,
>
> <a id="eq-1-3"></a>
> $$
> \frac{1}{B}\left|\sum_{t=1}^{B} e\bigl(\alpha P(t)\bigr)\right| \le C \exp\!\left(-c_\tau \frac{\log B}{d^2}\right). \tag{1.3}
> $$
>
> In particular, whenever $\alpha$ has irrationality type $\tau = 711/100$—as holds for $\alpha = \pi$ by Zeilberger and Zudilin [[48](#ref-zeilberger-zudilin2020)] ($\mu(\pi) \le 7.103205334137\dots < 7.11$)—we have $T = 8$, $K_\tau = 1024$, $R_\tau = 17$, and $c_{711/100} \ge 2^{-30}$, so there exists $C > 0$ such that for all $B \ge 2$ and all $P \in \mathbb{Z}[X]$ of degree $1 \le d \le \log B$ and $\max_{1 \le i \le d} |P_i| \le B^{1/10000}$,
>
> <a id="eq-1-4"></a>
> $$
> \frac{1}{B}\left|\sum_{t=1}^{B} e\bigl(\alpha P(t)\bigr)\right| \le C \exp\!\left(-2^{-30}\frac{\log B}{d^2}\right). \tag{1.4}
> $$

Notice that Theorem [1.1](#theorem-1-1) depends solely on finiteness of the irrationality measure: because strict inequality $\mu(\alpha) < \tau$ forces $|\alpha - p/q| \ge q^{-\tau}$ for all $q \ge Q_0$ and all $p \in \mathbb{Z}$, irrationality of $\alpha$ leaves a positive minimum $\kappa := \min\bigl(1,\, \min_{1 \le q < Q_0,\, p \in \mathbb{Z}} q^\tau |\alpha - p/q|\bigr) > 0$ establishing [(1.1)](#eq-1-1). For $\pi$, Mahler's $\mu(\pi) \le 42$ [[29](#ref-mahler1953)], Salikhov's $\mu(\pi) < 7.6064$ [[35](#ref-salikhov2008)], Zeilberger and Zudilin's $\mu(\pi) < 7.103206$ [[48](#ref-zeilberger-zudilin2020)], and OpenAI's $\mu(\pi) = 2$ [[31](#ref-openai2026)] all trigger [(1.3)](#eq-1-3). The same theorem applies unconditionally to every real algebraic irrational [[11](#ref-bugeaud2012)] and, via separate finite-type inputs, to logarithms $\log r$ of positive rationals $r \ne 1$ [[4](#ref-baker1966), [28](#ref-liu-jiang-zhang2026)].

To state the multi-base equidistribution consequences cleanly, for integers $B \ge 2$, $b \ge 2$, $N \ge 1$, and $h \in \mathbb{Z}$, let

$$
\mathbb{E}_b[f] := \frac{1}{B - 1}\sum_{b=2}^{B} f(b), \qquad \mathbb{P}_b(E) := \frac{1}{B - 1}\#\bigl\{b \in \{2, \dots, B\} : E(b)\bigr\},
$$

$$
W_{b,h}(\alpha; N) := \frac{1}{N}\sum_{n=0}^{N-1} e(h b^n \alpha),
$$

$$
D_N(b; \alpha) := \sup_{0 \le u \le v \le 1}\left|\frac{1}{N}\#\bigl\{0 \le n < N : \{b^n\alpha\} \in [u, v)\bigr\} - (v - u)\right|.
$$

Our second main theorem describes the full discrepancy and fluctuation profile of $\{b^n\alpha\}_{0 \le n < N}$ over $b \in \{2, \dots, B\}$.

<a id="theorem-1-2"></a>
> **Theorem 1.2 (Multi-base discrepancy, Gaussian CLT, and sharp $O(N^{-1/2})$ scale).** Let $\alpha \in \mathbb{R}$ have finite irrationality type $\tau \ge 2$, and let $(N_t)_{t \ge 1}$ and $(B_t)_{t \ge 1}$ be sequences of positive integers with $N_t \to \infty$ and $B_t \to \infty$.
>
> 1. **Equidistribution in $L^1$ and probability for $N = o(\sqrt{\log B})$.** Whenever $N_t^2 / \log B_t \to 0$,
>   <a id="eq-1-5"></a>
>   $$
>   \lim_{t \to \infty} \mathbb{E}_b\bigl[D_{N_t}(b; \alpha)\bigr] = 0, \tag{1.5}
>   $$
>   and for every $\varepsilon > 0$, $\lim_{t \to \infty} \mathbb{P}_b\bigl(D_{N_t}(b; \alpha) \ge \varepsilon\bigr) = 0$.
>
> 2. **Complex Gaussian central limit theorem.** Whenever $N_t^2 \log(2 N_t) / \log B_t \to 0$, for every nonzero integer $h \in \mathbb{Z} \setminus \{0\}$ and all integers $u, v \ge 0$,
>   <a id="eq-1-6"></a>
>   $$
>   \lim_{t \to \infty} \mathbb{E}_b\!\left[\bigl(\sqrt{N_t}\, W_{b,h}(\alpha; N_t)\bigr)^u \overline{\bigl(\sqrt{N_t}\, W_{b,h}(\alpha; N_t)\bigr)^v}\right] = \begin{cases} u!, & u = v, \\ 0, & u \ne v. \end{cases} \tag{1.6}
>   $$
>   Consequently, as $t \to \infty$, the law of $\sqrt{N_t}\, W_{b,h}(\alpha; N_t)$ under $b \sim \mathrm{Unif}\{2, \dots, B_t\}$ converges in distribution to the standard circularly symmetric complex Gaussian $\pi^{-1} e^{-|z|^2}\, d^2z$ on $\mathbb{C}$.
>
> 3. **Sharp $O(N^{-1/2})$ expected discrepancy.** Whenever $N_t^2 \log(2 N_t) / \log B_t \to 0$, for all sufficiently large $t$,
>   <a id="eq-1-7"></a>
>   $$
>   \mathbb{E}_b\bigl[D_{N_t}(b; \alpha)\bigr] \le \frac{100}{\sqrt{N_t}}. \tag{1.7}
>   $$
>   This order $N_t^{-1/2}$ is sharp up to constants: Koksma's inequality $|W_{b,1}(\alpha; N)| \le 2\pi D_N(b; \alpha)$ and [(1.6)](#eq-1-6) yield
>   $$
>   \liminf_{t \to \infty} \sqrt{N_t}\, \mathbb{E}_b\bigl[D_{N_t}(b; \alpha)\bigr] \ge \frac{1}{2\pi}\int_{\mathbb{C}} |z|\, \pi^{-1} e^{-|z|^2}\, d^2z = \frac{1}{4\sqrt{\pi}}.
>   $$

Passing from fractional orbits $\{b^n\alpha\}$ to base $b$ digits $d_{n+1}(b; \alpha) := \lfloor b\{b^n\alpha\}\rfloor \in \{0, \dots, b - 1\}$ reveals a striking two-resolution phenomenon when $b$ is typically astronomical compared to $N$. At the fine resolution of the full alphabet $\{0, \dots, b - 1\}$, an orbit of length $N \ll \sqrt{\log B}$ samples far fewer symbols than the alphabet size $b$; at the coarse resolution obtained by partitioning $\{0, \dots, b - 1\}$ into $a$ equal bins via $\tilde{d}_{n+1}(b; \alpha) := \lfloor a\, d_{n+1}(b; \alpha) / b\rfloor \in \{0, \dots, a - 1\}$, all short words occur with asymptotic frequency $a^{-k}$. Write

$$
\widehat{\mu}_{b,N,k}(w) := \frac{1}{N - k + 1}\#\bigl\{0 \le n < N - k + 1 : (d_{n+1}, \dots, d_{n+k}) = w\bigr\}
$$

for the empirical length $k$ word law on $\{0, \dots, b - 1\}^k$ and

$$
\widehat{\nu}_{b,N,a,k}(w) := \frac{1}{N - k + 1}\#\bigl\{0 \le n < N - k + 1 : (\tilde{d}_{n+1}, \dots, \tilde{d}_{n+k}) = w\bigr\}
$$

for the overlapping coarse-bin word frequency on $\{0, \dots, a - 1\}^k$.

<a id="theorem-1-3"></a>
> **Theorem 1.3 (Two-resolution simultaneous word-frequency laws).** Let $\alpha \in \mathbb{R}$ have finite irrationality type $\tau \ge 2$, and let $(N_t)_{t \ge 1}$ and $(B_t)_{t \ge 1}$ be sequences of positive integers with $N_t \to \infty$, $B_t \to \infty$, and $N_t^2 \log(2 N_t) / \log B_t \to 0$.
>
> 1. **Fine-alphabet pairwise distinctness and exact TV distance.** For every integer $A \ge 0$, for all sufficiently large $t$,
>   <a id="eq-1-8"></a>
>   $$
>   \mathbb{P}_b\bigl(d_1(b; \alpha), \dots, d_{N_t}(b; \alpha) \text{ are not pairwise distinct}\bigr) \le N_t^{-A}. \tag{1.8}
>   $$
>   Moreover, on every base $b \ge 2$ whose first $N$ digits $d_1(b;\alpha), \dots, d_N(b;\alpha)$ are pairwise distinct, for every word length $1 \le k \le N$ all $m = N - k + 1$ overlapping length $k$ words are pairwise distinct and the total-variation distance to the uniform law on $\{0, \dots, b - 1\}^k$ is exact:
>   <a id="eq-1-9"></a>
>   $$
>   \frac{1}{2}\sum_{w \in \{0, \dots, b-1\}^k} \left|\widehat{\mu}_{b,N,k}(w) - \frac{1}{b^k}\right| = 1 - \frac{N - k + 1}{b^k}. \tag{1.9}
>   $$
>
> 2. **Simultaneous coarse-bin word normality.** Fix an integer bin count $a \ge 2$, a margin $\gamma \in (0, 1/2)$, and a relative tolerance $\delta > 0$. Setting the sufficient length cutoff
>   <a id="eq-1-10"></a>
>   $$
>   K_t := \left\lfloor\left(\frac{1}{2} - \gamma\right)\frac{\log N_t}{\log\log(N_t + 3)}\right\rfloor \tag{1.10}
>   $$
>   furnished by Lemma [6.2](#lemma-6-2), we have
>   <a id="eq-1-11"></a>
>   $$
>   \lim_{t \to \infty} \mathbb{P}_b\!\left(\exists\, k \in \{1, \dots, K_t\},\; \exists\, w \in \{0, \dots, a - 1\}^k : \left|\frac{\widehat{\nu}_{b,N_t,a,k}(w)}{a^{-k}} - 1\right| > \delta\right) = 0. \tag{1.11}
>   $$

Table [1](#tab-1) places Theorem [1.1](#theorem-1-1) alongside classical uniform and fixed-degree polynomial Weyl sum estimates, and Figure [1](#fig-1) illustrates both the widened degree window and the multi-Taylor bilinear mechanism.

<a id="tab-1"></a>

**Table 1.** Comparison of polynomial Weyl sum regimes for $B^{-1}\sum_{t=1}^{B} e(f(t))$ ($d = \deg f$) under comparable Diophantine hypotheses.

| Method / Regime | Coefficient / Diophantine Hypothesis | Degree Window | Prefactor & Saving |
| --- | --- | --- | --- |
| Classical uniform [[40](#ref-vinogradov1954), [36](#ref-stechkin1975), [5](#ref-baker1986), [17](#ref-ford2002)] | General $f \in \mathbb{R}[X]$, single coeff. $\lvert q\beta_j - a\rvert \le q^{-1}$, $q \in [B, B^{j-1}]$ | $d^3\log(2d) = o(\log B)$ | $\exp\bigl(-c\frac{\log B}{d^2\log(2d)}\bigr)$ |
| Ideal single-coeff. shift-box | General $f \in \mathbb{R}[X]$, single coeff. $q \in [B, B^{j-1}]$ at $s = D$ | $d^2\log(2d) = o(\log B)$ | $\asymp d\, B^{-1/(d(d+1))}$ (from $J_{D,d} \ge D!\, M^D$) |
| Fixed-degree Main Conj. [[9](#ref-bourgain2017), [10](#ref-bourgain-demeter-guth2016), [45](#ref-wooley2019)] | General $f \in \mathbb{R}[X]$, fixed $d \ge 3$, $\lvert q\beta_j - a\rvert \le q^{-1}$ ($2 \le j \le d$) | Fixed $d$ only | $C(d, \varepsilon) B^{\varepsilon}(q^{-1} + B^{-1} + q B^{-j})^{1/(d(d-1))}$ |
| **Theorem [1.1](#theorem-1-1) (this paper)** | $\alpha P(X)$, $P \in \mathbb{Z}[X]$, finite type $\tau$, height $\le B^{1/(32\lceil\tau\rceil)}$ | **$d = o(\sqrt{\log B})$** ($1 \le d \le \log B$) | **$C(\alpha,\tau)\exp(-c_\tau \frac{\log B}{d^2})$** |

<a id="fig-1"></a>

<p align="center">
  <img src="figures/vmvt-degree-regimes.svg" alt="Figure 1: Exact boundary curves and simultaneous high-Taylor bilinear saving" width="760">
</p>

**Figure 1.** Left: exact inverse boundary curves $\log B = d^2$, $\log B = d^2\log(2d)$, and $\log B = d^3\log(2d)$ on the matched scale $\log B \in [0, 5000]$, $d \in [0, 75]$, comparing classical single-coefficient congruencing, the ideal single-coefficient shift-box ceiling, and Theorem [1.1](#theorem-1-1). Right: simultaneous Diophantine separation across at least $d/K_\tau$ high Taylor coordinates of $\alpha P(t + uv)$ produces quadratic-in-*d* saving $M^{-d^2/(2TK_\tau)}$ that absorbs both the VMVT residual exponent and the congruencing prefactor.

<a id="sec-1-2"></a>
### 1.2. Background and related work

The bilinear $t \mapsto t + uv$ translation-averaging method and mean-value congruencing originate with Vinogradov [[40](#ref-vinogradov1954)] and were independently refined by Korobov [[26](#ref-korobov1958)] and Vinogradov [[41](#ref-vinogradov1958)] for the zero-free region of the Riemann zeta function, where multiple derivatives of the analytic phase $-\frac{\tau}{2\pi}\log(t + z)$ decay smoothly across a block of indices. Uniform-in-degree mean-value estimates were sharpened by Stechkin [[36](#ref-stechkin1975)] and Ford [[17](#ref-ford2002)] (see also Tao's exposition [[38](#ref-tao2015)] and Baker's monograph [[5](#ref-baker1986)]). More recently, Kerr, Mérai, and Shparlinski [[23](#ref-kerr-merai-shparlinski2022), Lemmas 2.4–2.5] combined Ford's explicit mean-value theorem [[17](#ref-ford2002), Theorem 3] with a weighted Korobov double-sum inequality using a product over rational approximants to all $d$ coefficients, applying it to multiplicative-order phases for digits of Mersenne numbers. Section [3](#sec-3) gives a direct quantitative comparison showing what follows from inserting our high-Taylor separation (Proposition [2.4](#proposition-2-4)) into Ford's Theorem 3 and Kerr–Mérai–Shparlinski's Lemma 2.5, separating the new finite-type arithmetic input from our all-degree ($d \ge 2$) elementary congruencing estimate (Theorem [3.4](#theorem-3-4), which removes the $d \ge 1000$ cutoff and upper moment ceiling of [[17](#ref-ford2002), Theorem 3]) and our varying-base statistical applications. While efficient congruencing [[43](#ref-wooley2012), [18](#ref-ford-wooley2014), [44](#ref-wooley2016), [45](#ref-wooley2019), [32](#ref-parsell-prendiville-wooley2013)] and $\ell^2$-decoupling [[10](#ref-bourgain-demeter-guth2016), [9](#ref-bourgain2017)] resolved the Main Conjecture for every fixed degree $d$, uniform-in-degree bounds with explicit prefactors still rely on elementary $p$-adic congruencing powered by Chebyshev-type prime counting [[12](#ref-chebyshev1852), [34](#ref-rosser-schoenfeld1962)] and Dirichlet's approximation theorem [[13](#ref-dirichlet1842)].

On the discrepancy and normality side, Erdős and Turán [[14](#ref-erdos-turan1948)] and Koksma and Szüsz [[25](#ref-koksma1950), [37](#ref-szusz1952)] (cf. Kuipers and Niederreiter [[27](#ref-kuipers-niederreiter1974)]) linked empirical discrepancy to trigonometric exponential sums, with extremal Beurling–Selberg constants developed by Vaaler [[39](#ref-vaaler1985)] and Montgomery [[30](#ref-montgomery1994)], and the converse variation inequality established by Koksma [[24](#ref-koksma1942)]. Our elementary discrepancy proof in Section [4](#sec-4) instead builds directly on Fejér's kernel [[15](#ref-fejer1904), [16](#ref-fejer1916)] and Jackson's quartic kernel [[21](#ref-jackson1911), [22](#ref-jackson1912)] via a one-dimensional iterated-integral bootstrap.

Classical metric discrepancy and limit theorems for $\{b^n x\}$—including Philipp's central limit theorem and law of the iterated logarithm [[33](#ref-philipp1975)], Fukuyama's sharp LIL constants [[19](#ref-fukuyama2008)], and Harman's metric number theory [[20](#ref-harman1998)]—average over the real number $x \in [0, 1]$ at a fixed base $b$. Explicit low-discrepancy constructions such as Becher, Heiber, and Slaman [[6](#ref-becher-heiber-slaman2015)] (showing that finite irrationality measure is unnecessary for absolute normality) and Aistleitner, Becher, Scheerer, and Slaman [[1](#ref-aistleitner-becher-scheerer-slaman2017)] (constructing an absolutely normal number with $D_N(b; x) = O(N^{-1/2})$ in every fixed base) engineer bespoke numbers $x$. By contrast, Theorems [1.2](#theorem-1-2) and [1.3](#theorem-1-3) fix an arbitrary constant $\alpha$ of finite irrationality type—including $\pi$ via [[48](#ref-zeilberger-zudilin2020)]—and average over varying integer bases $2 \le b \le B$, obtaining the Gaussian CLT via Carleman's method of moments [[7](#ref-billingsley1995)], sharp $O(N^{-1/2})$ expected discrepancy via dyadic fourth-moment chaining, and the two-resolution word-frequency laws.

<a id="sec-1-3"></a>
### 1.3. AI Disclosure

The author discloses that artificial intelligence systems assisted in developing the companion formalization and preparing this manuscript. Specifically, Google Gemini (Neon) and OpenAI's GPT-6.2 Astra assisted in structuring the uniform congruencing and multi-base discrepancy arguments, drafting the Lean 4.36.0 proofs, and preparing and cross-checking the LaTeX exposition and bibliography. Yin-Kai Yu formulated the research problem, directed the automated verification workflow, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work.

<a id="sec-2"></a>
## 2. Chebyshev Prime Supply and High-Taylor Separation

This section collects the two elementary arithmetic inputs behind Theorem [1.1](#theorem-1-1): an explicit Chebyshev prime supply inside quadratic-ratio intervals $(Y, 4Y]$ for Vinogradov congruencing, and simultaneous Dirichlet separation for high integer Taylor coefficients $G_j(t)$ of $\alpha P(t)$.

<a id="sec-2-1"></a>
### 2.1. Elementary Chebyshev prime supply in $(Y, 4Y]$

Let $\pi(Y, 4Y] := \#\{p \text{ prime} : Y < p \le 4Y\}$ and let $\operatorname{prim}(n) := \prod_{p \le n,\, p\text{ prime}} p$ denote the primorial. Following Chebyshev [[12](#ref-chebyshev1852)] and Erdős's central-binomial method, we bound $\pi(Y, 4Y]$ from below with completely explicit thresholds.

<a id="lemma-2-1"></a>
> **Lemma 2.1 (Primorial upper bound and Chebyshev prime supply).** 1. For every integer $n \ge 0$, $\operatorname{prim}(n) \le 4^n$.
>
> 2. For every integer $Y \ge 4$,
>   <a id="eq-2-1"></a>
>   $$
>   4^Y \le (4Y)^{\lfloor\sqrt{4Y}\rfloor + 2 + \pi(Y, 4Y]}. \tag{2.1}
>   $$
>
> 3. For every integer $Y \ge 4096$, both $\lfloor\sqrt{Y}\rfloor \le \pi(Y, 4Y]$ and $\frac{Y}{2\log(4Y)} \le \pi(Y, 4Y]$ hold. In particular, whenever $d \ge 2$ and $Y \ge \max(4096, d^6)$, the interval $(Y, 4Y]$ contains at least $d^3$ primes.

*Proof.* For (1), strong induction on $n$ handles $n \le 2$ directly. If $n = 2k + 1$ ($k \ge 1$), every prime $p \in (k+1, 2k+1]$ divides $\binom{2k+1}{k}$, while $2\binom{2k+1}{k} = \binom{2k+1}{k} + \binom{2k+1}{k+1} \le 2^{2k+1}$ gives $\binom{2k+1}{k} \le 4^k$; hence $\operatorname{prim}(2k+1) \le \operatorname{prim}(k+1)\cdot 4^k \le 4^{k+1} \cdot 4^k = 4^{2k+1}$. If $n = 2k$ ($k \ge 2$), $n$ is composite so $\operatorname{prim}(2k) = \operatorname{prim}(2k-1) \le 4^{2k-1} \le 4^{2k}$.

For (2), among the $4Y + 1$ binomial coefficients $\binom{4Y}{j}$ summing to $2^{4Y} = 4^{2Y}$, the central binomial coefficient $\binom{4Y}{2Y}$ is maximal, so $4^{2Y} \le (4Y + 1)\binom{4Y}{2Y} \le (4Y)^2 \binom{4Y}{2Y}$ for $Y \ge 4$. By Legendre's formula, for every prime $p \le 4Y$ the prime power $p^{v_p(\binom{4Y}{2Y})}$ divides $\binom{4Y}{2Y}$ and satisfies $p^{v_p(\binom{4Y}{2Y})} \le 4Y$ (since each summand $\lfloor 4Y/p^r\rfloor - 2\lfloor 2Y/p^r\rfloor \in \{0, 1\}$ vanishes once $p^r > 4Y$). Moreover, any prime $p > \sqrt{4Y}$ has $p^2 > 4Y$ and hence $v_p(\binom{4Y}{2Y}) \le 1$. Grouping prime factors of $\binom{4Y}{2Y}$ into $p \le \sqrt{4Y}$ (at most $\lfloor\sqrt{4Y}\rfloor$ primes, each contributing $\le 4Y$), primes $\sqrt{4Y} < p \le Y$ (product dividing $\operatorname{prim}(Y) \le 4^Y$ by (1)), and primes $Y < p \le 4Y$ (each contributing $\le 4Y$), we obtain

$$
4^{2Y} \le (4Y)^2 \cdot (4Y)^{\lfloor\sqrt{4Y}\rfloor} \cdot 4^Y \cdot (4Y)^{\pi(Y, 4Y]}.
$$

Dividing both sides by $4^Y$ yields [(2.1)](#eq-2-1).

For (3), taking logarithms in [(2.1)](#eq-2-1) gives $\pi(Y, 4Y] \ge \frac{Y \log 4}{\log(4Y)} - \lfloor\sqrt{4Y}\rfloor - 2$. Since $\log 4 > 1.386$, for $Y \ge 4096$ elementary monotonicity of $u \mapsto u^{-1/4}\log u$ implies $\log(4Y) \le \frac{\log 4}{4}\sqrt{Y}$ and $(\sqrt{4Y} + 2)\log(4Y) \le (\log 4 - \frac{1}{2})Y$. The first inequality yields $\frac{Y\log 4}{\log(4Y)} \ge 4\sqrt{Y} \ge 3\sqrt{Y} + 2 \ge \lfloor\sqrt{4Y}\rfloor + 2 + \lfloor\sqrt{Y}\rfloor$, giving $\pi(Y, 4Y] \ge \lfloor\sqrt{Y}\rfloor$; the second yields $\pi(Y, 4Y] \ge \frac{Y}{2\log(4Y)}$. Finally, if $Y \ge \max(4096, d^6)$, then $\pi(Y, 4Y] \ge \lfloor\sqrt{Y}\rfloor \ge d^3$. $\square$

<a id="sec-2-2"></a>
### 2.2. Finite irrationality type, Dirichlet approximation, and high Taylor shifts

We first record the elementary properties of nearest-integer distance and Dirichlet's approximation theorem [[13](#ref-dirichlet1842)].

<a id="lemma-2-2"></a>
> **Lemma 2.2 (Distance to $\mathbb{Z}$, finite type, and Dirichlet approximation).** 1. For all $x, y \in \mathbb{R}$, $\|x + y\| \le \|x\| + \|y\|$.
>
> 2. If $\alpha \in \mathbb{R}$ has finite irrationality type $\tau \ge 2$ in [(1.1)](#eq-1-1), then there exists $\kappa > 0$ such that $\|q\alpha\| \ge \kappa\, q^{-(\tau - 1)}$ for every integer $q \ge 1$. In particular, $\tau = 711/100$ gives $\|q\alpha\| \ge \kappa\, q^{-7}$ for all $q \ge 1$.
>
> 3. For every $x \in \mathbb{R}$ and integer $Q \ge 1$, there exist integers $1 \le q \le Q$ and $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$ and $|q x - a| \le 1/Q$.

*Proof.* For (1), choose $k, m \in \mathbb{Z}$ with $\|x\| = |x - k|$ and $\|y\| = |y - m|$; then $\|x + y\| \le |(x + y) - (k + m)| \le \|x\| + \|y\|$. For (2), pick $p \in \mathbb{Z}$ with $\|q\alpha\| = |q\alpha - p| = q|\alpha - p/q| \ge \kappa\, q^{1-\tau}$; monotonicity in $\tau$ ($711/100 \le 8$) gives the specialization. For (3), consider the $Q + 1$ fractional parts $\{k x\} \in [0, 1)$ for $0 \le k \le Q$. If some $1 \le k \le Q$ lies in $[1 - 1/Q, 1)$, take $q_0 = k$ and $a_0 = \lfloor k x\rfloor + 1$; otherwise all $Q + 1$ points lie in $\bigcup_{r=0}^{Q-1} [r/Q, (r+1)/Q)$, so two indices $0 \le k_1 < k_2 \le Q$ fall in the same subinterval of length $1/Q$, giving $q_0 = k_2 - k_1 \in [1, Q]$ and $a_0 = \lfloor k_2 x\rfloor - \lfloor k_1 x\rfloor$ with $|q_0 x - a_0| \le 1/Q$. Dividing both $q_0$ and $a_0$ by $g = \gcd(|a_0|, q_0) \ge 1$ preserves $1 \le q \le Q$ and tightens $|q x - a| \le 1/(g Q) \le 1/Q$. $\square$

Now let $P(X) = \sum_{i=0}^{d} P_i X^i \in \mathbb{Z}[X]$ be a polynomial of degree $d = \deg P \ge 1$. Define its $j$-th integer Taylor shift polynomial

<a id="eq-2-2"></a>
$$
G_j(t) := \sum_{i=j}^{d} P_i \binom{i}{j} t^{i-j} \in \mathbb{Z}[t] \qquad (0 \le j \le d), \tag{2.2}
$$

and the set of bad shifts $\mathcal{B}(P, B) := \{t \in \{1, \dots, B\} : \exists\, j \in \{1, \dots, d\},\; G_j(t) = 0\}$. Given a band parameter $K \ge 1$, define the high-index band

$$
\mathcal{H}(d, K) := \bigl\{j \in \{1, \dots, d\} : (K - 1)d \le K j\bigr\}.
$$

<a id="lemma-2-3"></a>
> **Lemma 2.3 (Integer Taylor shifts and height bounds).** Let $P \in \mathbb{Z}[X]$ be nonzero of degree $d \ge 1$, and let $B \ge 1$.
>
> 1. For all $t, z \in \mathbb{Z}$, $P(t + z) = \sum_{j=0}^{d} G_j(t)\, z^j$.
>
> 2. $\#\mathcal{B}(P, B) \le d^2$.
>
> 3. If $\max_{1 \le i \le d} |P_i| \le H$ ($H \ge 0$), then $|G_j(t)| \le H \cdot 4^d \cdot B^{d - j}$ for all $1 \le t \le B$ and $1 \le j \le d$.
>
> 4. For every $K \ge 1$, $d \le K \cdot \#\mathcal{H}(d, K)$.

*Proof.* For (1), expand $(t + z)^i = \sum_{j=0}^{i} \binom{i}{j} t^{i-j} z^j$ and swap the finite double sum over $0 \le j \le i \le d$. For (2), each $G_j(t)$ ($1 \le j \le d$) has leading term $P_d \binom{d}{j} t^{d-j} \ne 0$ and degree $d - j$, hence at most $d - j$ integer roots; summing over $1 \le j \le d$ gives $\#\mathcal{B}(P, B) \le \sum_{j=1}^{d} (d - j) = d(d - 1)/2 \le d^2$. For (3),

$$
|G_j(t)| \le H \sum_{i=j}^{d} \binom{i}{j} B^{i-j} \le H B^{d-j} \sum_{i=0}^{d} 2^i \le H \cdot 4^d \cdot B^{d-j}.
$$

For (4), if $K = 1$, then $(K - 1)d = 0 \le j$ for every $j \in \{1, \dots, d\}$, so $\#\mathcal{H}(d, 1) = d$ and $d \le K\cdot\#\mathcal{H}(d, K)$ holds with equality. Assume now that $K \ge 2$, and set $j_0 := d - \lfloor d/K\rfloor$. Because $K \ge 2$, we have $\lfloor d/K\rfloor < d$, so $j_0 \in [1, d]$. Every integer $j \in [j_0, d]$ satisfies $K j \ge K(d - d/K) = (K - 1)d$, so $\#\mathcal{H}(d, K) \ge d - j_0 + 1 = \lfloor d/K\rfloor + 1 > d/K$, whence $d \le K \cdot \#\mathcal{H}(d, K)$. $\square$

We now prove the core arithmetic input that unlocks the $d = o(\sqrt{\log B})$ regime: for every good shift $t \notin \mathcal{B}(P, B)$, every high Taylor coefficient $\alpha G_j(t)$ simultaneously has a large Dirichlet denominator $q_j \ge M^{d/(2\lceil\tau\rceil)}$.

<a id="proposition-2-4"></a>
> **Proposition 2.4 (Simultaneous high-Taylor Diophantine separation).** Let $\alpha \in \mathbb{R}$ satisfy [(1.1)](#eq-1-1) with $\tau \ge 2$, and let $T = \lceil\tau\rceil$ and $K_\tau = \max(1024, 64 T)$. There exists $B_0 = B_0(\alpha, \tau) \ge 16$ such that for all $B \ge B_0$, setting $M := \lfloor B^{1/4}\rfloor$, for every $P \in \mathbb{Z}[X]$ with $2 \le d = \deg P \le \log B$ and $\max_{1 \le i \le d} |P_i| \le B^{1/(32 T)}$, and every shift $t \in \{1, \dots, B\} \setminus \mathcal{B}(P, B)$:
>
> 1. For every $j \in \mathcal{H}(d, K_\tau)$, there exist integers $1 \le q_j \le M^j$ and $a_j \in \mathbb{Z}$ with $\gcd(|a_j|, q_j) = 1$, $|q_j \alpha G_j(t) - a_j| \le M^{-j}$, and
>   <a id="eq-2-3"></a>
>   $$
>   q_j \ge M^{d / (2 T)}. \tag{2.3}
>   $$
>
> 2. Taking the product over all $j \in \mathcal{H}(d, K_\tau)$ yields the simultaneous quadratic-in-*d* saving
>   <a id="eq-2-4"></a>
>   $$
>   \prod_{j \in \mathcal{H}(d, K_\tau)} \frac{1}{q_j} \le M^{-d^2 / (2 T K_\tau)}. \tag{2.4}
>   $$
>   In particular, at $\tau = 711/100$ ($T = 8$, $K_\tau = 1024$), the exponent equals $d^2 / (2 T K_\tau) = d^2 / 16384$.

*Proof.* By Lemma [2.2](#lemma-2-2)(2) and $\tau \le T$, there exists $\kappa \in (0, 1]$ with $\|v\alpha\| \ge \kappa\, v^{-(T - 1)}$ for all integers $v \ge 1$. Set $B_0 := \max\bigl(2^{128 T + 4},\, \lceil 16 \kappa^{-32}\rceil\bigr) \ge 2^{260}$. For every $B \ge B_0$ and $M = \lfloor B^{1/4}\rfloor$, we have $B^{1/4} \ge 2^{32 T + 1} \ge 2^{65}$, whence

$$
M \ge \tfrac{1}{2} B^{1/4} \ge 2^{32 T} \ge 16, \qquad B \le M^5, \qquad 4 \le M^{1/(16 T)}, \qquad \kappa^{-1} \le M^{1/8}.
$$

(Indeed, $M^5 \ge 2^{-5} B^{5/4} = B\cdot (B^{1/4}/32) \ge B$, $M^{1/(16T)} \ge (2^{32T})^{1/(16T)} = 4$, and $M \ge \frac{1}{2} B^{1/4} \ge \kappa^{-8}$.)

Fix $P$, $t \notin \mathcal{B}(P, B)$, and $j \in \mathcal{H}(d, K_\tau)$. Apply Lemma [2.2](#lemma-2-2)(3) to $x = \alpha G_j(t)$ with $Q = M^j \ge 1$ to obtain coprime $(a_j, q_j)$ with $1 \le q_j \le M^j$ and $|q_j \alpha G_j(t) - a_j| \le M^{-j}$. Because $t \notin \mathcal{B}(P, B)$, the integer $G_j(t)$ is nonzero, so $v := q_j |G_j(t)| \ge 1$. Hence

$$
\kappa\, v^{-(T - 1)} \le \|v \alpha\| \le |q_j \alpha G_j(t) - a_j| \le M^{-j}.
$$

Rearranging gives $v^T \ge v^{T - 1} \ge \kappa\, M^j$. Since $j \ge (1 - K_\tau^{-1})d \ge \frac{1023}{1024} d$ and $\kappa \ge M^{-1/8} \ge M^{-d/16}$ (as $d \ge 2$), we have $j - d/16 \ge \frac{959}{1024} d \ge \frac{7}{8} d$, and therefore

$$
v \ge (\kappa M^j)^{1/T} \ge M^{(j - d/16)/T} \ge M^{7 d / (8 T)}.
$$

On the other hand, Lemma [2.3](#lemma-2-3)(3) with $H = B^{1/(32 T)} \le M^{5/(32 T)} \le M^{5 d / (64 T)}$ (as $d \ge 2$), $4^d \le M^{d/(16 T)}$, and $B^{d - j} \le M^{5 d / K_\tau} \le M^{5 d / (64 T)}$ (as $K_\tau \ge 64 T$) gives

$$
|G_j(t)| \le H \cdot 4^d \cdot B^{d - j} \le M^{(5/64 + 1/16 + 5/64)\, d / T} = M^{7 d / (32 T)} \le M^{3 d / (8 T)}.
$$

Dividing $v \ge M^{7 d / (8 T)}$ by $|G_j(t)| \le M^{3 d / (8 T)}$ yields $q_j = v/|G_j(t)| \ge M^{d/(2 T)}$, proving [(2.3)](#eq-2-3).

For (2), each $j \in \mathcal{H}(d, K_\tau)$ satisfies $q_j^{-1} \le M^{-d/(2T)}$, and $\#\mathcal{H}(d, K_\tau) \ge d / K_\tau$ by Lemma [2.3](#lemma-2-3)(4). Since $M \ge 1$, multiplying over $j \in \mathcal{H}(d, K_\tau)$ gives

$$
\prod_{j \in \mathcal{H}(d, K_\tau)} \frac{1}{q_j} \le M^{-(d/(2T)) \cdot \#\mathcal{H}(d, K_\tau)} \le M^{-d^2 / (2 T K_\tau)}.
$$

At $\tau = 711/100$, $T = 8$ and $K_\tau = \max(1024, 512) = 1024$, so $2 T K_\tau = 16384$. $\square$

<a id="sec-3"></a>
## 3. Uniform-in-Degree Vinogradov Mean-Value Theorem and Proof of Theorem [1.1](#theorem-1-1)

We now establish an elementary all-degree Vinogradov mean-value theorem and combine it with Proposition [2.4](#proposition-2-4) to prove Theorem [1.1](#theorem-1-1). For integers $s, d, M \ge 1$, recall the Vinogradov mean-value count

$$
J_{s, d}(M) := \#\left\{(\mathbf{x}, \mathbf{y}) \in \{1, \dots, M\}^s \times \{1, \dots, M\}^s : \sum_{i=1}^{s} x_i^j = \sum_{i=1}^{s} y_i^j \text{ for } 1 \le j \le d\right\},
$$

which trivially satisfies $M^s \le J_{s, d}(M) \le M^{2s}$. Writing $\mathbf{s}_d(\mathbf{x}) := \bigl(\sum_{i=1}^{s} x_i^j\bigr)_{j=1}^{d} \in \mathbb{Z}^d$ for the power-sum vector, we begin with elementary power-mean, orthogonality, and shift-invariance lemmas.

<a id="sec-3-1"></a>
### 3.1. Power-mean inequalities, orthogonality, and Newton congruence lifting

<a id="lemma-3-1"></a>
> **Lemma 3.1 (Power-mean, orthogonality, and shifted power-sum bounds).** 1. *Discrete power mean:* For any finite set $S$, integer $k \ge 1$, and nonnegative weights $w_i, f_i \ge 0$, $\bigl(\sum_{i \in S} w_i f_i\bigr)^k \le \bigl(\sum_{i \in S} w_i\bigr)^{k-1}\sum_{i \in S} w_i f_i^k$. In particular, for complex $f_i \in \mathbb{C}$, $\bigl|\sum_{i \in S} f_i\bigr|^k \le |S|^{k-1}\sum_{i \in S} |f_i|^k$.
>
> 2. *Geometric sum bound:* For every $\theta \in \mathbb{R}$ and $N \ge 1$, $|1 - e(\theta)| = 2|\sin(\pi\theta)| \ge 4\|\theta\|$, and hence
>   $$
>   \left|\sum_{n=0}^{N-1} e(n\theta)\right| \le \Phi_N(\theta) := \begin{cases} N, & \|\theta\| = 0, \\ \min\bigl(N,\; \frac{1}{2\|\theta\|}\bigr), & \|\theta\| > 0. \end{cases}
>   $$
>
> 3. *Finite-group orthogonality:* For $d, Q \ge 1$ and $\mathbf{h} \in \mathbb{Z}^d$, $\sum_{\mathbf{a} \in (\mathbb{Z}/Q\mathbb{Z})^d} e\bigl(\frac{1}{Q}\sum_{j=1}^d a_j h_j\bigr) = Q^d$ if $Q \mid h_j$ for all $j$, and $0$ otherwise.
>
> 4. *Shifted-difference bound:* For any finite set $A \subset \mathbb{Z}$, $d, m \ge 1$, and $\mathbf{h} \in \mathbb{Z}^d$, the number of pairs $(\mathbf{x}, \mathbf{y}) \in A^m \times A^m$ with $\mathbf{s}_d(\mathbf{x}) - \mathbf{s}_d(\mathbf{y}) = \mathbf{h}$ is at most the homogeneous count $\#\{(\mathbf{x}, \mathbf{y}) \in A^{2m} : \mathbf{s}_d(\mathbf{x}) = \mathbf{s}_d(\mathbf{y})\}$. When $A = [a, a + M - 1] \cap \mathbb{Z}$ is any contiguous interval of length $M$, this count is at most $J_{m, d}(M)$.

*Proof.* For (1), if $W := \sum w_i > 0$ and $\bar{f} := W^{-1}\sum w_i f_i > 0$, Bernoulli's inequality $(f_i/\bar{f})^k \ge 1 + k(f_i/\bar{f} - 1)$ multiplied by $w_i$ and summed over $S$ gives $\sum w_i (f_i/\bar{f})^k \ge W$; the complex case follows from the triangle inequality with $w_i \equiv 1$. For (2), $|1 - e(\theta)|^2 = (1 - \cos 2\pi\theta)^2 + \sin^2(2\pi\theta) = 4\sin^2(\pi\theta)$, and Jordan's inequality $|\sin(\pi\theta)| \ge 2\|\theta\|$ yields $|1 - e(\theta)| \ge 4\|\theta\|$, so $\bigl|\frac{e(N\theta) - 1}{e(\theta) - 1}\bigr| \le \frac{2}{4\|\theta\|} = \frac{1}{2\|\theta\|}$. For (3), the sum factors as $\prod_{j=1}^d \sum_{a_j=0}^{Q-1} e(a_j h_j / Q)$, where each factor equals $Q$ if $Q \mid h_j$ and $0$ otherwise. For (4), writing $c(\mathbf{r}) := \#\{\mathbf{x} \in A^m : \mathbf{s}_d(\mathbf{x}) = \mathbf{r}\}$, the shifted count is $\sum_{\mathbf{r}} c(\mathbf{r}) c(\mathbf{r} - \mathbf{h}) \le \frac{1}{2}\sum_{\mathbf{r}}(c(\mathbf{r})^2 + c(\mathbf{r} - \mathbf{h})^2) = \sum_{\mathbf{r}} c(\mathbf{r})^2$. When $A = [a, a + M - 1]$, translating $x_i \mapsto x_i - (a - 1)$ maps $A$ bijectively onto $\{1, \dots, M\}$ and preserves the system $\mathbf{s}_d(\mathbf{x}) = \mathbf{s}_d(\mathbf{y})$ by binomial expansion. $\square$

Next, we prove the $p$-adic congruence-lifting bound via Newton's identities over arbitrary commutative rings. For a finite set $S$ and values $x_i$ in a commutative ring $R$, let $e_k(S; x) := \sum_{A \subseteq S,\, |A| = k} \prod_{i \in A} x_i$ denote the $k$-th elementary symmetric polynomial.

<a id="lemma-3-2"></a>
> **Lemma 3.2 (Newton's identities and mod $p^m$ congruence lifting).** 1. *Newton's identities:* Over any commutative ring $R$, for any finite set $S$ and $k \ge 1$,
>   $$
>   k\, e_k(S; x) = \sum_{j=1}^{k} (-1)^{j-1} e_{k-j}(S; x)\sum_{i \in S} x_i^j.
>   $$
>
> 2. *Mod $p^m$ permutation uniqueness:* Let $p > d$ be prime and $m \ge 1$. If $\mathbf{x}, \mathbf{y} \in \mathbb{Z}^d$ are each pairwise distinct modulo $p$ and satisfy $\sum_{i=1}^{d} x_i^j \equiv \sum_{i=1}^{d} y_i^j \pmod{p^m}$ for all $1 \le j \le d$, then there exists a permutation $\sigma \in S_d$ such that $y_r \equiv x_{\sigma(r)} \pmod{p^m}$ for all $1 \le r \le d$.
>
> 3. *Vinogradov congruence-lifting bound:* Let $p > d \ge 1$ be prime, $X < p^d$, $u \in \mathbb{Z}$, and $\mathbf{c} \in \mathbb{Z}^d$. The number of tuples $\mathbf{w} \in \{1, \dots, X\}^d$ with pairwise distinct coordinates modulo $p$ satisfying
>   <a id="eq-3-1"></a>
>   $$
>   \sum_{i=1}^{d} (w_i - u)^j \equiv c_j \pmod{p^j} \qquad (1 \le j \le d) \tag{3.1}
>   $$
>   is at most $d!\, p^{d(d-1)/2}$.

*Proof.* For (1), induct on $|S|$: for $S = \emptyset$ both sides vanish for $k \ge 1$; adjoining an element $a \notin S$ uses $e_k(S \cup \{a\}) = e_k(S) + a\, e_{k-1}(S)$ and telescopes the difference in the right-hand sum to $k a\, e_{k-1}(S)$.

For (2), working in $R = \mathbb{Z} / p^m \mathbb{Z}$, since $p > d$, every integer $1 \le k \le d$ is invertible modulo $p^m$. Induction on $k = 1, \dots, d$ via (1) forces $e_k(\mathbf{x}) \equiv e_k(\mathbf{y}) \pmod{p^m}$ for all $0 \le k \le d$, whence the monic polynomials $\prod_{i=1}^d (T - x_i)$ and $\prod_{i=1}^d (T - y_i)$ have identical coefficients modulo $p^m$. Evaluating at $T = y_r$ yields $p^m \mid \prod_{i=1}^d (y_r - x_i)$. Because the $x_i$ are pairwise distinct modulo $p$, at most one factor $y_r - x_i$ is divisible by $p$; hence there is a unique index $\sigma(r)$ with $p \mid (y_r - x_{\sigma(r)})$, and every other factor is coprime to $p$, forcing $p^m \mid (y_r - x_{\sigma(r)})$. Distinctness of the $y_r$ modulo $p$ makes $\sigma$ injective, hence a permutation of $\{1, \dots, d\}$.

For (3), let $\mathcal{S}$ be the set of solutions $\mathbf{w} \in \{1, \dots, X\}^d$ to [(3.1)](#eq-3-1) with pairwise distinct entries modulo $p$. Since $X < p^d$, the map $\mathbf{w} \mapsto (\mathbf{w} \bmod p^d)$ is injective on $\mathcal{S}$. For every solution $\mathbf{w} \in \mathcal{S}$, record the auxiliary vector $\mathbf{r}(\mathbf{w}) := \bigl(\lfloor(\sum_{i=1}^d (w_i - u)^j - c_j) / p^j\rfloor \bmod p^{d - j}\bigr)_{j=1}^{d-1}$, which takes at most $\prod_{j=1}^{d-1} p^{d-j} = p^{d(d-1)/2}$ distinct values. Once $\mathbf{r}(\mathbf{w})$ is fixed, the exact power sums $\sum_{i=1}^d (w_i - u)^j$ are uniquely determined modulo $p^d$ for all $1 \le j \le d$ (the $j = d$ congruence already holds modulo $p^d$). By (2) at $m = d$, any two solutions $\mathbf{w}, \mathbf{w}'$ in the same fiber of $\mathbf{r}$ differ by a permutation modulo $p^d$, so each fiber has cardinality at most $d!$. Multiplying by the $\le p^{d(d-1)/2}$ fibers proves $|\mathcal{S}| \le d!\, p^{d(d-1)/2}$. $\square$

<a id="sec-3-2"></a>
### 3.2. Uniform-in-degree Vinogradov congruencing

We now assemble the uniform-in-degree congruencing recursion. Write $\widetilde{J}_{l, d}(X) := J_{l, d}(X) / X^{2l - D}$ with $D := d(d + 1)/2$.

<a id="lemma-3-3"></a>
> **Lemma 3.3 (Degenerate tuples, separation, and Vandermonde prime avoidance).** Let $d \ge 2$ and $X \ge 1$.
>
> 1. For every $l \ge 1$, the number of degenerate tuples $\mathbf{x} \in \{1, \dots, X\}^l$ taking fewer than $d$ distinct values is at most $d^l X^{d-1}$.
>
> 2. For every $l \ge d$, the number of non-degenerate pairs $(\mathbf{x}, \mathbf{y})$ in $J_{l, d}(X)$ (meaning both $\mathbf{x}$ and $\mathbf{y}$ contain at least $d$ distinct coordinates) is at most $l^{2d} \cdot I_{\mathrm{sep}}(l, d, X)$, where $I_{\mathrm{sep}}$ counts pairs $(\mathbf{w}_1, \mathbf{z}_1; \mathbf{w}_2, \mathbf{z}_2)$ with injective $\mathbf{w}_1, \mathbf{w}_2 \in \{1, \dots, X\}^d$, $\mathbf{z}_1, \mathbf{z}_2 \in \{1, \dots, X\}^{l - d}$, and $\mathbf{s}_d(\mathbf{w}_1) + \mathbf{s}_d(\mathbf{z}_1) = \mathbf{s}_d(\mathbf{w}_2) + \mathbf{s}_d(\mathbf{z}_2)$.
>
> 3. *Vandermonde prime avoidance:* Let $P_0$ be a set of $d^3$ primes each satisfying $p > X^{1/d}$. For any two injective tuples $\mathbf{w}_1, \mathbf{w}_2 \in \{1, \dots, X\}^d$, there exists a prime $p \in P_0$ such that both $\mathbf{w}_1$ and $\mathbf{w}_2$ remain pairwise distinct modulo $p$.
>
> 4. *Single-prime congruencing bound:* For any prime $p > d$ with $X < p^d$ and any $l \ge d + 1$, putting $X' := \lceil X / p\rceil = \lfloor(X - 1)/p\rfloor + 1$, the count $I_p(l, d, X)$ of solutions to $\mathbf{s}_d(\mathbf{w}_1) + \mathbf{s}_d(\mathbf{z}_1) = \mathbf{s}_d(\mathbf{w}_2) + \mathbf{s}_d(\mathbf{z}_2)$ whose leading $d$-tuples $\mathbf{w}_1, \mathbf{w}_2$ are pairwise distinct modulo $p$ satisfies
>   <a id="eq-3-2"></a>
>   $$
>   I_p(l, d, X) \le p^{2(l - d)} X^d\, d!\, p^{d(d-1)/2} J_{l - d, d}(X'). \tag{3.2}
>   $$

*Proof.* For (1), every tuple $\mathbf{x} \in \{1, \dots, X\}^l$ with fewer than $d$ distinct values has its image contained in some $(d - 1)$-tuple of entries from $\{1, \dots, X\}$ (at most $X^{d-1}$ choices, padding if needed), and choosing an assignment $\{1, \dots, l\} \to \{1, \dots, d\}$ gives at most $d^l$ tuples per choice.

For (2), for each non-degenerate $\mathbf{x} \in \{1, \dots, X\}^l$, record the positions of $d$ distinct coordinates (at most $l^d$ choices) and swap them to the first $d$ slots; doing the same for $\mathbf{y}$ maps each non-degenerate pair $(\mathbf{x}, \mathbf{y})$ into a separated quadruple $(\mathbf{w}_1, \mathbf{z}_1; \mathbf{w}_2, \mathbf{z}_2)$ with fiber size at most $l^{2d}$.

For (3), consider any pair of distinct indices $1 \le i < r \le d$ in $\mathbf{w}_1$. Since $0 < |w_{1, r} - w_{1, i}| < X$ and every prime $p \in P_0$ exceeds $X^{1/d}$, at most $d - 1$ primes in $P_0$ can divide $w_{1, r} - w_{1, i}$ (as the product of $d$ distinct primes in $P_0$ exceeds $X$). Summing over all $\binom{d}{2}$ pairs in $\mathbf{w}_1$ and all $\binom{d}{2}$ pairs in $\mathbf{w}_2$ excludes at most $2\binom{d}{2}(d - 1) = d(d - 1)^2 < d^3 = |P_0|$ primes from $P_0$, leaving at least one avoiding prime $p \in P_0$.

For (4), fix an integer $Q$ so large that every coordinate of $\mathbf{s}_d(\mathbf{w}_1) + \mathbf{s}_d(\mathbf{z}_1) - \mathbf{s}_d(\mathbf{w}_2) - \mathbf{s}_d(\mathbf{z}_2)$ has modulus $< Q$. By finite-group orthogonality (Lemma [3.1](#lemma-3-1)(3)),

$$
I_p(l, d, X) = \frac{1}{Q^d}\sum_{\mathbf{a} \in (\mathbb{Z}/Q\mathbb{Z})^d} \left|W_p(\mathbf{a})\right|^2 \left|F(\mathbf{a})\right|^{2(l - d)},
$$

where $W_p(\mathbf{a}) := \sum_{\mathbf{w} \in \mathcal{W}_p} e\bigl(\frac{1}{Q}\mathbf{a}\cdot\mathbf{s}_d(\mathbf{w})\bigr)$ sums over tuples $\mathbf{w} \in \{1, \dots, X\}^d$ pairwise distinct mod $p$ and $F(\mathbf{a}) := \sum_{z=1}^{X} e\bigl(\frac{1}{Q}\sum_{j=1}^d a_j z^j\bigr)$. Partition $F(\mathbf{a}) = \sum_{u=0}^{p-1} F_u(\mathbf{a})$ by residue classes $z \equiv u \pmod p$. By Lemma [3.1](#lemma-3-1)(1), $|F(\mathbf{a})|^{2(l-d)} \le p^{2(l-d)-1}\sum_{u=0}^{p-1} |F_u(\mathbf{a})|^{2(l-d)}$, so

$$
I_p(l, d, X) \le p^{2(l-d) - 1}\sum_{u=0}^{p-1} I_{p, u},
$$

where $I_{p, u}$ counts solutions with every coordinate of $\mathbf{z}_1, \mathbf{z}_2$ congruent to $u$ modulo $p$. Subtracting $u$ from all coordinates via binomial expansion preserves the system $\mathbf{s}_d(\mathbf{w}_1 - u) + \mathbf{s}_d(\mathbf{z}_1 - u) = \mathbf{s}_d(\mathbf{w}_2 - u) + \mathbf{s}_d(\mathbf{z}_2 - u)$. Because $p \mid (z_{1, i} - u)$ and $p \mid (z_{2, i} - u)$, every $j$-th power sum of $\mathbf{z}_1 - u$ and $\mathbf{z}_2 - u$ is divisible by $p^j$, forcing

$$
\sum_{i=1}^{d} (w_{2, i} - u)^j \equiv \sum_{i=1}^{d} (w_{1, i} - u)^j \pmod{p^j} \qquad (1 \le j \le d).
$$

Fix $\mathbf{w}_1 \in \mathcal{W}_p$ (at most $X^d$ choices). By Lemma [3.2](#lemma-3-2)(3), at most $d!\, p^{d(d-1)/2}$ choices of $\mathbf{w}_2 \in \mathcal{W}_p$ satisfy this congruence system. Once $\mathbf{w}_1$ and $\mathbf{w}_2$ are fixed, write $z_{r, i} = u + p\, \tilde{z}_{r, i}$; the rescaled coordinates $\tilde{z}_{r, i}$ lie in a contiguous interval of length at most $X' = \lceil X/p\rceil$ and satisfy a shifted power-sum system $\mathbf{s}_d(\tilde{\mathbf{z}}_1) - \mathbf{s}_d(\tilde{\mathbf{z}}_2) = \mathbf{h}$, which by Lemma [3.1](#lemma-3-1)(4) has at most $J_{l - d, d}(X')$ solutions. Thus $I_{p, u} \le X^d\, d!\, p^{d(d-1)/2} J_{l - d, d}(X')$ for each of the $p$ residue classes $u$, yielding [(3.2)](#eq-3-2). $\square$

Iterating Lemma [3.3](#lemma-3-3) with the Chebyshev prime supply of Lemma [2.1](#lemma-2-1) yields the full uniform-in-degree Vinogradov mean-value theorem.

<a id="theorem-3-4"></a>
> **Theorem 3.4 (All-degree uniform Vinogradov mean-value theorem).** 1. *Normalized congruencing step:* For all integers $R \ge 1$, $d \ge 2$, $12 d^2 \le l \le (R + 12) d^2$, and $X \ge 1$, either $\widetilde{J}_{l, d}(X) \le (2d)^{12 d^3}$, or there exists an integer $1 \le X' \le X^{1 - 1/d}$ such that
>   <a id="eq-3-3"></a>
>   $$
>   \widetilde{J}_{l, d}(X) \le (2d)^{(2 R + 21) d^2}\bigl(1 + \widetilde{J}_{l - d, d}(X')\bigr). \tag{3.3}
>   $$
>
> 2. *Full uniform VMVT:* For all integers $R \ge 1$, $d \ge 2$, and $M \ge 1$, putting $s := (R + 12) d^2$ and $D := d(d + 1)/2$,
>   <a id="eq-3-4"></a>
>   $$
>   J_{s, d}(M) \le (2d)^{(2 R^2 + 22 R + 13) d^3}\, M^{2s - D + d^2 e^{-R}}. \tag{3.4}
>   $$

*Proof.* For (1), set $Y := 2(\lfloor X^{1/d}\rfloor + 1)$, so $2 X^{1/d} < Y \le 2(X^{1/d} + 1) \le 4 X^{1/d}$. If $Y < \max(4096, d^6)$, then $X < (Y/2)^d \le (\max(4096, d^6))^d \le (2d)^{12 d}$ for all $d \ge 2$ (as $4096 = 2^{12} \le (2d)^{12}$ and $d^6 \le (2d)^{12}$), so the trivial bound $J_{l, d}(X) \le X^{2l}$ gives $\widetilde{J}_{l, d}(X) \le X^D \le (2d)^{12 d D} \le (2d)^{12 d^3}$ since $D = d(d+1)/2 \le d^2$.

Assume now that $Y \ge \max(4096, d^6)$. By Lemma [2.1](#lemma-2-1)(3), the interval $(Y, 4Y]$ contains a subset $P_0$ of $d^3$ primes. Every $p \in P_0$ satisfies $2 X^{1/d} < Y < p \le 4 Y \le 16 X^{1/d}$, $p > d$, and $X < p^d$. Moreover, $4 X^{1/d} \ge Y \ge 4096$ gives $X^{1/d} \ge 1024$, and since $d \ge 2$ we have $X^{1 - 1/d} \ge X^{1/d} \ge 1024 \ge 2$. Hence the rescaled box size $X'_p := \lceil X/p\rceil$ satisfies

$$
X'_p \le \frac{X}{p} + 1 < \frac{1}{2} X^{1 - 1/d} + 1 \le X^{1 - 1/d},
$$

as well as $p X'_p / X \le 1 + p/X \le 1 + 16 / 1024 = 65/64 \le 2^{1/2}$.

Split $J_{l, d}(X) \le J_{\mathrm{deg}} + J_{\mathrm{nondeg}}$ according to whether at least one of $\mathbf{x}, \mathbf{y}$ is degenerate. By Lemma [3.3](#lemma-3-3)(1), each degenerate side has at most $d^l X^{d - 1}$ choices while the opposite side has at most $X^l$ choices, so $J_{\mathrm{deg}} \le 2 d^l X^{l + d - 1}$. Because $l \ge 12 d^2 \ge D + d - 1$,

$$
\frac{J_{\mathrm{deg}}}{X^{2l - D}} \le 2 d^l X^{D + d - 1 - l} \le 2 d^l \le 2 (2d)^{(R + 12) d^2} \le \tfrac{1}{2}(2d)^{(2 R + 21) d^2}.
$$

For the non-degenerate part $J_{\mathrm{nondeg}}$, Lemma [3.3](#lemma-3-3)(2)–(4) and a union bound over $p \in P_0$ ($|P_0| = d^3$) yield

$$
J_{\mathrm{nondeg}} \le l^{2d} \sum_{p \in P_0} I_p(l, d, X) \le l^{2d} d^3 \max_{p \in P_0} \Bigl(p^{2(l - d)} X^d\, d!\, p^{d(d-1)/2} J_{l - d, d}(X'_p)\Bigr).
$$

Dividing by $X^{2l - D}$ and writing $J_{l - d, d}(X'_p) = (X'_p)^{2(l - d) - D} \widetilde{J}_{l - d, d}(X'_p)$, the scale factor equals

$$
\frac{p^{2(l - d)} X^d\, p^{d(d-1)/2} (X'_p)^{2(l - d) - D}}{X^{2l - D}}
= \left(\frac{p X'_p}{X}\right)^{2(l - d)} \left(\frac{X}{X'_p}\right)^{D} \frac{p^{d(d-1)/2}}{X^d}.
$$

Here $(p X'_p / X)^{2(l - d)} \le (2^{1/2})^{2(l - d)} \le 2^l$, while $X / X'_p \le p$ combines with $p^{d(d-1)/2} / X^d$ to give $p^{D + d(d-1)/2} / X^d = (p / X^{1/d})^{d^2} \le 16^{d^2}$ (using $D + \frac{d(d-1)}{2} = d^2$ and $p \le 16 X^{1/d}$). Since $2d \ge 4$, we have $R + 12 \le 2^{R + 4}$ (so $(R + 12)^{2d} \le 4^{(R + 4)d} \le (2d)^{\frac{1}{2}(R + 4)d^2}$), $d^{4d + 3} d! \le (2d)^{5d + 3} \le (2d)^{4 d^2}$, $2^l \le (2d)^{\frac{1}{2}(R + 12) d^2}$, and $16^{d^2} \le (2d)^{2 d^2}$. Combining these factors gives

$$
l^{2d} \cdot d^3 \cdot d! \cdot 2^l \cdot 16^{d^2} \le (2d)^{(R + 14) d^2} \le \tfrac{1}{2}(2d)^{(2 R + 21) d^2},
$$

because $(2R + 21) - (R + 14) = R + 7 \ge 8$ and $(2d)^{8 d^2} \ge 4^{32} > 2$. Adding the degenerate bound yields [(3.3)](#eq-3-3) with $X' = X'_p \le X^{1 - 1/d}$ for the maximizing prime $p \in P_0$.

For (2), start from $l_0 = s = (R + 12)d^2$ and $X_0 = M$, and apply (1) inductively at most $m := R d$ times: at step $r \in \{0, \dots, m - 1\}$, $l_r = (R + 12)d^2 - r d \ge 12 d^2$, so either $\widetilde{J}_{l_r, d}(X_r) \le (2d)^{12 d^3}$ (stopping early) or $\widetilde{J}_{l_r, d}(X_r) \le A (1 + \widetilde{J}_{l_{r+1}, d}(X_{r+1}))$ with $A := (2d)^{(2R+21)d^2}$ and $X_{r+1} \le X_r^{1 - 1/d}$. After $r \le R d$ steps, $X_r \le M^{(1 - 1/d)^r}$. If the process reaches $r = R d$, the trivial bound gives

$$
\widetilde{J}_{l_m, d}(X_m) \le X_m^D \le M^{D (1 - 1/d)^{R d}} \le M^{d^2 e^{-R}},
$$

since $D = d(d+1)/2 \le d^2$ and $(1 - 1/d)^d \le e^{-1}$. Unrolling the affine recursion $\widetilde{J}_{l_0, d}(M) \le A^r (2 + \widetilde{J}_{l_r, d}(X_r))$ (using $1 + A + \dots + A^{r-1} \le 2 A^r$) with $r \le R d$ yields in both stopping cases

$$
\widetilde{J}_{s, d}(M) \le (2d)^{(2R + 21) d^2 \cdot R d} \cdot 2 (2d)^{12 d^3} M^{d^2 e^{-R}} \le (2d)^{(2 R^2 + 22 R + 13) d^3} M^{d^2 e^{-R}},
$$

since $2 \le (2d)^{d^3}$ and $(2R + 21)R + 12 + 1 = 2R^2 + 21R + 13 \le 2R^2 + 22R + 13$. Multiplying by $M^{2s - D}$ gives [(3.4)](#eq-3-4). $\square$

<a id="sec-3-3"></a>
### 3.3. Bilinear reduction, coordinate Weyl bounds, and proof of Theorem [1.1](#theorem-1-1)

Three clean analytical lemmas convert Theorem [3.4](#theorem-3-4) and Proposition [2.4](#proposition-2-4) into Theorem [1.1](#theorem-1-1).

<a id="lemma-3-5"></a>
> **Lemma 3.5 (Bilinear double-sum, coordinate Weyl, and translation-averaging bounds).** 1. *Bilinear double-sum inequality:* For all integers $d, s, M \ge 1$ and $\boldsymbol{\beta} = (\beta_1, \dots, \beta_d) \in \mathbb{R}^d$, setting $Y_j := s M^j$ ($1 \le j \le d$) and recalling $\Phi_N(\theta)$ from Lemma [3.1](#lemma-3-1)(2),
>   <a id="eq-3-5"></a>
>   $$
>   \left|\sum_{u=1}^{M}\sum_{v=1}^{M} e\!\left(\sum_{j=1}^{d} \beta_j (uv)^j\right)\right|^{2 s^2}
>   \le M^{4 s^2 - 4 s}\, J_{s, d}(M)^2 \prod_{j=1}^{d} \sum_{y = -Y_j}^{Y_j} \Phi_{Y_j + 1}(\beta_j y). \tag{3.5}
>   $$
>
> 2. *Coordinate Weyl sum bound:* For integers $1 \le q \le Y$, $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and $\theta \in \mathbb{R}$ satisfying $|q\theta - a| \le 1/q$,
>   <a id="eq-3-6"></a>
>   $$
>   \sum_{y = -Y}^{Y} \Phi_{Y + 1}(\theta y) \le Y^2 \left(\frac{30}{q} + \frac{3(1 + \log q)}{Y}\right). \tag{3.6}
>   $$
>
> 3. *Bilinear translation averaging:* For any $f : \mathbb{Z} \to \mathbb{C}$ with $|f(z)| \le 1$ and integers $B, M \ge 1$,
>   <a id="eq-3-7"></a>
>   $$
>   \left|\sum_{t=1}^{B} f(t)\right| \le \frac{1}{M^2}\sum_{t=1}^{B} \left|\sum_{u=1}^{M}\sum_{v=1}^{M} f(t + u v)\right| + 2 M^2. \tag{3.7}
>   $$

*Proof.* For (1), set $V(u) := \sum_{v=1}^{M} e\bigl(\sum_{j=1}^d \beta_j u^j v^j\bigr)$ and $W := \sum_{u=1}^{M} V(u)$. Write $B_+ := \prod_{j=1}^{d} \{0, \dots, Y_j\}$, $B_{\mathrm{sym}} := \prod_{j=1}^{d} \{-Y_j, \dots, Y_j\}$, and $r(\mathbf{x}) := \#\{\mathbf{v} \in \{1, \dots, M\}^s : \mathbf{s}_d(\mathbf{v}) = \mathbf{x}\}$, so that $\sum_{\mathbf{x} \in B_+} r(\mathbf{x}) = M^s$ and $\sum_{\mathbf{x} \in B_+} r(\mathbf{x})^2 = J_{s, d}(M)$. Expanding $Z(u) := V(u)^s = \sum_{\mathbf{x} \in B_+} r(\mathbf{x})\, e\bigl(\sum_{j=1}^d \beta_j u^j x_j\bigr)$, define unimodular phases $c(u) := \overline{Z(u)}/|Z(u)|$ when $Z(u) \ne 0$ and $c(u) := 1$ otherwise, so $|c(u)| = 1$ and $|Z(u)| = c(u) Z(u)$. Applying Lemma [3.1](#lemma-3-1)(1) with power $s$ on $u$ and swapping sums gives

$$
|W|^s \le M^{s - 1} \sum_{u=1}^{M} |Z(u)|
= M^{s - 1} \sum_{\mathbf{x} \in B_+} r(\mathbf{x})\, U_c(\mathbf{x})
\le M^{s - 1} \sum_{\mathbf{x} \in B_+} r(\mathbf{x})\, |U_c(\mathbf{x})|,
$$

where $U_c(\mathbf{x}) := \sum_{u=1}^{M} c(u)\, e\bigl(\sum_{j=1}^d \beta_j u^j x_j\bigr)$. Applying weighted power-mean (Lemma [3.1](#lemma-3-1)(1)) with weights $r(\mathbf{x})$ summing to $M^s$ and exponent $s$, squaring, and applying Cauchy–Schwarz yields

$$
\left(\sum_{\mathbf{x} \in B_+} r(\mathbf{x})\, |U_c(\mathbf{x})|\right)^{2s}
\le M^{2s(s - 1)} \left(\sum_{\mathbf{x} \in B_+} r(\mathbf{x})\, |U_c(\mathbf{x})|^s\right)^2
\le M^{2s(s - 1)}\, J_{s, d}(M) \sum_{\mathbf{x} \in B_+} |U_c(\mathbf{x})|^{2s}.
$$

Raising the first display to the $2s$-th power and substituting this bound produces

$$
|W|^{2 s^2} \le M^{4 s^2 - 4 s}\, J_{s, d}(M) \sum_{\mathbf{x} \in B_+} |U_c(\mathbf{x})|^{2s}.
$$

Finally, expand $|U_c(\mathbf{x})|^{2s} = U_c(\mathbf{x})^s \overline{U_c(\mathbf{x})^s}$ over pairs $(\mathbf{u}, \mathbf{u}') \in \{1, \dots, M\}^s \times \{1, \dots, M\}^s$ and group by the difference vector $\mathbf{y} = \mathbf{s}_d(\mathbf{u}) - \mathbf{s}_d(\mathbf{u}') \in B_{\mathrm{sym}}$:

$$
\sum_{\mathbf{x} \in B_+} |U_c(\mathbf{x})|^{2s}
= \sum_{\mathbf{y} \in B_{\mathrm{sym}}} \tilde{\nu}(\mathbf{y}) \sum_{\mathbf{x} \in B_+} e\!\left(\sum_{j=1}^{d} \beta_j y_j x_j\right),
$$

where $\tilde{\nu}(\mathbf{y}) := \sum_{\mathbf{s}_d(\mathbf{u}) - \mathbf{s}_d(\mathbf{u}') = \mathbf{y}} \bigl(\prod_{i=1}^s c(u_i)\bigr)\overline{\bigl(\prod_{i=1}^s c(u'_i)\bigr)}$. Since $|c(u)| = 1$, Lemma [3.1](#lemma-3-1)(4) implies $|\tilde{\nu}(\mathbf{y})| \le J_{s, d}(M)$ for every $\mathbf{y} \in B_{\mathrm{sym}}$. Meanwhile, the inner $\mathbf{x}$-sum over $B_+ = \prod_{j=1}^d \{0, \dots, Y_j\}$ factors as $\prod_{j=1}^d \sum_{x_j=0}^{Y_j} e(\beta_j y_j x_j)$, whose modulus is at most $\prod_{j=1}^d \Phi_{Y_j + 1}(\beta_j y_j)$ by Lemma [3.1](#lemma-3-1)(2). Summing over $\mathbf{y} \in B_{\mathrm{sym}}$ yields

$$
\sum_{\mathbf{x} \in B_+} |U_c(\mathbf{x})|^{2s} \le J_{s, d}(M) \prod_{j=1}^{d} \sum_{y = -Y_j}^{Y_j} \Phi_{Y_j + 1}(\beta_j y),
$$

establishing [(3.5)](#eq-3-5).

For (2), we first prove that for any starting integer $x_0 \in \mathbb{Z}$, a block of $q$ consecutive integers satisfies

$$
\sum_{r=0}^{q-1} \Phi_{Y + 1}\bigl(\theta(x_0 + r)\bigr) \le 5(Y + 1) + q(1 + \log q).
$$

If $q \le 5$, the trivial bound $\Phi_{Y + 1} \le Y + 1$ gives at most $q(Y + 1) \le 5(Y + 1)$. If $q \ge 6$, write $\theta = a/q + \delta$ with $|\delta| \le 1/q^2$ and $\theta x_0 = b/q + \eta$ with $b = \lfloor q\theta x_0\rfloor \in \mathbb{Z}$ and $0 \le \eta < 1/q$. Because $\gcd(|a|, q) = 1$, the map $r \mapsto t(r) := (b + a r) \bmod q$ is a bijection on $\{0, \dots, q - 1\}$, and

$$
\theta(x_0 + r) \equiv \frac{t(r)}{q} + (\eta + r\delta) \pmod 1, \qquad |\eta + r\delta| \le \frac{1}{q} + \frac{q}{q^2} = \frac{2}{q}.
$$

The at most five residues $t \in \{0, 1, 2, q - 2, q - 1\}$ contribute at most $5(Y + 1)$. For every remaining $3 \le t \le q - 3$, setting $k := \min(t, q - t) \ge 3$ gives $\|\theta(x_0 + r)\| \ge (k - 2)/q$ by Lemma [2.2](#lemma-2-2)(1), so $\Phi_{Y + 1}(\theta(x_0 + r)) \le \frac{q}{2(k - 2)}$. Summing separately over $3 \le t \le \lfloor q/2\rfloor$ and $\lfloor q/2\rfloor < t \le q - 3$ yields at most $2 \cdot \frac{q}{2}\sum_{m=1}^{q} m^{-1} \le q(1 + \log q)$, proving the single-block estimate. Now cover $[-Y, Y]$ by $K := \lfloor 2 Y / q\rfloor + 1$ consecutive blocks of length $q$ starting at $-Y$. Since $q \le Y$, we have $K \le 2 Y/q + Y/q = 3 Y/q$ and $Y + 1 \le 2 Y$, so summing the block estimate over $K$ blocks yields

$$
\sum_{y = -Y}^{Y} \Phi_{Y + 1}(\theta y) \le \frac{3 Y}{q}\bigl(10 Y + q(1 + \log q)\bigr) = Y^2\left(\frac{30}{q} + \frac{3(1 + \log q)}{Y}\right).
$$

For (3), for every pair $(u, v) \in \{1, \dots, M\}^2$, shifting $t \mapsto t + uv$ changes $\sum_{t=1}^{B} f(t)$ by at most $2 u v \le 2 M^2$ boundary terms of modulus $\le 1$. Averaging over all $M^2$ pairs $(u, v)$ and applying the triangle inequality gives [(3.7)](#eq-3-7). $\square$

*Proof of Theorem [1.1](#theorem-1-1).* Fix $\alpha$ of finite irrationality type $\tau \ge 2$, and set $T = \lceil\tau\rceil \ge 2$, $K = K_\tau = \max(1024, 64 T)$, $R = R_\tau = \lfloor\log_2(8 T K)\rfloor + 1$, and $c_\tau = \frac{1}{40 T K (R + 12)^2}$. By definition of $R$, $2^R > 8 T K$, so

<a id="eq-3-8"></a>
$$
2 e^{-R} \le 2 \cdot 2^{-R} < \frac{1}{4 T K}. \tag{3.8}
$$

First handle degree $d = 1$. Writing $P(t) = P_1 t + P_0$ with $1 \le |P_1| \le B^{1/(32 T)}$, Lemma [3.1](#lemma-3-1)(2) and Lemma [2.2](#lemma-2-2)(2) give

$$
\frac{1}{B}\left|\sum_{t=1}^{B} e(\alpha P(t))\right| \le \frac{1}{2 B \|\alpha |P_1|\|} \le \frac{|P_1|^{T - 1}}{2 \kappa B} \le \frac{B^{-31/32}}{2 \kappa} \le C_1 \exp(-c_\tau \log B)
$$

for $C_1 := (2\kappa)^{-1}$, because $c_\tau < 1/2 < 31/32$.

Now assume $d \ge 2$, and let $B_0 = B_0(\alpha, \tau) \ge 2^{260}$ be the threshold of Proposition [2.4](#proposition-2-4). For $2 \le B < B_0$, the trivial bound $1$ is absorbed by setting $C := \max\bigl(34,\, C_1,\, \exp(c_\tau \log B_0)\bigr)$ since $d \ge 1$ implies $\log B / d^2 \le \log B_0$. Fix $B \ge B_0$, $P \in \mathbb{Z}[X]$ of degree $2 \le d \le \log B$ and height $\le B^{1/(32 T)}$, and $M := \lfloor B^{1/4}\rfloor$. Since $B \ge 2^{260}$, we have $M \ge \frac{1}{2} B^{1/4} \ge B^{1/5} \ge 16$ (as $B^{1/20} \ge 2^{13} > 2$). Apply Lemma [3.5](#lemma-3-5)(3) to $f(z) = e(\alpha P(z))$:

$$
\frac{1}{B}\left|\sum_{t=1}^{B} e(\alpha P(t))\right| \le \frac{1}{B}\sum_{t=1}^{B} \frac{1}{M^2}\left|\sum_{u=1}^{M}\sum_{v=1}^{M} e(\alpha P(t + uv))\right| + \frac{2 M^2}{B}.
$$

The shift boundary term satisfies $2 M^2 / B \le 2 B^{-1/2} \le 2 \exp(-c_\tau \log B / d^2)$, and the at most $d^2$ bad shifts $t \in \mathcal{B}(P, B)$ (Lemma [2.3](#lemma-2-3)(2)) contribute at most $d^2 / B \le (\log B)^2 / B \le 16 B^{-1/2} \le 16 \exp(-c_\tau \log B / d^2)$ (using $u/4 \le e^{u/4}$ at $u = \log B$).

For every good shift $t \in \{1, \dots, B\} \setminus \mathcal{B}(P, B)$, expand $P(t + uv) = G_0(t) + \sum_{j=1}^{d} G_j(t)(uv)^j$ by Lemma [2.3](#lemma-2-3)(1), factor out the unimodular constant $e(\alpha G_0(t))$, and apply Lemma [3.5](#lemma-3-5)(1) to $\beta_j := \alpha G_j(t)$ at $s := (R + 12) d^2$, with $Y_j = s M^j$:

<a id="eq-3-9"></a>
$$
\left|\sum_{u=1}^{M}\sum_{v=1}^{M} e\bigl(\alpha P(t + uv)\bigr)\right|^{2 s^2}
\le M^{4 s^2 - 4 s}\, J_{s, d}(M)^2 \prod_{j=1}^{d} \sum_{y = -Y_j}^{Y_j} \Phi_{Y_j + 1}(\beta_j y). \tag{3.9}
$$

Substitute Theorem [3.4](#theorem-3-4)(2) for $J_{s, d}(M)^2$:

$$
M^{4 s^2 - 4 s}\, J_{s, d}(M)^2 \le (2d)^{2(2R^2 + 22R + 13) d^3}\, M^{4 s^2 - 2 D + 2 d^2 e^{-R}}.
$$

Now bound the product over $1 \le j \le d$ in [(3.9)](#eq-3-9):

- For every coordinate $j \notin \mathcal{H}(d, K)$, the trivial bound $\Phi_{Y_j + 1}(\beta_j y) \le Y_j + 1 \le 2 Y_j$ gives $\sum_{|y| \le Y_j} \Phi_{Y_j + 1}(\beta_j y) \le (2 Y_j + 1)(Y_j + 1) \le 6 Y_j^2 = 6 s^2 M^{2j}$.

- For every high coordinate $j \in \mathcal{H}(d, K)$, Proposition [2.4](#proposition-2-4)(1) provides coprime $(a_j, q_j)$ with $M^{d/(2T)} \le q_j \le M^j \le Y_j$ and $|q_j \beta_j - a_j| \le M^{-j} \le q_j^{-1}$. Since $M \ge 16$, we have $1 + \log M \le M^{1/2}$ and $j \le 4^{j-1} \le M^{(j-1)/2}$, so $1 + j\log M \le j(1 + \log M) \le M^{j/2}$. Furthermore, $j/2 \ge \frac{1023}{2048} d > \frac{d}{4} \ge \frac{d}{2T}$, whence $\frac{1 + \log q_j}{Y_j} \le \frac{1 + j\log M}{M^j} \le M^{-j/2} \le M^{-d/(2T)}$. Lemma [3.5](#lemma-3-5)(2) therefore gives
  $$
  \sum_{|y| \le Y_j} \Phi_{Y_j + 1}(\beta_j y) \le Y_j^2\left(\frac{30}{q_j} + \frac{3(1 + \log q_j)}{Y_j}\right) \le 33\, s^2 M^{2j}\, M^{-d/(2T)}.
  $$

Because $\sum_{j=1}^{d} 2j = 2 D$, the powers $M^{2j}$ cancel $M^{-2D}$ identically. Multiplying the savings over the high coordinates via Proposition [2.4](#proposition-2-4)(2) yields

$$
\left|\frac{1}{M^2}\sum_{u=1}^{M}\sum_{v=1}^{M} e\bigl(\alpha P(t + uv)\bigr)\right|^{2 s^2}
\le (2d)^{2(2R^2 + 22R + 13) d^3}\, (33 s^2)^d\, M^{2 d^2 e^{-R} - d^2 / (2 T K)}.
$$

By [(3.8)](#eq-3-8), the net exponent of $M$ is at most $-\frac{d^2}{4 T K}$. Now take the $(2 s^2)$-th root (with $2 s^2 = 2 (R + 12)^2 d^4$). For the prefactor, observe that $2 R^2 + 22 R + 13 < 2(R + 12)^2$, so

$$
(2d)^{(2 R^2 + 22 R + 13) d^3 / s^2} \le (2d)^{2/d} \le 4^{2/2} = 4 \qquad (\text{all } d \ge 2),
$$

while $s = (R + 12) d^2 \ge 52$ and $d \le s$ give $(33 s^2)^{d / (2 s^2)} \le 33^{1/(2s)} s^{1/s} < 2 \cdot 2 = 4$ (using $x^{1/x} \le e^{1/e} < 2$). Hence the $(2s^2)$-th root of the entire prefactor is uniformly bounded by $16$ for all $d \ge 2$ and $R \ge 1$. For the decay factor, since $\log M \ge \frac{1}{5}\log B$,

$$
M^{-d^2 / (4 T K \cdot 2 s^2)} = M^{-1 / (8 T K (R + 12)^2 d^2)} \le \exp\!\left(-\frac{\log B}{40 T K (R + 12)^2 d^2}\right) = \exp\!\left(-c_\tau \frac{\log B}{d^2}\right).
$$

Summing $16$ (good shifts) $+ 16$ (bad shifts) $+ 2$ (boundary shifts) $= 34 \le C$ proves [(1.3)](#eq-1-3).

Finally, at $\tau = 711/100$, we have $T = 8$, $K_\tau = 1024$, $R_\tau = \lfloor\log_2(65536)\rfloor + 1 = 17$, and

$$
40\, T K_\tau (R_\tau + 12)^2 = 40 \cdot 8 \cdot 1024 \cdot 29^2 = 275{,}578{,}880 < 2^{30} = 1{,}073{,}741{,}824,
$$

so $c_{711/100} \ge 2^{-30}$, while $\frac{1}{10000} \le \frac{1}{32 \cdot 8} = \frac{1}{256}$, establishing [(1.4)](#eq-1-4). $\square$

**Remark (Comparison with Ford's Theorem 3 and Kerr–Mérai–Shparlinski's Lemma 2.5).** Inserting Proposition [2.4](#proposition-2-4) into the weighted Korobov double-sum inequality of Kerr, Mérai, and Shparlinski [[23](#ref-kerr-merai-shparlinski2022), Lemma 2.5] bounds $|S|^{2s^2}$ in terms of a single factor $J_{s, d}(M)$ multiplied by $\prod_{j=1}^d \min(M^j,\, M^j q_j^{-1/2} + q_j^{1/2})$, where Proposition [2.4](#proposition-2-4) delivers a coordinate product saving of $M^{-d^2/(4 T K_\tau)}$. Coupling that product with Ford's explicit mean-value theorem [[17](#ref-ford2002), Theorem 3] (which gives residual exponent $\Delta_s = \frac{3}{8} d^2 e^{1/2 - 2 s / d^2 + 1.7/d}$ for $d \ge 1000$ and $2 d^2 \le s \le \frac{d^2}{2}(\frac{1}{2} + \log\frac{3 d^2}{8})$) beats the saving once $2 s / d^2 > \frac{1}{2} + \log(\frac{3}{2} T K_\tau)$, requiring both $d \ge 1000$ and $3 d^2 / 8 \ge \frac{3}{2} T K_\tau$ (i.e. $d \ge 2\sqrt{T K_\tau}$); in that large-degree asymptotic range, the combination yields $\exp(-c'_\tau \log B / d^2)$ with a larger constant $c'_\tau$ (note that Ford's $d \ge 129$ specialization with $\Delta_s \le 0.001 d^2$, quoted in [[23](#ref-kerr-merai-shparlinski2022), Lemma 2.4], does not absorb $d^2/(4 T K_\tau) = d^2/32768$ at $\tau = 711/100$). By contrast, Theorem [3.4](#theorem-3-4) and Lemma [3.5](#lemma-3-5) cover all degrees $d \ge 2$ and arbitrary $\tau \ge 2$ uniformly without lower degree cutoffs or upper moment ceilings, cleanly separating our finite-type high-Taylor arithmetic input (Proposition [2.4](#proposition-2-4)), our all-degree congruencing pipeline, and the varying-base statistical theorems below.

<a id="sec-4"></a>
## 4. Explicit Erdős–Turán–Koksma–Szüsz and Koksma Sharpness

To keep our discrepancy, fourth-moment, and $k$-dimensional orbit bounds explicit and elementary (without invoking multidimensional Beurling–Selberg theory [[39](#ref-vaaler1985), [30](#ref-montgomery1994)]), we prove both the $k$-dimensional Erdős–Turán–Koksma–Szüsz inequality [[14](#ref-erdos-turan1948), [25](#ref-koksma1950), [37](#ref-szusz1952)] and Koksma's lower bound [[24](#ref-koksma1942)] directly via the Jackson kernel [[21](#ref-jackson1911), [22](#ref-jackson1912)].

<a id="sec-4-1"></a>
### 4.1. The quartic Fejér (Jackson) kernel

For an integer $M \ge 1$, define the Dirichlet–Fejér sum $F_M(u) := \sum_{r=0}^{M-1} e(r u)$, its quartic Fourier coefficients $c_M(h) := \#\{(r_1, r_2, s_1, s_2) \in \{0, \dots, M-1\}^4 : r_1 + r_2 - s_1 - s_2 = h\}$, and the normalized *Jackson kernel*

<a id="eq-4-1"></a>
$$
J_M(u) := \frac{|F_M(u)|^4}{c_M(0)} = \sum_{|h| \le 2(M - 1)} \frac{c_M(h)}{c_M(0)}\, e(h u). \tag{4.1}
$$

<a id="lemma-4-1"></a>
> **Lemma 4.1 (Properties of the Jackson kernel).** For every integer $M \ge 1$:
>
> 1. $c_M(0) \ge M^3 / 2$, $0 \le c_M(h) \le c_M(0)$ for all $h \in \mathbb{Z}$, $J_M$ is continuous, $1$-periodic, even, nonnegative, and $\int_0^1 J_M(u)\, du = 1$.
>
> 2. For every $\delta \in (0, 1/2]$,
>   <a id="eq-4-2"></a>
>   $$
>   \int_{\delta}^{1 - \delta} J_M(u)\, du \le \frac{1}{12 M^3 \delta^3}. \tag{4.2}
>   $$

*Proof.* Write $w_M(m) := \#\{(r_1, r_2) \in \{0, \dots, M-1\}^2 : r_1 + r_2 = m\}$ for $0 \le m \le 2M - 2$. Then $\sum_{m=0}^{2M-2} w_M(m) = M^2$, while $c_M(0) = \sum_{m=0}^{2M-2} w_M(m)^2 \ge \frac{M^4}{2M - 1} \ge \frac{M^3}{2}$ by Cauchy–Schwarz. By Cauchy–Schwarz again, $c_M(h) = \sum_m w_M(m) w_M(m - h) \le c_M(0)$. Term-by-term integration of [(4.1)](#eq-4-1) using $\int_0^1 e(h u)\, du = \mathbf{1}_{h = 0}$ yields $\int_0^1 J_M(u)\, du = 1$.

For (2), Lemma [3.1](#lemma-3-1)(2) gives $|F_M(u)| \le \frac{1}{2\|u\|}$ whenever $u \notin \mathbb{Z}$, so $J_M(u) \le \frac{1}{16 c_M(0)\|u\|^4} \le \frac{1}{8 M^3 \|u\|^4}$. By symmetry $J_M(1 - u) = J_M(u)$,

$$
\int_{\delta}^{1 - \delta} J_M(u)\, du = 2 \int_{\delta}^{1/2} J_M(u)\, du \le \frac{1}{4 M^3} \int_{\delta}^{1/2} u^{-4}\, du = \frac{1}{12 M^3}\left(\delta^{-3} - 8\right) \le \frac{1}{12 M^3 \delta^3}.
$$

$\square$

<a id="sec-4-2"></a>
### 4.2. Product-kernel bootstrap for $k$-dimensional box discrepancy

For a finite sequence of points $x = (\mathbf{x}_1, \dots, \mathbf{x}_N) \in (\mathbb{R}^k)^N$ ($N, k \ge 1$) with coordinates $\mathbf{x}_n = (x_{n, 1}, \dots, x_{n, k})$ and torus arcs $I(a, L) := \{y \in \mathbb{R} : \{y - a\} < L\}$ ($a \in \mathbb{R}$, $L \in [0, 1]$), define the $k$-dimensional box discrepancy, Weyl averages, and hyperbolic weight by

$$
D_N^{(k)}(x) := \sup_{\substack{\mathbf{a} \in \mathbb{R}^k \\ \mathbf{L} \in [0,1]^k}} \left|\frac{1}{N}\sum_{n=1}^{N} \prod_{j=1}^{k} \mathbf{1}_{I(a_j, L_j)}(x_{n, j}) - \prod_{j=1}^{k} L_j\right|,
$$

$$
W_{\mathbf{h}}(x) := \frac{1}{N}\sum_{n=1}^{N} e\!\left(\sum_{j=1}^{k} h_j x_{n, j}\right), \qquad r(\mathbf{h}) := \prod_{j=1}^{k} \max(1, |h_j|).
$$

Notice that for $k = 1$, $D_N^{(1)}(x)$ coincides with the standard interval discrepancy $D_N(x) = \sup_{0 \le u \le v \le 1} \bigl|\frac{1}{N}\#\{n : \{x_n\} \in [u, v)\} - (v - u)\bigr|$ because every torus arc $[a, a+L) \bmod 1$ is either a single interval $[u, v)$ or the complement of one.

<a id="theorem-4-2"></a>
> **Theorem 4.2 (Explicit Erdős–Turán–Koksma–Szüsz and 1D Erdős–Turán).** For all integers $N, k, H \ge 1$ and every finite point sequence $x = (\mathbf{x}_1, \dots, \mathbf{x}_N) \in (\mathbb{R}^k)^N$,
>
> <a id="eq-4-3"></a>
> $$
> D_N^{(k)}(x) \le \frac{5 k^2}{H + 1} + \frac{6}{5}\sum_{\substack{\mathbf{h} \in [-H, H]^k \\ \mathbf{h} \ne \mathbf{0}}} \left(\prod_{j=1}^{k} \tilde{w}(h_j)\right) \left|W_{\mathbf{h}}(x)\right|
> \le \frac{5 k^2}{H + 1} + \frac{6}{5}\sum_{\substack{\mathbf{h} \in [-H, H]^k \\ \mathbf{h} \ne \mathbf{0}}} \frac{|W_{\mathbf{h}}(x)|}{r(\mathbf{h})}, \tag{4.3}
> $$
>
> where $\tilde{w}(0) := 1$ and $\tilde{w}(m) := (\pi |m|)^{-1}$ for $m \ne 0$. In particular, for $k = 1$,
>
> <a id="eq-4-4"></a>
> $$
> D_N(x) \le \frac{5}{H + 1} + \frac{12}{5\pi}\sum_{h=1}^{H} \frac{|W_h(x)|}{h}. \tag{4.4}
> $$

*Proof.* If $5 k^2 / (H + 1) \ge 1$, the bound is trivial because $D_N^{(k)}(x) \le 1$. Assume therefore $H + 1 > 5 k^2$. Set $M := \lfloor H/2\rfloor + 1$ so that $2(M - 1) \le H$ and $2 M \ge H + 1 > 5 k^2$, and pick the smoothing radius $\delta := k / M \in (0, 2/5]$. For any torus box $B(\mathbf{a}, \mathbf{L}) = \prod_{j=1}^{k} I(a_j, L_j)$, we bound its signed empirical error $\Delta(\mathbf{a}, \mathbf{L}) := \frac{1}{N}\sum_{n=1}^{N} \mathbf{1}_{B(\mathbf{a}, \mathbf{L})}(x_n) - \prod_{j=1}^{k} L_j$ from above and below.

For the upper bound, let $\mathbf{a}^+$ and $\mathbf{L}^+$ be the expanded box $a_j^+ := a_j - \delta$ and $L_j^+ := \min(1, L_j + 2\delta)$. Whenever $u_j \in [-\delta, \delta]$ (modulo $1$) for every $j$, we have $\mathbf{1}_{I(a_j, L_j)}(y) \le \mathbf{1}_{I(a_j^+, L_j^+)}(y - u_j)$ for all $y \in \mathbb{R}$. Let $G := [-\delta, \delta]^k \bmod 1$ be the good shift region and $G^c$ its complement in $[0, 1)^k$. Integrating $\Delta(\mathbf{a}^+ + \mathbf{u}, \mathbf{L}^+)$ against the product Jackson kernel $\mathcal{J}_M(\mathbf{u}) := \prod_{j=1}^{k} J_M(u_j)$ via iterated one-dimensional integrals gives

$$
\int_{[0,1]^k} \Delta(\mathbf{a}^+ + \mathbf{u}, \mathbf{L}^+)\, \mathcal{J}_M(\mathbf{u})\, d\mathbf{u}
\ge \left(\int_G \mathcal{J}_M\right)\!\left(\Delta(\mathbf{a}, \mathbf{L}) - \prod_{j=1}^k L_j^+ + \prod_{j=1}^k L_j\right) - \left(\int_{G^c} \mathcal{J}_M\right) D_N^{(k)}(x).
$$

By Lemma [4.1](#lemma-4-1)(2) and a union bound over the $k$ coordinates, the tail mass satisfies

$$
\varepsilon_{\mathrm{tail}} := \int_{G^c} \mathcal{J}_M(\mathbf{u})\, d\mathbf{u} \le k \int_{\delta}^{1 - \delta} J_M(u)\, du \le \frac{k}{12 M^3 \delta^3} = \frac{1}{12 k^2} \le \frac{1}{12},
$$

so $\int_G \mathcal{J}_M = 1 - \varepsilon_{\mathrm{tail}} \ge \frac{11}{12}$. Moreover, telescoping the product difference gives $\prod_j L_j^+ - \prod_j L_j \le \sum_{j=1}^k (L_j^+ - L_j) \le 2 k \delta = \frac{2 k^2}{M}$. On the other hand, expanding $\mathcal{J}_M(\mathbf{u})$ via [(4.1)](#eq-4-1) evaluates the smoothed discrepancy as a trigonometric polynomial supported on $[-H, H]^k \setminus \{\mathbf{0}\}$:

$$
\left|\int_{[0,1]^k} \Delta(\mathbf{a}^+ + \mathbf{u}, \mathbf{L}^+)\, \mathcal{J}_M(\mathbf{u})\, d\mathbf{u}\right|
\le \sum_{\substack{\mathbf{h} \in [-H, H]^k \\ \mathbf{h} \ne \mathbf{0}}} \left(\prod_{j=1}^{k} \left|\widehat{\mathbf{1}}_{I(a_j^+, L_j^+)}(h_j)\right|\right) |W_{\mathbf{h}}(x)|,
$$

using $c_M(h_j) / c_M(0) \le 1$. Since $\left|\int_{a}^{a + L} e(-m t)\, dt\right| = \left|\frac{1 - e(-m L)}{2\pi\mathrm{i} m}\right| \le \frac{1}{\pi |m|}$ for $m \ne 0$ and $= L \le 1$ for $m = 0$, the right-hand side is at most $S_H(x) := \sum_{\mathbf{h} \ne \mathbf{0}} (\prod_j \tilde{w}(h_j)) |W_{\mathbf{h}}(x)|$. Rearranging yields

$$
\Delta(\mathbf{a}, \mathbf{L}) \le \frac{2 k^2}{M} + \frac{1}{1 - \varepsilon_{\mathrm{tail}}}\bigl(S_H(x) + \varepsilon_{\mathrm{tail}}\, D_N^{(k)}(x)\bigr).
$$

For the lower bound on $\Delta(\mathbf{a}, \mathbf{L})$, if some $L_j < 2\delta$, then $-\Delta(\mathbf{a}, \mathbf{L}) \le \prod_j L_j \le 2\delta = \frac{2k}{M} \le \frac{2 k^2}{M}$. Otherwise every $L_j \ge 2\delta$, and repeating the identical argument with the shrunk box $a_j^- := a_j + \delta$, $L_j^- := L_j - 2\delta$ (which satisfies $\mathbf{1}_{I(a_j^-, L_j^-)}(y - u_j) \le \mathbf{1}_{I(a_j, L_j)}(y)$ for $u_j \in [-\delta, \delta]$) yields the symmetric upper bound for $-\Delta(\mathbf{a}, \mathbf{L})$.

Taking the supremum over all $(\mathbf{a}, \mathbf{L})$ produces the bootstrap inequality

$$
D_N^{(k)}(x) \le \frac{2 k^2}{M} + \frac{1}{1 - \varepsilon_{\mathrm{tail}}} S_H(x) + \frac{\varepsilon_{\mathrm{tail}}}{1 - \varepsilon_{\mathrm{tail}}} D_N^{(k)}(x).
$$

Since $\varepsilon_{\mathrm{tail}} \le 1/12$, subtracting $\frac{\varepsilon_{\mathrm{tail}}}{1 - \varepsilon_{\mathrm{tail}}} D_N^{(k)}(x)$ gives $(1 - 2\varepsilon_{\mathrm{tail}}) D_N^{(k)}(x) \le (1 - \varepsilon_{\mathrm{tail}})\frac{2 k^2}{M} + S_H(x)$, and dividing by $1 - 2\varepsilon_{\mathrm{tail}} \ge 5/6$ yields

$$
D_N^{(k)}(x) \le \frac{6}{5}\cdot \frac{2 k^2}{M} + \frac{6}{5} S_H(x) \le \frac{5 k^2}{H + 1} + \frac{6}{5} S_H(x),
$$

using $M \ge (H + 1)/2$ so $\frac{12}{5 M} \le \frac{24}{5(H + 1)} \le \frac{5}{H + 1}$. The second inequality in [(4.3)](#eq-4-3) follows from $\pi |m| \ge |m|$, and [(4.4)](#eq-4-4) follows at $k = 1$ by symmetry $|W_{-h}(x)| = |W_h(x)|$. $\square$

<a id="lemma-4-3"></a>
> **Lemma 4.3 (Koksma sharpness inequality).** For every integer $N \ge 1$ and every finite real sequence $x = (x_1, \dots, x_N) \in \mathbb{R}^N$, $|W_1(x)| \le 2\pi D_N(x)$.

*Proof.* Let $F_N(t) := \frac{1}{N}\#\{n : \{x_n\} < t\}$ be the empirical distribution function on $[0, 1]$. For every $r \in [0, 1)$, direct integration gives $2\pi\mathrm{i} \int_0^1 \mathbf{1}_{r < t}\, e(t)\, dt = 2\pi\mathrm{i} \int_r^1 e(t)\, dt = 1 - e(r)$, while integration by parts gives $2\pi\mathrm{i} \int_0^1 t\, e(t)\, dt = 1$. Averaging over $r = \{x_n\}$ ($1 \le n \le N$) and subtracting yields the exact identity

$$
W_1(x) = \frac{1}{N}\sum_{n=1}^{N} e(\{x_n\}) = -2\pi\mathrm{i} \int_0^1 \bigl(F_N(t) - t\bigr)\, e(t)\, dt.
$$

Since $|F_N(t) - t| \le D_N(x)$ and $|e(t)| = 1$ for all $t \in [0, 1]$, taking norms gives $|W_1(x)| \le 2\pi D_N(x)$. $\square$

<a id="sec-5"></a>
## 5. Multi-Base Discrepancy, Gaussian CLT, and Sharp Chaining

We now prove Theorem [1.2](#theorem-1-2) in three stages: transferring Theorem [1.1](#theorem-1-1) to integer bases $b \in \{2, \dots, B\}$, establishing $L^1$ convergence and the complex Gaussian CLT moments, and proving the sharp $O(N^{-1/2})$ expected discrepancy via fourth-moment dyadic chaining.

<a id="sec-5-1"></a>
### 5.1. Base transfer, second moments, and $L^1$ convergence for $N = o(\sqrt{\log B})$

Suppose $\alpha \in \mathbb{R}$ admits a uniform polynomial Weyl bound with positive constants $C, c > 0$, height exponent $\eta \in (0, 1]$, and threshold $B_0 \ge 2$: for all $B \ge B_0$ and all $P \in \mathbb{Z}[X]$ with $1 \le \deg P \le \log B$ and nonconstant height $\le B^\eta$, $B^{-1}|\sum_{t=1}^B e(\alpha P(t))| \le C \exp(-c\log B / (\deg P)^2)$. By Theorem [1.1](#theorem-1-1), every $\alpha$ of finite irrationality type $\tau \ge 2$ satisfies this with $B_0 = 2$, $c = c_\tau$, and $\eta = 1/(32\lceil\tau\rceil)$ (and with $c = 2^{-30}$, $\eta = 1/10000$ for $\tau = 711/100$). Define the effective off-diagonal base-ensemble error

<a id="eq-5-1"></a>
$$
\varepsilon_{B, N} := (2 C + 2) \exp\!\left(-\frac{\min(c, 1)\log B}{N^2}\right). \tag{5.1}
$$

<a id="lemma-5-1"></a>
> **Lemma 5.1 (Base transfer and Weyl second moment).** For all integers $B \ge B_0$ and $1 \le N \le \log B$:
>
> 1. For every $P \in \mathbb{Z}[X]$ with $1 \le \deg P \le N$ and nonconstant height $\le B^\eta$, $\bigl|\mathbb{E}_b[e(\alpha P(b))]\bigr| \le \varepsilon_{B, N}$.
>
> 2. For every nonzero integer $h$ with $|h| \le B^\eta$, $\mathbb{E}_b\bigl[|W_{b,h}(\alpha; N)|^2\bigr] \le \frac{1}{N} + \varepsilon_{B, N}$.
>
> 3. For every integer $1 \le H \le B^\eta$,
>   <a id="eq-5-2"></a>
>   $$
>   \mathbb{E}_b\bigl[D_N(b; \alpha)\bigr] \le \frac{5}{H + 1} + \frac{12}{5\pi}(1 + \log H)\sqrt{\frac{1}{N} + \varepsilon_{B, N}}. \tag{5.2}
>   $$

*Proof.* For (1), separating the single term $b = 1$ gives $|\sum_{b=2}^{B} e(\alpha P(b))| \le |\sum_{t=1}^{B} e(\alpha P(t))| + 1$. Dividing by $B - 1 \ge B/2$ and using $\deg P \le N$ together with $B^{-1} = \exp(-\log B) \le \exp(-\min(c, 1)\log B / N^2)$ yields

$$
\bigl|\mathbb{E}_b[e(\alpha P(b))]\bigr| \le 2 C \exp\!\left(-\frac{c\log B}{(\deg P)^2}\right) + \frac{2}{B} \le (2 C + 2)\exp\!\left(-\frac{\min(c, 1)\log B}{N^2}\right) = \varepsilon_{B, N}.
$$

For (2), expand $|W_{b,h}(\alpha; N)|^2 = N^{-2}\sum_{n, n'=0}^{N-1} e(\alpha h(b^n - b^{n'}))$. The $N$ diagonal terms $n = n'$ equal $1$, contributing $1/N$. For every off-diagonal pair $n \ne n'$, the polynomial $P(X) = h(X^n - X^{n'})$ has degree $\max(n, n') \in [1, N - 1]$ and nonconstant coefficient height $|h| \le B^\eta$, so (1) bounds its base average by $\varepsilon_{B, N}$, giving $\mathbb{E}_b[|W_{b,h}|^2] \le 1/N + \varepsilon_{B, N}$.

For (3), average Theorem [4.2](#theorem-4-2) [(4.4)](#eq-4-4) over $b \in \{2, \dots, B\}$, apply Cauchy–Schwarz $\mathbb{E}_b[|W_{b,h}|] \le (\mathbb{E}_b[|W_{b,h}|^2])^{1/2}$ to each $1 \le h \le H$, substitute (2), and bound $\sum_{h=1}^{H} 1/h \le 1 + \log H$. $\square$

*Proof of Theorem [1.2](#theorem-1-2)(1).* Suppose $N_t, B_t \to \infty$ with $N_t^2 / \log B_t \to 0$. Then $\log B_t / N_t^2 \to \infty$, so $\varepsilon_{B_t, N_t} \to 0$ and eventually $1 \le N_t \le \log B_t$. Choose $H_t := \lfloor\min(N_t, \varepsilon_{B_t, N_t}^{-1/4}, B_t^\eta)\rfloor$. Then $H_t \to \infty$, $1 \le H_t \le B_t^\eta$, and $(1 + \log H_t)\sqrt{1/N_t + \varepsilon_{B_t, N_t}} \le (1 + \log N_t) N_t^{-1/2} + (1 + \frac{1}{4}\log(\varepsilon_{B_t, N_t}^{-1}))\varepsilon_{B_t, N_t}^{1/2} \to 0$. By [(5.2)](#eq-5-2), $\mathbb{E}_b[D_{N_t}(b; \alpha)] \to 0$, and Markov's inequality $\mathbb{P}_b(D_{N_t} \ge \varepsilon) \le \varepsilon^{-1}\mathbb{E}_b[D_{N_t}]$ gives convergence in probability. $\square$

<a id="sec-5-2"></a>
### 5.2. Mixed moments and the complex Gaussian central limit theorem

To isolate zero-degree cancellations cleanly, introduce the shifted Weyl sum $W^+_{b,h}(\alpha; N) := \frac{1}{N}\sum_{n=1}^{N} e(h b^n \alpha)$, which differs from $W_{b,h}(\alpha; N)$ only at the endpoints $n = 0$ and $n = N$:

<a id="eq-5-3"></a>
$$
\left|W^+_{b,h}(\alpha; N) - W_{b,h}(\alpha; N)\right| \le \frac{2}{N}. \tag{5.3}
$$

For integers $N \ge 1$ and $u, v \ge 0$, let $M_N(u, v)$ count pairs of tuples $(\mathbf{n}, \mathbf{m}) \in \{1, \dots, N\}^u \times \{1, \dots, N\}^v$ that induce identical multisets (equivalently, $\sum_{i=1}^u X^{n_i} = \sum_{j=1}^v X^{m_j}$ in $\mathbb{Z}[X]$).

<a id="proposition-5-2"></a>
> **Proposition 5.2 (Mixed Weyl moments and complex Gaussian CLT).** For all $B \ge B_0$, $1 \le N \le \log B$, $h \in \mathbb{Z} \setminus \{0\}$, and $u, v \ge 0$ satisfying $(u + v)|h| \le B^\eta$,
>
> <a id="eq-5-4"></a>
> $$
> \left|\mathbb{E}_b\!\left[\bigl(\sqrt{N}\, W^+_{b,h}(\alpha; N)\bigr)^u \overline{\bigl(\sqrt{N}\, W^+_{b,h}(\alpha; N)\bigr)^v}\right] - \frac{M_N(u, v)}{N^{(u + v)/2}}\right| \le N^{(u + v)/2}\, \varepsilon_{B, N}. \tag{5.4}
> $$
>
> Consequently, whenever $N_t, B_t \to \infty$ with $N_t^2 \log(2 N_t) / \log B_t \to 0$, both $\sqrt{N_t}\, W^+_{b,h}(\alpha; N_t)$ and $\sqrt{N_t}\, W_{b,h}(\alpha; N_t)$ have mixed moments converging to $\delta_{u,v}\, u!$ for every $h \ne 0$ and all $u, v \ge 0$.

*Proof.* Expanding the $(u + v)$-fold product over $\mathbf{n} \in \{1, \dots, N\}^u$ and $\mathbf{m} \in \{1, \dots, N\}^v$ gives

$$
\bigl(\sqrt{N}\, W^+_{b,h}(\alpha; N)\bigr)^u \overline{\bigl(\sqrt{N}\, W^+_{b,h}(\alpha; N)\bigr)^v}
= N^{-(u + v)/2} \sum_{\mathbf{n}, \mathbf{m}} e\bigl(\alpha P_{\mathbf{n}, \mathbf{m}}(b)\bigr),
$$

where $P_{\mathbf{n}, \mathbf{m}}(X) := h\bigl(\sum_{i=1}^u X^{n_i} - \sum_{j=1}^v X^{m_j}\bigr) \in \mathbb{Z}[X]$. Because every exponent lies in $\{1, \dots, N\}$ and $h \ne 0$, the polynomial $P_{\mathbf{n}, \mathbf{m}}$ is identically zero if and only if the multisets of $\mathbf{n}$ and $\mathbf{m}$ coincide; those $M_N(u, v)$ matching pairs contribute $M_N(u, v) N^{-(u + v)/2}$. Every non-matching pair yields a nonzero polynomial of degree $\in [1, N]$ and nonconstant coefficient height $\le (u + v)|h| \le B^\eta$, whose base average has modulus $\le \varepsilon_{B, N}$ by Lemma [5.1](#lemma-5-1)(1). Summing over at most $N^{u + v}$ off-diagonal pairs yields [(5.4)](#eq-5-4).

Now assume $N_t^2 \log(2 N_t) / \log B_t \to 0$. For any fixed exponent $p > 0$,

$$
N_t^p\, \varepsilon_{B_t, N_t} = (2C + 2)\exp\!\left(p\log N_t - \frac{\min(c, 1)\log B_t}{N_t^2}\right) \to 0
$$

because $\frac{\log B_t}{N_t^2 \log(2 N_t)} \to \infty$. Thus the right-hand side of [(5.4)](#eq-5-4) tends to $0$. Moreover, $M_N(u, v) = 0$ whenever $u \ne v$ (comparing total multiplicity $u$ versus $v$), while for $u = v$ counting injective tuples gives $u!\, N(N - 1)\cdots(N - u + 1) \le M_N(u, u)$, and mapping each matching pair to the set of bijections between fibers gives $M_N(u, u) \le u!\, N^u$. Dividing by $N^u$ gives $M_{N_t}(u, u) / N_t^u \to u!$, proving [(1.6)](#eq-1-6) for $W^+_{b,h}$.

To transfer [(1.6)](#eq-1-6) to the unshifted sum $W_{b,h}$, note first that when $u = v = 0$ both mixed moments equal $1$ identically. Assume now that $u + v \ge 1$ and $N_t \ge 4$ (so $2 N_t^{-1/2} \le 1$), and write $z := \sqrt{N_t}\, W_{b,h}$ and $w := \sqrt{N_t}\, W^+_{b,h}$. By [(5.3)](#eq-5-3), $|z - w| \le 2/\sqrt{N_t}$. Telescoping $z^u \bar{z}^v - w^u \bar{w}^v$ gives

$$
\left|z^u \bar{z}^v - w^u \bar{w}^v\right| \le (u + v)\, |z - w|\, \bigl(|w| + 2 N_t^{-1/2}\bigr)^{u + v - 1} \le \frac{2(u + v)}{\sqrt{N_t}}\, 2^{u + v}\bigl(|w|^{u + v - 1} + 1\bigr).
$$

Averaging over $b$ and applying Cauchy–Schwarz bounds $\mathbb{E}_b[|w|^{u + v - 1}] \le (\mathbb{E}_b[|w|^{2(u + v)}])^{1/2} + 1$, which remains bounded as $t \to \infty$ by the shifted moment limit at $(u + v, u + v)$. Multiplying by $N_t^{-1/2} \to 0$ transfers the limit $\delta_{u,v}\, u!$ to $W_{b,h}$. $\square$

*Proof of Theorem [1.2](#theorem-1-2)(2).* Proposition [5.2](#proposition-5-2) proves [(1.6)](#eq-1-6). For a standard circularly symmetric complex Gaussian $Z = X + \mathrm{i} Y$ ($X, Y$ independent $N(0, 1/2)$ with density $\pi^{-1} e^{-|z|^2}\, d^2z$), polar integration yields $\mathbb{E}[Z^u \bar{Z}^v] = \delta_{u, v} \int_0^\infty r^u e^{-r}\, dr = \delta_{u, v}\, u!$. By [(1.6)](#eq-1-6), every polynomial moment $\mathbb{E}_b[(\operatorname{Re} \sqrt{N_t} W_{b,h})^p (\operatorname{Im} \sqrt{N_t} W_{b,h})^q]$ converges to $\mathbb{E}[X^p Y^q]$, and for any real linear combination $\lambda_1 X + \lambda_2 Y \sim N(0, (\lambda_1^2 + \lambda_2^2)/2)$ the even moments $(2k - 1)!! (\frac{\lambda_1^2 + \lambda_2^2}{2})^k$ satisfy Carleman's condition $\sum_{k=1}^\infty m_{2k}^{-1/(2k)} = \infty$. By the method of moments [[7](#ref-billingsley1995), Theorem 30.2] and the Cramér–Wold device, $\sqrt{N_t}\, W_{b,h}(\alpha; N_t)$ converges in distribution to $Z$. $\square$

<a id="sec-5-3"></a>
### 5.3. Joint $r$-tuple box discrepancy, fourth moments, and dyadic chaining

To remove the logarithmic factor in [(5.2)](#eq-5-2) and achieve the sharp $O(N^{-1/2})$ scale of Theorem [1.2](#theorem-1-2)(3), we bound the fourth moment of centered shifted arc frequencies and apply dyadic chaining. Define the shifted arc indicator $I_{b, n}(a, L) := \mathbf{1}_{I(a, L)}(b^n \alpha)$ and the centered empirical arc error

$$
E_N(b; a, L) := \frac{1}{N}\sum_{n=1}^{N} \bigl(I_{b, n}(a, L) - L\bigr).
$$

<a id="lemma-5-3"></a>
> **Lemma 5.3 (Joint $r$-tuple box discrepancy and fourth moment).** Let $B \ge B_0$, $1 \le N \le \log B$, and $1 \le H \le B^\eta$.
>
> 1. *Joint $r$-tuple box discrepancy:* For every $r \ge 1$, every injective map $e : \{1, \dots, r\} \to \{1, \dots, N\}$, and any arcs $I(a_j, L_j)$ ($L_j \in [0, 1]$),
>   <a id="eq-5-5"></a>
>   $$
>   \left|\mathbb{E}_b\!\left[\prod_{j=1}^{r} I_{b, e_j}(a_j, L_j)\right] - \prod_{j=1}^{r} L_j\right|
>   \le \frac{5 r^2}{H + 1} + \frac{6}{5}(3 + 2\log H)^r\, \varepsilon_{B, N}. \tag{5.5}
>   $$
>
> 2. *Centered fourth moment:* For every $a \in \mathbb{R}$ and $L \in [0, 1]$,
>   <a id="eq-5-6"></a>
>   $$
>   \mathbb{E}_b\bigl[E_N(b; a, L)^4\bigr] \le \frac{3 L^2}{N^2} + \frac{L}{N^3} + 16\left(\frac{80}{H + 1} + \frac{6}{5}(3 + 2\log H)^4\, \varepsilon_{B, N}\right). \tag{5.6}
>   $$

*Proof.* For (1), apply Theorem [4.2](#theorem-4-2) [(4.3)](#eq-4-3) to the point sequence $b \mapsto (b^{e_1}\alpha, \dots, b^{e_r}\alpha) \in \mathbb{R}^r$ indexed by $b \in \{2, \dots, B\}$. For every nonzero frequency $\mathbf{h} \in [-H, H]^r \setminus \{\mathbf{0}\}$, injectivity of $j \mapsto e_j$ ensures that the polynomial $P_{\mathbf{h}}(X) := \sum_{j=1}^{r} h_j X^{e_j}$ is nonzero of degree $\in [1, N]$ and nonconstant coefficient height $\le H \le B^\eta$, so its base average has modulus $\le \varepsilon_{B, N}$ by Lemma [5.1](#lemma-5-1)(1). Moreover, the hyperbolic weight sum satisfies

<a id="eq-5-7"></a>
$$
\sum_{\substack{\mathbf{h} \in [-H, H]^r \\ \mathbf{h} \ne \mathbf{0}}} \frac{1}{r(\mathbf{h})} \le \left(1 + 2\sum_{h=1}^{H} \frac{1}{h}\right)^r \le (3 + 2\log H)^r. \tag{5.7}
$$

Substituting both bounds into [(4.3)](#eq-4-3) proves [(5.5)](#eq-5-5).

For (2), write $\Delta_4 := \frac{80}{H + 1} + \frac{6}{5}(3 + 2\log H)^4 \varepsilon_{B, N}$. Expanding the fourth power gives

$$
E_N(b; a, L)^4 = \frac{1}{N^4}\sum_{\mathbf{t} \in \{1, \dots, N\}^4} \sum_{S \subseteq \{1, 2, 3, 4\}} (-L)^{4 - |S|} \prod_{n \in t(S)} I_{b, n}(a, L),
$$

where we used idempotence $I_{b, n}(a, L)^m = I_{b, n}(a, L)$ to collapse repeated indices inside the image $t(S) = \{t_i : i \in S\}$. Taking $\mathbb{E}_b$ and replacing $\mathbb{E}_b\bigl[\prod_{n \in t(S)} I_{b, n}\bigr]$ by the independent Bernoulli expectation $L^{|t(S)|}$ incurs an error at most $\Delta_4$ for each of the $16$ subsets $S$ (by (1) with $r = |t(S)| \le 4$, noting $5 r^2 \le 80$ and $S = \emptyset$ has zero error). Since $|-L|^{4 - |S|} \le 1$, each tuple $\mathbf{t}$ satisfies

$$
\mathbb{E}_b\!\left[\prod_{i=1}^{4} \bigl(I_{b, t_i}(a, L) - L\bigr)\right] \le \operatorname{bern}_4(\mathbf{t}, L) + 16\Delta_4,
$$

where $\operatorname{bern}_4(\mathbf{t}, L) := \sum_{S \subseteq \{1,2,3,4\}} (-L)^{4 - |S|} L^{|t(S)|}$ is the exact fourth-moment expectation for independent $\mathrm{Bernoulli}(L)$ random variables. If any index $t_i$ occurs as a singleton in $\mathbf{t}$, pairing subsets $S$ with $S \triangle \{i\}$ cancels $\operatorname{bern}_4(\mathbf{t}, L) = 0$. The remaining tuples fall into two classes:

- *Constant tuples* ($t_1 = t_2 = t_3 = t_4$, $N$ choices): $\operatorname{bern}_4(\mathbf{t}, L) = L(1 - L)^4 + (1 - L) L^4 = L - L^2(3(L - 1)^2 + 1) \le L$.

- *Paired tuples* (two distinct values each appearing twice, $3 N(N - 1)$ choices across the $3$ pairings $(12)(34)$, $(13)(24)$, $(14)(23)$): $\operatorname{bern}_4(\mathbf{t}, L) = L^2(1 - L)^2 \le L^2$.

Summing over all $\mathbf{t} \in \{1, \dots, N\}^4$ yields $\sum_{\mathbf{t}} \operatorname{bern}_4(\mathbf{t}, L) \le 3 N^2 L^2 + N L$, and dividing by $N^4$ gives [(5.6)](#eq-5-6). $\square$

*Proof of Theorem [1.2](#theorem-1-2)(3).* For each $b \ge 2$ and integer dyadic depth $J \ge 1$, define the level $j$ dyadic maximum

$$
M_j(b) := \max_{0 \le r < 2^j} \left|E_N\bigl(b;\, r/2^j,\, 2^{-j}\bigr)\right| \qquad (1 \le j \le J).
$$

We claim that for every $b \ge 2$, $N \ge 1$, and $J \ge 1$,

<a id="eq-5-8"></a>
$$
D_N(b; \alpha) \le \frac{2}{N} + \frac{2}{2^J} + 2\sum_{j=1}^{J} M_j(b). \tag{5.8}
$$

Indeed, replacing the orbit $\{b^n\alpha\}_{0 \le n < N}$ by $\{b^n\alpha\}_{1 \le n \le N}$ alters every interval count by at most $2/N$. For any interval $[u, v) \subseteq [0, 1]$, we have $E_N(b; u, v - u) = E_N(b; 0, v) - E_N(b; 0, u)$. To bound $|E_N(b; 0, w)|$ for any endpoint $w \in [0, 1]$, note first that at $w = 1$ we have $I(0, 1) = \mathbb{R}$ and hence $E_N(b; 0, 1) = 0$ identically. For $w \in [0, 1)$, set $m := \lfloor 2^J w\rfloor \in \{0, \dots, 2^J - 1\}$, so $0 \le m/2^J \le w < (m + 1)/2^J \le 1$ and $|w - m/2^J| \le 2^{-J}$. Monotonicity of the empirical count on $[0, w)$ relative to $[0, m/2^J)$ and $[0, (m + 1)/2^J)$ incurs at most $2^{-J}$ per endpoint. Expanding $m = \sum_{j=1}^J \varepsilon_j 2^{J - j}$ ($\varepsilon_j \in \{0, 1\}$) decomposes $[0, m/2^J)$ into a disjoint union of at most one dyadic interval $[r_j/2^j, (r_j + 1)/2^j)$ per level $1 \le j \le J$, so additivity of $E_N(b; \cdot, \cdot)$ on adjacent arcs yields $|E_N(b; 0, m/2^J)| \le \sum_{j=1}^J M_j(b)$ (and likewise for $(m + 1)/2^J$, or $0$ when $m + 1 = 2^J$). Combining both endpoints yields [(5.8)](#eq-5-8).

Now assume $N_t, B_t \to \infty$ with $N_t^2 \log(2 N_t) / \log B_t \to 0$. For sufficiently large $t$, set $H_t := N_t^4 \le B_t^\eta$ (since $4\log N_t \le \eta\log B_t$ eventually), choose $J_t := \lceil\frac{1}{2}\log_2 N_t\rceil$ (so $\sqrt{N_t} \le 2^{J_t} < 2\sqrt{N_t}$), and note that eventually $16 \cdot \frac{6}{5}(3 + 2\log H_t)^4 \varepsilon_{B_t, N_t} \le 1 / N_t^4$. For every level $1 \le j \le J_t$, Jensen's inequality (Lemma [3.1](#lemma-3-1)(1) with $k = 4$) and Lemma [5.3](#lemma-5-3)(2) at $L = 2^{-j}$ give

$$
\begin{aligned}
\mathbb{E}_b\bigl[M_j(b)\bigr] &\le \left(\mathbb{E}_b\bigl[M_j(b)^4\bigr]\right)^{1/4}
\le \left(\sum_{r=0}^{2^j - 1} \mathbb{E}_b\bigl[E_{N_t}(b;\, r/2^j,\, 2^{-j})^4\bigr]\right)^{1/4} \\
&\le \left(2^j \left(\frac{3 \cdot 2^{-2j}}{N_t^2} + \frac{2^{-j}}{N_t^3} + \frac{1280}{N_t^4} + \frac{1}{N_t^4}\right)\right)^{1/4}.
\end{aligned}
$$

Using $(x + y + z)^{1/4} \le x^{1/4} + y^{1/4} + z^{1/4}$, $2^j \le 2\sqrt{N_t}$ (so $2^j / N_t^4 \le 2 N_t^{-7/2}$), and summing the geometric series over $1 \le j \le J_t$,

$$
\sum_{j=1}^{J_t} \mathbb{E}_b\bigl[M_j(b)\bigr]
\le \frac{3^{1/4}}{\sqrt{N_t}}\sum_{j=1}^{J_t} 2^{-j/4} + \frac{J_t}{N_t^{3/4}} + \frac{(2562)^{1/4}\, J_t}{N_t^{7/8}}.
$$

Since $\sum_{j=1}^\infty 2^{-j/4} = \frac{1}{2^{1/4} - 1} < 5.3$ and $J_t / N_t^{1/4} \to 0$, taking expectations in [(5.8)](#eq-5-8) gives, for all sufficiently large $t$,

$$
\mathbb{E}_b\bigl[D_{N_t}(b; \alpha)\bigr] \le \frac{2}{N_t} + \frac{2}{\sqrt{N_t}} + 2\left(\frac{3^{1/4}\cdot 5.3}{\sqrt{N_t}} + \frac{1}{\sqrt{N_t}}\right) \le \frac{100}{\sqrt{N_t}}.
$$

Finally, sharpness of the $N_t^{-1/2}$ scale follows from Lemma [4.3](#lemma-4-3), which gives

$$
\sqrt{N_t}\, D_{N_t}(b; \alpha) \ge \frac{1}{2\pi}\bigl|\sqrt{N_t}\, W_{b,1}(\alpha; N_t)\bigr|.
$$

Taking expectations and applying Theorem [1.2](#theorem-1-2)(2) together with uniform integrability from bounded second moments shows that the right-hand expectation converges to $(2\pi)^{-1}\mathbb{E}[|Z|] = (4\sqrt{\pi})^{-1}$. $\square$

Table [2](#tab-2) summarizes the hierarchy of base-ensemble laws proved in Sections [5](#sec-5) and [6](#sec-6).

<a id="tab-2"></a>

**Table 2.** Hierarchy of multi-base statistical laws for any $\alpha$ of finite irrationality type $\tau \ge 2$.

| Growth Window | Statistical Law (over $b \in \{2, \dots, B\}$) | Reference |
| --- | --- | --- |
| $N = o(\sqrt{\log B})$ | $\mathbb{E}_b[D_N(b;\alpha)] \to 0$ and $D_N(b;\alpha) \to 0$ in probability | Theorem [1.2](#theorem-1-2)(1) |
| $N^2\log(2N) = o(\log B)$ | $\sqrt{N}\, W_{b,h}(\alpha; N) \Rightarrow N_{\mathbb{C}}(0, 1)$, moments $\to \delta_{u,v} u!$ | Theorem [1.2](#theorem-1-2)(2) |
| $N^2\log(2N) = o(\log B)$ | Sharp expected discrepancy $\mathbb{E}_b[D_N(b;\alpha)] \le 100/\sqrt{N}$ | Theorem [1.2](#theorem-1-2)(3) |
| $N^2\log(2N) = o(\log B)$ | Pairwise distinct digits (error $\le N^{-A}$); exact TV $1 - m/b^k$ | Theorem [1.3](#theorem-1-3)(1) |
| $N^2\log(2N) = o(\log B)$ | Simultaneous $a$-bin word normality for $1 \le k \le K_t$ | Theorem [1.3](#theorem-1-3)(2) |

<a id="sec-6"></a>
## 6. Two-Resolution Simultaneous Word-Frequency Laws

We now prove Theorem [1.3](#theorem-1-3), establishing both the fine-alphabet sparsity (pairwise distinct initial $N$ digits and exact word-law TV distance) and simultaneous coarse-bin word normality on the same $1 - o(1)$ ensemble of bases. Figure [2](#fig-2) illustrates the sharp $O(N^{-1/2})$ discrepancy scale alongside this two-resolution dichotomy.

<a id="fig-2"></a>

<p align="center">
  <img src="figures/two-resolution-words.svg" alt="Figure 2: Sharp O(N^-1/2) discrepancy scale and two-resolution word laws" width="760">
</p>

**Figure 2.** Left: under $N^2\log(2N) = o(\log B)$, dyadic fourth-moment chaining pins down $\mathbb{E}_b[D_N(b;\alpha)] \le 100/\sqrt{N}$, matching the Koksma–CLT lower bound up to an explicit constant. Right: on the same $1 - o(1)$ ensemble of bases, fine base $b$ digits are pairwise distinct (giving exact word-law TV distance $1 - (N-k+1)/b^k$) while coarse $a$-bin words satisfy simultaneous asymptotic normality up to length $\lfloor(\frac{1}{2}-\gamma)\log N/\log\log(N+3)\rfloor$.

<a id="sec-6-1"></a>
### 6.1. Fejér lower bound, pairwise distinct digits, and exact TV distance

For an integer $H \ge 1$, recall the normalized Fejér kernel [[15](#ref-fejer1904), [16](#ref-fejer1916)]

<a id="eq-6-1"></a>
$$
K_H(x) := \left(\frac{|F_H(x)|}{H}\right)^2 = \sum_{|r| \le H - 1} \frac{H - |r|}{H^2}\, e(r x). \tag{6.1}
$$

<a id="lemma-6-1"></a>
> **Lemma 6.1 (Fejér lower bound and duplicate-digit fraction).** 1. For every integer $H \ge 1$ and every $x \in \mathbb{R}$ with $\|x\| \le 1/(2H)$, we have $K_H(x) \ge 4/\pi^2$.
>
> 2. Under the uniform Weyl hypotheses of Section [5](#sec-5), for all $B \ge B_0$, $1 \le N \le \log B$, and $1 \le H \le B^\eta$,
>   <a id="eq-6-2"></a>
>   $$
>   \mathbb{P}_b\bigl(d_1(b; \alpha), \dots, d_N(b; \alpha) \text{ not pairwise distinct}\bigr)
>   \le \frac{2 H}{B - 1} + \frac{\pi^2}{8} N^2 \left(\frac{1}{H} + \varepsilon_{B, N}\right). \tag{6.2}
>   $$

*Proof.* For (1), shift $x$ by an integer to $u \in [-1/(2H), 1/(2H)]$ with $|u| = \|x\|$. If $u = 0$, then $K_H(0) = 1 \ge 4/\pi^2$. If $u \ne 0$, then $0 < |H u| \le 1/2$ gives $\|H u\| = H |u|$, so Lemma [3.1](#lemma-3-1)(2) yields $|1 - e(H u)| \ge 4 H |u|$, while $|1 - e(u)| = 2|\sin(\pi u)| \le 2\pi |u|$. Hence

$$
K_H(x) = \frac{|1 - e(H u)|^2}{H^2 |1 - e(u)|^2} \ge \left(\frac{4 H |u|}{2\pi H |u|}\right)^2 = \frac{4}{\pi^2}.
$$

For (2), exclude the at most $2H$ bases $b \in \{2, \dots, B\}$ with $b < 2H$, contributing at most $2H / (B - 1)$. Suppose $b \ge 2H$ has a digit collision $d_{i+1}(b; \alpha) = d_{j+1}(b; \alpha)$ for some $0 \le i < j < N$. By definition of $d_{n+1}(b; \alpha) = \lfloor b\{b^n\alpha\}\rfloor$, both $\{b^i\alpha\}$ and $\{b^j\alpha\}$ lie in the same interval $[d/b, (d+1)/b)$, so

$$
\bigl\|\alpha (b^i - b^j)\bigr\| \le \bigl|\{b^i\alpha\} - \{b^j\alpha\}\bigr| \le \frac{1}{b} \le \frac{1}{2 H}.
$$

By (1), $K_H(\alpha(b^i - b^j)) \ge 4/\pi^2$. Expanding $K_H$ via [(6.1)](#eq-6-1) and averaging over $b \in \{2, \dots, B\}$, the $r = 0$ term equals $1/H$, while every $r \in [-(H-1), H-1] \setminus \{0\}$ gives a polynomial $r(X^i - X^j)$ of degree $j \in [1, N - 1]$ and height $|r| \le H \le B^\eta$, whose base average has modulus $\le \varepsilon_{B, N}$ by Lemma [5.1](#lemma-5-1)(1). Since $\sum_{|r| < H} (H - |r|)/H^2 = 1$, we obtain

$$
\mathbb{E}_b\bigl[K_H\bigl(\alpha(b^i - b^j)\bigr)\bigr] \le \frac{1}{H} + \varepsilon_{B, N}.
$$

By Markov's inequality, for each fixed pair $0 \le i < j < N$ the fraction of bases $b \ge 2H$ with $d_{i+1}(b) = d_{j+1}(b)$ is at most $(\pi^2/4)(1/H + \varepsilon_{B, N})$. Summing over all $\binom{N}{2} \le N^2 / 2$ pairs yields [(6.2)](#eq-6-2). $\square$

*Proof of Theorem [1.3](#theorem-1-3)(1).* Fix $A \in \mathbb{N}$. Under $N_t^2\log(2 N_t) / \log B_t \to 0$, setting $H_t := N_t^{A + 4}$, for all sufficiently large $t$ we have $N_t \ge 16$, $N_t^{2A + 8} \le B_t^\eta$, and $N_t^{A + 4} \varepsilon_{B_t, N_t} < 1$. Then $H_t \le B_t^\eta$, $2 H_t / (B_t - 1) \le 4 H_t / B_t \le 4 H_t / N_t^{2A+8} = 4 N_t^{-A-4} \le \frac{1}{2} N_t^{-A}$, and $(\pi^2/8) N_t^2 (1/H_t + \varepsilon_{B_t, N_t}) \le 2 N_t^2 \cdot 2 N_t^{-A-4} \le \frac{1}{2} N_t^{-A}$ (using $\pi \le 4$ and $N_t^2 \ge 256 > 8$). Substituting into [(6.2)](#eq-6-2) proves [(1.8)](#eq-1-8).

For the exact TV formula [(1.9)](#eq-1-9), suppose $d_1(b; \alpha), \dots, d_N(b; \alpha)$ are pairwise distinct ($b \ge 2$). Then $N \le b$, so for any $1 \le k \le N$, $m := N - k + 1 \le N \le b \le b^k$. Moreover, the $m$ overlapping length $k$ words $w_n = (d_{n+1}, \dots, d_{n+k})$ ($0 \le n < m$) have pairwise distinct initial letters $d_{n+1}$, hence are pairwise distinct. Partitioning $\{0, \dots, b - 1\}^k$ into the $m$ occupied words (where $\widehat{\mu}_{b,N,k}(w) = 1/m \ge 1/b^k$) and the $b^k - m$ unoccupied words (where $\widehat{\mu}_{b,N,k}(w) = 0$) gives

$$
\frac{1}{2}\sum_{w \in \{0, \dots, b-1\}^k} \left|\widehat{\mu}_{b,N,k}(w) - \frac{1}{b^k}\right|
= \frac{1}{2}\left(m\left(\frac{1}{m} - \frac{1}{b^k}\right) + (b^k - m)\frac{1}{b^k}\right) = 1 - \frac{m}{b^k}.
$$

$\square$

<a id="sec-6-2"></a>
### 6.2. $k$-dimensional orbit discrepancy and simultaneous coarse-bin normality

For $1 \le k \le N$, set $m := N - k + 1$ and define the $k$-dimensional consecutive orbit $\mathbf{x}^{(k)}(b) = \bigl(\mathbf{x}_0^{(k)}(b), \dots, \mathbf{x}_{m-1}^{(k)}(b)\bigr) \in (\mathbb{R}^k)^m$ with coordinates $x^{(k)}_{n, j}(b) := b^{n + j}\alpha$ ($0 \le n < m$, $0 \le j < k$).

<a id="lemma-6-2"></a>
> **Lemma 6.2 (Coarse-bin preimage box and $k$-dimensional orbit discrepancy).** 1. For all integers $a, b \ge 2$, $1 \le k \le N$, and every coarse-bin word $w \in \{0, \dots, a - 1\}^k$,
>   <a id="eq-6-3"></a>
>   $$
>   \left|\widehat{\nu}_{b,N,a,k}(w) - a^{-k}\right| \le D_{N - k + 1}^{(k)}\bigl(\mathbf{x}^{(k)}(b)\bigr) + \frac{k}{b}. \tag{6.3}
>   $$
>
> 2. Under the uniform Weyl hypotheses of Section [5](#sec-5), for all $B \ge B_0$, $1 \le k \le N \le \log B$, and $H \ge 1$ with $2 H \le B^\eta$,
>   <a id="eq-6-4"></a>
>   $$
>   \mathbb{E}_b\!\left[D_{N - k + 1}^{(k)}\bigl(\mathbf{x}^{(k)}(b)\bigr)\right]
>   \le \frac{5 k^2}{H + 1} + \frac{6}{5}(3 + 2\log H)^k \sqrt{\frac{1}{N - k + 1} + \varepsilon_{B, N}}. \tag{6.4}
>   $$

*Proof.* For (1), fix $n \in \{0, \dots, m - 1\}$ and $j \in \{0, \dots, k - 1\}$. By definition, $\tilde{d}_{n+j+1} = w_j$ holds if and only if $w_j b \le a d_{n+j+1} < (w_j + 1)b$, which is equivalent to the integer range $\lceil w_j b / a\rceil \le d_{n+j+1} < \lceil (w_j + 1) b / a\rceil$. Since $d_{n+j+1} = \lfloor b\{b^{n+j}\alpha\}\rfloor$, the exact preimage of coarse bin $w_j$ on $[0, 1)$ is the half-open interval

$$
I_j := \left[\frac{\lceil w_j b / a\rceil}{b},\; \frac{\lceil (w_j + 1) b / a\rceil}{b}\right) \subseteq [0, 1).
$$

Its length $L_j := \bigl(\lceil (w_j + 1)b/a\rceil - \lceil w_j b/a\rceil\bigr)/b$ reflects that discrete bin cardinalities can differ by $1$ when $a \nmid b$, and satisfies $|L_j - a^{-1}| < 1/b$ because $x \le \lceil x\rceil < x + 1$. Consequently, the event $\{\tilde{d}_{n+j+1} = w_j \text{ for all } 0 \le j < k\}$ coincides with $\mathbf{x}_n^{(k)}(b) \in \prod_{j=0}^{k-1} I_j \bmod 1$, whose empirical frequency differs from $\prod_{j=0}^{k-1} L_j$ by at most $D_m^{(k)}(\mathbf{x}^{(k)}(b))$. Telescoping the product difference gives $\bigl|\prod_{j=0}^{k-1} L_j - a^{-k}\bigr| \le \sum_{j=0}^{k-1} |L_j - a^{-1}| \le k/b$, proving [(6.3)](#eq-6-3).

For (2), fix any nonzero $\mathbf{h} \in [-H, H]^k \setminus \{\mathbf{0}\}$ and form the nonzero polynomial $Q(X) := \sum_{j=0}^{k-1} h_j X^j$ of degree $\le k - 1$ and height $\le H$. Expanding the second moment of $W_{\mathbf{h}}(\mathbf{x}^{(k)}(b))$ over $b \in \{2, \dots, B\}$ gives

$$
\mathbb{E}_b\bigl[|W_{\mathbf{h}}(\mathbf{x}^{(k)}(b))|^2\bigr]
= \frac{1}{m^2}\sum_{n=0}^{m-1}\sum_{n'=0}^{m-1} \mathbb{E}_b\!\left[e\bigl(\alpha (b^n - b^{n'}) Q(b)\bigr)\right].
$$

The $m$ diagonal pairs $n = n'$ contribute $1/m$. For every off-diagonal pair $n \ne n'$, since $Q \ne 0$, the product polynomial $(X^n - X^{n'}) Q(X)$ is nonzero of degree $\le (m - 1) + (k - 1) = N - 1$ and nonconstant coefficient height $\le 2 H \le B^\eta$, so Lemma [5.1](#lemma-5-1)(1) bounds its base average by $\varepsilon_{B, N}$. Hence $\mathbb{E}_b[|W_{\mathbf{h}}|^2] \le 1/m + \varepsilon_{B, N}$. Averaging Theorem [4.2](#theorem-4-2) [(4.3)](#eq-4-3) over $b \in \{2, \dots, B\}$, applying Cauchy–Schwarz to each frequency, and using [(5.7)](#eq-5-7) yields [(6.4)](#eq-6-4). $\square$

*Proof of Theorem [1.3](#theorem-1-3)(2).* Fix $a \ge 2$, $\gamma \in (0, 1/2)$, and $\delta > 0$, and put $K_t = \lfloor(\frac{1}{2} - \gamma)\log N_t / \log\log(N_t + 3)\rfloor$. Define the aggregated weighted discrepancy

$$
S_t(b) := \sum_{k=1}^{K_t} a^k D_{N_t - k + 1}^{(k)}\bigl(\mathbf{x}^{(k)}(b)\bigr).
$$

Under $N_t^2 \log(2 N_t) / \log B_t \to 0$, eventually $N_t \ge 100$, $2 N_t \le B_t^\eta$, $N_t \varepsilon_{B_t, N_t} < 1$, $\log\log(N_t + 3) \ge \max(2, \gamma^{-1}\log(5a))$, and $(\log N_t)^3 N_t^{-\gamma/4} < \min(1, \delta/2)$. For all $1 \le k \le K_t$, we have $k \le \log N_t \le N_t / 2$ (so $m = N_t - k + 1 \ge N_t / 2$ and $\sqrt{1/m + \varepsilon_{B_t, N_t}} \le 2 N_t^{-1/2}$), and

$$
\log\bigl(a(3 + 2\log N_t)\bigr) \le \log\bigl(5 a \log(N_t + 3)\bigr) \le (1 + \gamma)\log\log(N_t + 3).
$$

Multiplying by $k \le (\frac{1}{2} - \gamma)\log N_t / \log\log(N_t + 3)$ and noting $(\frac{1}{2} - \gamma)(1 + \gamma) \le \frac{1}{2} - \frac{\gamma}{2}$ yields

$$
\bigl(a(3 + 2\log N_t)\bigr)^k \le N_t^{1/2 - \gamma/2} \qquad (1 \le k \le K_t).
$$

Applying Lemma [6.2](#lemma-6-2)(2) with $H_t := N_t$ therefore gives, for each $1 \le k \le K_t$,

$$
a^k \mathbb{E}_b\bigl[D_{N_t - k + 1}^{(k)}(\mathbf{x}^{(k)}(b))\bigr]
\le 5 k^2 \frac{a^k}{N_t + 1} + \frac{12}{5}\bigl(a(3 + 2\log N_t)\bigr)^k N_t^{-1/2}
\le 10 (\log N_t)^2 N_t^{-\gamma/2}.
$$

Summing over $1 \le k \le K_t \le \log N_t$ yields $\mathbb{E}_b[S_t(b)] \le 10 (\log N_t)^3 N_t^{-\gamma/2} \le 10 N_t^{-\gamma/4} \to 0$, while $K_t a^{K_t} / N_t^2 \le (\log N_t)^3 N_t^{-1} \le (\log N_t)^3 N_t^{-\gamma/4} \le \delta / 2$.

Finally, consider any base $b \in \{2, \dots, B_t\}$ violating $\left|\widehat{\nu}_{b,N_t,a,k}(w)/a^{-k} - 1\right| \le \delta$ for some $1 \le k \le K_t$ and $w \in \{0, \dots, a - 1\}^k$. Either $b < N_t^2$ (at most $N_t^2$ bases, fraction $\le N_t^2 / (B_t - 1) \le 2 N_t^{-2} \to 0$ since $N_t^4 \le B_t$ eventually), or $b \ge N_t^2$, in which case Lemma [6.2](#lemma-6-2)(1) gives

$$
\delta < a^k\left|\widehat{\nu}_{b,N_t,a,k}(w) - a^{-k}\right| \le a^k D_{N_t - k + 1}^{(k)}\bigl(\mathbf{x}^{(k)}(b)\bigr) + \frac{k a^k}{b} \le S_t(b) + \frac{\delta}{2},
$$

forcing $S_t(b) \ge \delta / 2$. Applying Markov's inequality to $S_t$ yields

$$
\mathbb{P}_b(\text{bad}) \le \frac{N_t^2}{B_t - 1} + \frac{\mathbb{E}_b[S_t(b)]}{\delta / 2} \le \frac{N_t^2}{B_t - 1} + \frac{20}{\delta} N_t^{-\gamma/4} \longrightarrow 0.
$$

$\square$

**Remark (Extending the coarse-word cutoff via joint boxes).** The coefficient $1/2$ in [(1.10)](#eq-1-10) arises from the $k$-dimensional orbit discrepancy bound of Lemma [6.2](#lemma-6-2)(2). Under the same window $N_t^2\log(2N_t) = o(\log B_t)$, Lemma [5.3](#lemma-5-3)(1) affords a direct variance route reaching $k \le L\log N_t / \log\log(N_t + 3)$ for any fixed $L > 0$: counting fixed torus-bin words (omitting the single $n = 0$ window at cost $\le 1/m$), any pair of disjoint length $k$ windows uses $2k$ distinct positive exponents, so Lemma [5.3](#lemma-5-3)(1) at $H = N_t^4$ yields truncation error $O(k^2/N_t^4)$ and Fourier error $O((3 + 2\log H)^{2k}\varepsilon_{B_t, N_t}) = o(N_t^{-A})$ for every fixed $A$, while the $O(k N_t)$ overlapping pairs contribute $O(k/N_t)$ to the variance of each word frequency. Because $a^{3k} = N_t^{o(1)}$, Chebyshev's inequality and a union bound over all $1 \le k \le L\log N_t/\log\log(N_t + 3)$ and $w \in \{0, \dots, a - 1\}^k$ prove concentration for fixed torus bins; discarding $b < N_t^2$ and applying the one-dimensional case of Lemma [5.3](#lemma-5-3)(1) to the $a$ boundary neighborhoods of width $N_t^{-2}$ transfers the concentration to discrete coarse-bin digits $\tilde{d}_n$.

**Remark (Verification alignment).** The companion Lean 4.36.0 development (`lean/Main.lean`, $4$ cold-built and `leanchecker -v` replayed modules totaling $12{,}312$ lines, $69$ audited endpoints strictly within $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$) formally verifies the analytic, arithmetic, and combinatorial theorems of Sections [2](#sec-2)–[6](#sec-6) unconditionally from `FiniteIrrationalityType`:

- Section [2](#sec-2) (Lemma [2.1](#lemma-2-1)–[2.3](#lemma-2-3) and Proposition [2.4](#proposition-2-4)): verified across `ChebyshevPrimes.lean` and `UniformVMVT.lean`.

- Section [3](#sec-3) (Lemma [3.1](#lemma-3-1)–[3.5](#lemma-3-5), Theorem [3.4](#theorem-3-4), and Theorem [1.1](#theorem-1-1), including the specialization from `FiniteIrrationalityType` at $\tau = 711/100$ giving $c = 2^{-30}$ and height $B^{1/10000}$): verified via `uniform_vmvt`, `uniform_poly_weyl_bound_explicit`, `uniform_poly_weyl_bound`, and `uniform_poly_weyl_bound_zeilberger_zudilin`.

- Section [4](#sec-4) (Theorem [4.2](#theorem-4-2) and Lemma [4.3](#lemma-4-3)): verified via `erdos_turan_koksma`, `erdos_turan_1D`, and `koksma_weyl_lower_bound`.

- Section [5](#sec-5) (the $L^1$/in-probability discrepancy limit, convergence of all mixed moments to $\delta_{u,v}\, u!$, and the expected-discrepancy upper bound $100/\sqrt{N}$ of Theorem [1.2](#theorem-1-2)): verified via `discrepancy_in_probability_of_finite_type`, `clt_moments_of_finite_type`, and `sharp_expected_discrepancy_of_finite_type`.

- Section [6](#sec-6) (Theorem [1.3](#theorem-1-3), including the $K_t$ cutoff of Lemma [6.2](#lemma-6-2)): verified via `pairwise_distinct_digits_of_finite_type`, `exact_word_law_tv_distance`, and `simultaneous_coarse_bin_normality_of_finite_type`.

Three classical external inputs and paper-level deductions complete the concrete applications without entering the Lean axiom audit: (i) Zeilberger and Zudilin's irrationality measure $\mu(\pi) < 7.103206 < 7.11$ [[48](#ref-zeilberger-zudilin2020)] (or [[29](#ref-mahler1953), [35](#ref-salikhov2008), [31](#ref-openai2026)]), together with the finite-denominator minimum argument in Section [1](#sec-1), providing `FiniteIrrationalityType` for $\pi$, and analogous external finite-type bounds for real algebraic irrationals [[11](#ref-bugeaud2012)] and rational logarithms [[4](#ref-baker1966), [28](#ref-liu-jiang-zhang2026)]; (ii) Carleman moment determinacy, Billingsley's method of moments [[7](#ref-billingsley1995), Theorem 30.2], and the Cramér–Wold device upgrading the formally verified mixed-moment convergence [(1.6)](#eq-1-6) to two-dimensional weak convergence to the standard complex Gaussian in Theorem [1.2](#theorem-1-2)(2); and (iii) uniform integrability from bounded second moments together with Koksma's inequality yielding the numerical $\liminf$ lower bound $(4\sqrt{\pi})^{-1}$ in Theorem [1.2](#theorem-1-2)(3).

<a id="sec-references"></a>
## References

<a id="ref-aistleitner-becher-scheerer-slaman2017"></a>
1. Christoph Aistleitner, Verónica Becher, Adrian-Maria Scheerer, and Theodore A. Slaman. On the construction of absolutely normal numbers. *Acta Arith.*, 180(4):333–346, 2017. [doi:10.4064/aa170213-5-8](https://doi.org/10.4064/aa170213-5-8)

<a id="ref-bailey-crandall2001"></a>
2. David H. Bailey and Richard E. Crandall. On the random character of fundamental constant expansions. *Experiment. Math.*, 10(2):175–190, 2001. [doi:10.1080/10586458.2001.10504441](https://doi.org/10.1080/10586458.2001.10504441)

<a id="ref-bailey-crandall2002"></a>
3. David H. Bailey and Richard E. Crandall. Random generators and normal numbers. *Experiment. Math.*, 11(4):527–546, 2002. [doi:10.1080/10586458.2002.10504704](https://doi.org/10.1080/10586458.2002.10504704)

<a id="ref-baker1966"></a>
4. Alan Baker. Linear forms in the logarithms of algebraic numbers. *Mathematika*, 13(2):204–216, 1966. [doi:10.1112/S0025579300003971](https://doi.org/10.1112/S0025579300003971)

<a id="ref-baker1986"></a>
5. Roger C. Baker. *Diophantine Inequalities*. Volume 1 of *London Mathematical Society Monographs. New Series*. Clarendon Press, Oxford University Press, Oxford, 1986.

<a id="ref-becher-heiber-slaman2015"></a>
6. Verónica Becher, Pablo Ariel Heiber, and Theodore A. Slaman. A computable absolutely normal Liouville number. *Math. Comp.*, 84(296):2939–2952, 2015. [doi:10.1090/mcom/2964](https://doi.org/10.1090/mcom/2964)

<a id="ref-billingsley1995"></a>
7. Patrick Billingsley. *Probability and Measure*. *Wiley Series in Probability and Mathematical Statistics*. John Wiley & Sons, New York, 3rd edition, 1995.

<a id="ref-borel1909"></a>
8. Émile Borel. Les probabilités dénombrables et leurs applications arithmétiques. *Rend. Circ. Mat. Palermo*, 27(1):247–271, 1909. [doi:10.1007/BF03019651](https://doi.org/10.1007/BF03019651)

<a id="ref-bourgain2017"></a>
9. Jean Bourgain. On the Vinogradov mean value. *Proc. Steklov Inst. Math.*, 296(1):30–40, 2017. Preprint archived as arXiv:1601.08173 (2016). [doi:10.1134/S0081543817010035](https://doi.org/10.1134/S0081543817010035)

<a id="ref-bourgain-demeter-guth2016"></a>
10. Jean Bourgain, Ciprian Demeter, and Larry Guth. Proof of the main conjecture in Vinogradov's mean value theorem for degrees higher than three. *Ann. of Math. (2)*, 184(2):633–682, 2016. [doi:10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7)

<a id="ref-bugeaud2012"></a>
11. Yann Bugeaud. *Distribution Modulo One and Diophantine Approximation*. Volume 193 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2012. [doi:10.1017/CBO9781139017732](https://doi.org/10.1017/CBO9781139017732)

<a id="ref-chebyshev1852"></a>
12. Pafnuty Lvovich Chebyshev. Mémoire sur les nombres premiers. *J. Math. Pures Appl. (1)*, 17:366–390, 1852. Presented to the St. Petersburg Academy of Sciences in 1850.

<a id="ref-dirichlet1842"></a>
13. Peter Gustav Lejeune Dirichlet. Verallgemeinerung eines Satzes aus der Lehre von den Kettenbrüchen nebst einigen Anwendungen auf die Theorie der Zahlen. *Ber. Verh. Königl. Preuss. Akad. Wiss. Berlin*:93–95, 1842. Reprinted in G. Lejeune Dirichlet's Werke, Vol. 1, Berlin, 1889, pp. 633–638.

<a id="ref-erdos-turan1948"></a>
14. Paul Erdős and Pál Turán. On a problem in the theory of uniform distribution. I, II. *Indag. Math.*, 10:370–378, 406–413, 1948. Also published in Nederl. Akad. Wetensch. Proc. 51 (1948), 1146–1154 and 1262–1269.

<a id="ref-fejer1904"></a>
15. Leopold Fejér. Untersuchungen über Fouriersche Reihen. *Math. Ann.*, 58(1–2):51–69, 1904. [doi:10.1007/BF01447779](https://doi.org/10.1007/BF01447779)

<a id="ref-fejer1916"></a>
16. Leopold Fejér. Über trigonometrische Polynome. *J. Reine Angew. Math.*, 146:53–82, 1916. [doi:10.1515/crll.1916.146.53](https://doi.org/10.1515/crll.1916.146.53)

<a id="ref-ford2002"></a>
17. Kevin Ford. Vinogradov's integral and bounds for the Riemann zeta function. *Proc. Lond. Math. Soc. (3)*, 85(3):565–633, 2002. Electronic version with minor corrections archived as arXiv:1910.08209 (2019). [doi:10.1112/S0024611502013655](https://doi.org/10.1112/S0024611502013655)

<a id="ref-ford-wooley2014"></a>
18. Kevin Ford and Trevor D. Wooley. On Vinogradov's mean value theorem: strongly diagonal behaviour via efficient congruencing. *Acta Math.*, 213(2):199–236, 2014. [doi:10.1007/s11511-014-0119-0](https://doi.org/10.1007/s11511-014-0119-0)

<a id="ref-fukuyama2008"></a>
19. Katusi Fukuyama. The law of the iterated logarithm for discrepancies of $\{\theta^n x\}$. *Acta Math. Hungar.*, 118(1–2):155–170, 2008. [doi:10.1007/s10474-007-6201-8](https://doi.org/10.1007/s10474-007-6201-8)

<a id="ref-harman1998"></a>
20. Glyn Harman. *Metric Number Theory*. Volume 18 of *London Mathematical Society Monographs. New Series*. Clarendon Press, Oxford University Press, Oxford, 1998.

<a id="ref-jackson1911"></a>
21. Dunham Jackson. *Über die Genauigkeit der Annäherung stetiger Funktionen durch ganze rationale Funktionen gegebenen Grades und trigonometrische Summen gegebener Ordnung*. PhD thesis, Georg-August-Universität zu Göttingen, Göttingen, 1911.

<a id="ref-jackson1912"></a>
22. Dunham Jackson. On approximation by trigonometric sums and polynomials. *Trans. Amer. Math. Soc.*, 13(4):491–515, 1912. [doi:10.1090/S0002-9947-1912-1500930-2](https://doi.org/10.1090/S0002-9947-1912-1500930-2)

<a id="ref-kerr-merai-shparlinski2022"></a>
23. Bryce Kerr, László Mérai, and Igor E. Shparlinski. On digits of Mersenne numbers. *Rev. Mat. Iberoam.*, 38(6):1901–1925, 2022. Published online December 2021; preprint arXiv:2001.03380. [doi:10.4171/rmi/1316](https://doi.org/10.4171/rmi/1316)

<a id="ref-koksma1942"></a>
24. Jurjen Ferdinand Koksma. Een algemeene stelling uit de theorie der gelijkmatige verdeeling modulo 1. *Mathematica B (Zutphen)*, 11:7–11, 1942. Volume dated 1942/1943.

<a id="ref-koksma1950"></a>
25. Jurjen Ferdinand Koksma. *Some Theorems on Diophantine Inequalities*. Volume 5 of *Scriptum*. Mathematisch Centrum, Amsterdam, 1950.

<a id="ref-korobov1958"></a>
26. Nikolai Mikhailovich Korobov. Estimates of trigonometric sums and their applications. *Uspekhi Mat. Nauk*, 13(4(82)):185–192, 1958. In Russian.

<a id="ref-kuipers-niederreiter1974"></a>
27. Lauwerens Kuipers and Harald Niederreiter. *Uniform Distribution of Sequences*. *Pure and Applied Mathematics*. Wiley-Interscience, New York, 1974.

<a id="ref-liu-jiang-zhang2026"></a>
28. Jingwen Liu, Kai Jiang, and Pingwen Zhang. Irrationality exponents of logarithms of positive rational numbers. Preprint, arXiv:2610.10192, October 2026. Revised November 2026. [Link](https://arxiv.org/abs/2610.10192)

<a id="ref-mahler1953"></a>
29. Kurt Mahler. On the approximation of $\pi$. *Indag. Math. (Proc.)*, 56:30–42, 1953. Nederl. Akad. Wetensch. Proc. Ser. A 56 = Indag. Math. 15 (1953), 30–42. [doi:10.1016/S1385-7258(53)50005-8](https://doi.org/10.1016/S1385-7258(53)50005-8)

<a id="ref-montgomery1994"></a>
30. Hugh L. Montgomery. *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic Analysis*. Volume 84 of *CBMS Regional Conference Series in Mathematics*. American Mathematical Society, Providence, RI, 1994. [doi:10.1090/cbms/084](https://doi.org/10.1090/cbms/084)

<a id="ref-openai2026"></a>
31. OpenAI. The irrationality exponent of $\pi$ is $2$. Preprint, September 24, GitHub revision `3344da59991ed94f9ba711217b29c1d760badfa6`, 2026. [Link](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf)

<a id="ref-parsell-prendiville-wooley2013"></a>
32. Scott T. Parsell, Sean M. Prendiville, and Trevor D. Wooley. Near-optimal mean value estimates for multidimensional Weyl sums. *Geom. Funct. Anal.*, 23(6):1962–2024, 2013. [doi:10.1007/s00039-013-0242-7](https://doi.org/10.1007/s00039-013-0242-7)

<a id="ref-philipp1975"></a>
33. Walter Philipp. Limit theorems for lacunary series and uniform distribution mod 1. *Acta Arith.*, 26(3):241–251, 1975. [doi:10.4064/aa-26-3-241-251](https://doi.org/10.4064/aa-26-3-241-251)

<a id="ref-rosser-schoenfeld1962"></a>
34. J. Barkley Rosser and Lowell Schoenfeld. Approximate formulas for some functions of prime numbers. *Illinois J. Math.*, 6(1):64–94, 1962. [doi:10.1215/ijm/1255631807](https://doi.org/10.1215/ijm/1255631807)

<a id="ref-salikhov2008"></a>
35. Vladislav Khasanovich Salikhov. On the irrationality measure of $\pi$. *Russian Math. Surveys*, 63(3):570–572, 2008. [doi:10.1070/RM2008v063n03ABEH004543](https://doi.org/10.1070/RM2008v063n03ABEH004543)

<a id="ref-stechkin1975"></a>
36. Sergey Borisovich Stechkin. On mean values of the modulus of a trigonometric sum. *Trudy Mat. Inst. Steklov.*, 134:283–309, 411, 1975. In Russian; English translation in Proc. Steklov Inst. Math. 134 (1977), 321–350.

<a id="ref-szusz1952"></a>
37. Péter Szüsz. On a problem in the theory of uniform distribution. In *Comptes Rendus du Premier Congrès des Mathématiciens Hongrois*, pages 461–472. Akadémiai Kiadó, Budapest, 1952. In Hungarian; presented 1950.

<a id="ref-tao2015"></a>
38. Terence Tao. 254A, Notes 5: Bounding exponential sums and the zeta function. Graduate lecture notes, *What's new*, February 7, 2015. [Link](https://terrytao.wordpress.com/2015/02/07/254a-notes-5-bounding-exponential-sums-and-the-zeta-function/)

<a id="ref-vaaler1985"></a>
39. Jeffrey D. Vaaler. Some extremal functions in Fourier analysis. *Bull. Amer. Math. Soc. (N.S.)*, 12(2):183–216, 1985. [doi:10.1090/S0273-0979-1985-15349-2](https://doi.org/10.1090/S0273-0979-1985-15349-2)

<a id="ref-vinogradov1954"></a>
40. Ivan Matveevich Vinogradov. *The Method of Trigonometrical Sums in the Theory of Numbers*. Interscience Publishers, London and New York, 1954. Translated, revised, and annotated by K. F. Roth and Anne Davenport from Trudy Mat. Inst. Steklov. 23 (1947); see also Selected Works, Springer, Berlin, 1985, doi:10.1007/978-3-642-15086-9.

<a id="ref-vinogradov1958"></a>
41. Ivan Matveevich Vinogradov. A new estimate of the function $\zeta(1 + it)$. *Izv. Akad. Nauk SSSR Ser. Mat.*, 22(2):161–164, 1958. In Russian.

<a id="ref-weyl1916"></a>
42. Hermann Weyl. Über die Gleichverteilung von Zahlen mod. Eins. *Math. Ann.*, 77(3):313–352, 1916. [doi:10.1007/BF01475864](https://doi.org/10.1007/BF01475864)

<a id="ref-wooley2012"></a>
43. Trevor D. Wooley. Vinogradov's mean value theorem via efficient congruencing. *Ann. of Math. (2)*, 175(3):1575–1627, 2012. [doi:10.4007/annals.2012.175.3.12](https://doi.org/10.4007/annals.2012.175.3.12)

<a id="ref-wooley2016"></a>
44. Trevor D. Wooley. The cubic case of the main conjecture in Vinogradov's mean value theorem. *Adv. Math.*, 294:532–561, 2016. [doi:10.1016/j.aim.2016.02.033](https://doi.org/10.1016/j.aim.2016.02.033)

<a id="ref-wooley2019"></a>
45. Trevor D. Wooley. Nested efficient congruencing and relatives of Vinogradov's mean value theorem. *Proc. Lond. Math. Soc. (3)*, 118(4):942–1016, 2019. [doi:10.1112/plms.12204](https://doi.org/10.1112/plms.12204)

<a id="ref-yu2026-baseb"></a>
46. Yin-Kai Yu. The base-*b* irrationality exponent of $\pi$ is one. arXiv:2612.06532 [math.NT], version 1.2.1, December 2026. [doi:10.5281/zenodo.24798489](https://doi.org/10.5281/zenodo.24798489)

<a id="ref-yu2026-ridout"></a>
47. Yin-Kai Yu. Ridout's theorem for $\pi$. arXiv:2612.11441 [math.NT], version 1.1.0, December 2026. [Link](https://arxiv.org/abs/2612.11441)

<a id="ref-zeilberger-zudilin2020"></a>
48. Doron Zeilberger and Wadim Zudilin. The irrationality measure of $\pi$ is at most $7.103205334137\dots$. *Mosc. J. Comb. Number Theory*, 9(4):407–419, 2020. arXiv:1912.06345. [doi:10.2140/moscow.2020.9.407](https://doi.org/10.2140/moscow.2020.9.407)
