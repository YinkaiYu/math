# Can BBP equidistribution force normality?

**Yin-Kai Yu**  
*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026

[PDF Edition](main.pdf) · [Online HTML Reader](https://www.yykspace.com/math/papers/05-bbp-interpolation-normality-barriers/) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)

---

## Abstract

This paper investigates two complementary questions on the Borel normality of $\pi$: what the prime-power residues of a rational digit-extraction head determine, and which base $b$ digit omissions remain compatible with strong Diophantine approximation inequalities. On the positive side, we establish the complete multi-scale modulo $p$ Chinese remainder reciprocity law for the Euler–Beta partial sums $S_K = \sum_{k=0}^K 2^{k+1}/\bigl((2k+1)\binom{2k}{k}\bigr)$ across every odd prime $p > \sqrt{2K+1}$: writing $K = \ell p + d$ ($0 \le d < p$) and $m = (p-1)/2$, the $p$-primary residue stays constant at $p S_K \equiv \bigl(\frac{-1}{p}\bigr) S_{\ell-1} \pmod p$ throughout $0 \le d < m$ and steps across the active prime-crossing zone $m \le d < p$ via a partial binomial sum that closes onto $\bigl(\frac{-1}{p}\bigr) S_\ell$. Pairing this reciprocity law with an exact CRT unit lift across arbitrary tuples of integer bases $(b_1, \dots, b_r)$ and taking the composite exponential-sum estimate of Bourgain and Chang as an external analytic input yields unconditional all-base and cross-base finite-tuple prime-component equidistribution on $\mathbb{T}^r$ (including multiplicatively independent bases such as $2$ and $3$), together with explicit one-prime-deleted conditional cancellation for the Euler–Beta heads $b^n S_{K_b(n)}$ of $\pi$.

On the obstruction side, we pinpoint both the intact-product barrier in rational digit-extraction series and a simultaneous all-base dimension-one Diophantine barrier. Decomposing the hexadecimal BBP head modulo $8$ into four Dirichlet characters isolates an odd-denominator finite zero-relation $Z_n = 4 H_n^{\mathrm{even}}$ (a finite endpoint shift of Bailey's hexadecimal zero-relation) satisfying $Z_n = 16 Z_{n-1} + z(n)$ ($n \ge 1$) with a positive rational forcing term $z(n)$ of numerator degree $5$ and denominator degree $7$ and $-3/(32n^2) < Z_n < 0$: its top-band prime residues satisfy one-prime-deleted conditional cancellation while its intact Weyl average converges to $1$. Moving-cutoff $R$-band Euler–Beta differences $D_n^{(R)}$ (matching primes $p > 2K+1$) and all-band zero-heads $Z_n^{\mathrm{all}}$ (matching every prime $p \le 6K+1$, tight against an all-prime wall characterizing $x \in \mathbb{Z}[1/b]$) exhibit the same intact-product collapse, alongside companion obstructions for Gauss disk lattice sums, AGM towers, and the hypertranscendental paperfolding series. Finally, using a self-contained $(c, \beta)$-potential game, we prove that the set of transcendental badly approximable numbers satisfying every two-sided Ridout inequality while possessing non-dense base $b$ orbits in every integer base $b \ge 2$ simultaneously has Hausdorff dimension $1$ on every nontrivial closed interval (and admits a Mahler $S$-number refinement of type at most $3$). Fixing $m \ge 12$ and the single deterministic sequence $M_b = \lceil(\log 48 + (2m + 8b)\log 2)/\log b\rceil$, the subset omitting the exact word $0^{M_b-1}1$ simultaneously in every base $b \ge 2$ achieves Hausdorff dimension at least $1 - 1/m$ inside $[0, 1]$.

**2020 Mathematics Subject Classification.** Primary 11K16; Secondary 11J82, 11J61, 11L07, 28A78.  
**Keywords.** BBP formula, Euler–Beta series, Chinese remainder theorem, prime-component equidistribution, potential games, normality barriers.

---

<a id="sec-1"></a>
## 1. Introduction

By Borel's theorem [[15](#ref-borel1909)] and Weyl's equidistribution criterion [[50](#ref-weyl1916), [33](#ref-kuipers-niederreiter1974)], Lebesgue-almost every real number $x$ is absolutely normal: for every integer base $b \ge 2$ and every nonzero integer $h$, the geometric Weyl averages $\frac{1}{N}\sum_{n=0}^{N-1} e(h b^n x)$ vanish as $N \to \infty$, where $e(t) = \exp(2\pi\mathrm{i} t)$. Yet proving normality in even a single base for any classical mathematical constant such as $\pi$, $\sqrt{2}$, or $\log 2$ remains open. For an irrational real number $x$, recall its irrationality exponent $\mu(x) := \sup\{\tau > 0 : |x - p/q| < q^{-\tau} \text{ for infinitely many } (p, q) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}\}$ and, for each integer base $b \ge 2$, its base $b$ irrationality exponent $\mu_b(x) := \sup\{\tau > 0 : |x - p/b^n| < (b^n)^{-\tau} \text{ for infinitely many } (p, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}\}$ (always at least $1$ by nearest-integer approximation). Recent separated-weight interpolation methods have determined $\mu(\pi) = 2$ [[39](#ref-openai2026)], $\mu_b(\pi) = 1$ [[51](#ref-yu2026-baseb)], and the full two-sided Ridout inequality for $\pi$ [[52](#ref-yu2026-ridout)]. Meanwhile, the hexadecimal Bailey–Borwein–Plouffe (BBP) formula [[7](#ref-bailey-borwein-plouffe1997)] and the Bailey–Crandall dynamical program [[8](#ref-bailey-crandall2001), [9](#ref-bailey-crandall2002)] express the shifted fractional parts $\{16^n \pi\}$ through exact rational heads whose prime-power components decompose by the Chinese Remainder Theorem (CRT).

This paper addresses two complementary questions:

(i) *What do the prime residues of a rational digit-extraction head determine?* Specifically, what unconditional equidistribution follows from the CRT prime-component structure across arbitrary integer bases $b \ge 2$, and why do prime-component methods stop strictly short of the intact Weyl average $\mathbb{E}_W e(h b^n \pi)$?

(ii) *Which base $b$ digit omissions remain compatible with strong Diophantine inequalities?* Specifically, once a transcendental number satisfies bounded continued-fraction partial quotients, every two-sided Ridout inequality, and all-degree polynomial transcendence measures, how large can the set of numbers omitting explicit finite words in every integer base $b \ge 2$ simultaneously still be?

We resolve both questions concretely. On the prime-residue side, we analyze the Euler–Beta spigot series [[40](#ref-rabinowitz-wagon1995)]

<a id="eq-1-1"></a>
$$
t_k := \frac{2^{k+1}}{(2k+1)\binom{2k}{k}}, \qquad S_K := \sum_{k=0}^{K} t_k, \qquad S_{-1} := 0, \tag{1.1}
$$

which sums to $\pi$ with geometric tail $0 < \pi - S_K \le 2^{1-K}$ and odd reduced denominators supported on primes $p \le 2K + 1$. For any base $b \ge 2$, setting $K_b(n) := \lfloor n \log_2 b + 2 \log_2 n \rfloor$ ($n \ge 2$) produces rational heads $E_{b,n} := b^n S_{K_b(n)}$ satisfying $0 < b^n \pi - E_{b,n} = O_b(n^{-2})$, so base $b$ normality of $\pi$ is governed verbatim by the CRT prime components $X_{p,n}^{(b)} \in \mathbb{Q}/\mathbb{Z}$ of $E_{b,n} \bmod 1$. Our first theorem determines the exact modulo $p$ residue of $S_K$ across the full squarefree range $2K + 1 < p^2$.

<a id="theorem-1-1"></a>
> **Theorem 1.1 (Complete multi-scale Euler–Beta CRT reciprocity).** Let $p$ be an odd prime, put $m := (p-1)/2$, and let $K \ge 0$ satisfy $2K + 1 < p^2$. Write $K = \ell p + d$ with $\ell = \lfloor K/p \rfloor$ and $d = K \bmod p \in \{0, \dots, p-1\}$. Then $S_{\ell - 1} \in \mathbb{Z}_{(p)}$, $p S_K \in \mathbb{Z}_{(p)}$, and:
>
> 1. **Flat plateau ($0 \le d < m$).** The $p$-primary residue depends solely on the quotient $\ell$:
>   <a id="eq-1-2"></a>
>   $$
>   p S_K \equiv \left(\frac{-1}{p}\right) S_{\ell - 1} \pmod{p}. \tag{1.2}
>   $$
>
> 2. **Active prime-crossing transition ($m \le d \le p-1$).** Both $S_{\ell - 1}$ and $t_\ell$ lie in $\mathbb{Z}_{(p)}$, and
>   <a id="eq-1-3"></a>
>   $$
>   p S_K \equiv \left(\frac{-1}{p}\right) S_{\ell - 1} + \left(\frac{-2}{p}\right) t_\ell \sum_{j=0}^{d - m} \binom{m}{j}\left(-\frac{1}{2}\right)^j \pmod{p}. \tag{1.3}
>   $$
>
> At completion ($d = p-1$), the partial binomial sum evaluates to $(1 - 1/2)^m \equiv \bigl(\frac{2}{p}\bigr) \pmod p$, closing onto $\bigl(\frac{-1}{p}\bigr)(S_{\ell - 1} + t_\ell) = \bigl(\frac{-1}{p}\bigr) S_\ell$. In particular, throughout the first plateau $p - 1 \le K$ with $2K + 1 < 3p$, we have $p S_K \equiv 2\bigl(\frac{-1}{p}\bigr) \pmod p$.

A small concrete case illustrates the residue dynamics in $\mathbb{F}_p$: for $p = 5$ ($m = 2$) and $\ell = 1$, we have $S_0 = 2$, $t_1 = 2/3 \equiv 4 \pmod 5$, and $\bigl(\frac{-1}{5}\bigr) = 1$, $\bigl(\frac{-2}{5}\bigr) = -1$. As $K = 5, 6, 7, 8, 9$ runs across the block $[5, 10)$, the residues $5 S_K \bmod 5$ take the exact sequence $(2, 2, 3, 2, 1)$: constant at $2 \equiv S_0$ for $d = 0, 1$, then stepping through $2 + 1 = 3$, $3 - 1 = 2$, and $2 + 4 \equiv 1 \equiv S_1 = 8/3 \pmod 5$ (see Figure [1](#fig-1)).

When $\ell = 0$, the flat plateau [(1.2)](#eq-1-2) gives $S_{-1} = 0$, reflecting that $p$ has not yet entered the denominator of $S_K$. On every flat plateau with $\ell \ge 1$ and $p$ sufficiently large that $p \nmid \operatorname{num}(S_{\ell-1})\operatorname{den}(S_{\ell-1})$, the fixed rational $S_{\ell-1} \in [2, \pi)$ supplies a nonzero modulo $p$ multiplier, and the prime component of $E_{b,n} = b^n S_{K_b(n)}$ becomes a pure exponential phase $e_p\bigl(A_{p,\ell} b^n\bigr)$ with $e_Q(a) := \exp(2\pi\mathrm{i} a / Q)$. For any $R \ge 1$, base $b \ge 2$, and $N \ge 2$, set $W_N^{(R)} := [N, (1 + \frac{1}{4R})N) \cap \mathbb{Z}$, $A_b := N\log_2 b$, and define the pairwise-disjoint plateau bands

<a id="eq-1-4"></a>
$$
\mathcal{Q}_{N,\ell}^{(b,R)} := \left\{p \text{ prime} : \frac{1 + \frac{1}{4R}}{\ell + \frac{1}{2}} A_b + 3\log_2 N < p \le \frac{1}{\ell} A_b,\;\; \operatorname{ord}_p(b) > N^{1/3}\right\} \qquad (1 \le \ell \le R), \tag{1.4}
$$

with $\mathcal{Q}_N^{(b,R)} := \bigsqcup_{\ell=1}^R \mathcal{Q}_{N,\ell}^{(b,R)}$ and $M_{b,R} := |\mathcal{Q}_N^{(b,R)}| \asymp_{b,R} N/\log N$. Write $\mathbb{E}_{n \in W}$ for the uniform average $|W|^{-1}\sum_{n \in W}$. Deleting a single prime $p \in \mathcal{Q}_N^{(b,R)}$ from $E_{b,n}$ leaves $E_{b,n} - X_{p,n}^{(b)}$; averaging the conditioned exponential sum of this deleted head over the choice of deleted prime $p$ decouples the large-prime phases via their pairwise correlations. Combining Theorem [1.1](#theorem-1-1), an exact CRT unit lift across distinct bases, and Bourgain–Chang's incomplete exponential-sum bound over composite squarefree moduli [[17](#ref-bourgain-chang2006), Corollary 4.5] (taken explicitly as an external analytic input) yields both this averaged one-prime-deleted conditional cancellation and simultaneous cross-base finite-tuple equidistribution.

<a id="theorem-1-2"></a>
> **Theorem 1.2 (All-base and cross-base prime-component equidistribution).** Fix any integer $R \ge 1$ and let $X_{p,n}^{(b)} \in \mathbb{Q}/\mathbb{Z}$ denote the $p$-primary component of $E_{b,n} = b^n S_{K_b(n)} \bmod 1$. Taking Bourgain–Chang [[17](#ref-bourgain-chang2006), Corollary 4.5] as an external input:
>
> 1. **All-base one-prime-deleted conditional cancellation.** Fix any base $b \ge 2$ and any nonzero integer $h \ne 0$. There exist an absolute exponent $\eta = \eta_{\mathrm{BC}}(2, 1/12) > 0$ (independent of $b, R, h, J$) and a threshold $N_0(b, R, |h|)$ such that for all $N \ge N_0(b, R, |h|)$ and every partition of $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ into $J \ge 1$ arcs $I_1, \dots, I_J$, letting $U_n^{(b)} := \sum_{p \le \sqrt{3 A_b}} X_{p,n}^{(b)}$ be the small-prime component,
>   <a id="eq-1-5"></a>
>   $$
>   \frac{1}{M_{b,R}} \sum_{p \in \mathcal{Q}_N^{(b,R)}} \left(\sum_{j=1}^J \left|\mathbb{E}_{n \in W_N^{(R)}} \mathbf{1}_{\{U_n^{(b)} \in I_j\}} e\bigl(h(E_{b,n} - X_{p,n}^{(b)})\bigr)\right|\right)^2 \ll J\bigl(R N^{-\eta} + M_{b,R}^{-1}\bigr). \tag{1.5}
>   $$
>
> 2. **Cross-base simultaneous $r$-tuple equidistribution.** Fix any $r$-tuple of bases $\mathbf{b} = (b_1, \dots, b_r) \in \mathbb{Z}_{\ge 2}^r$ (including multiplicatively independent bases such as $(2, 3)$), any plateau tuple $(\ell_1, \dots, \ell_r) \in \{1, \dots, R\}^r$, and any nonzero frequency vector $\mathbf{h} \in \mathbb{Z}^r \setminus \{\mathbf{0}\}$. There exist $\eta_r > 0$ (depending only on $r$) and a threshold $N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$ such that for all $N \ge N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$ and every $r$-tuple of pairwise distinct primes $(p_1, \dots, p_r) \in \prod_{i=1}^r \mathcal{Q}_{N,\ell_i}^{(b_i, R)}$,
>   <a id="eq-1-6"></a>
>   $$
>   \left|\mathbb{E}_{n \in W_N^{(R)}} \exp\!\left(2\pi\mathrm{i} \sum_{i=1}^r h_i X_{p_i, n}^{(b_i)}\right)\right| \ll_{\mathbf{b}, R} N^{-\eta_r}. \tag{1.6}
>   $$
>   For $(b_1, b_2) = (2, 3)$ at $R = 1$, the strict inequality $N < \frac{5}{6} N \log_2 3$ makes the two prime bands automatically disjoint, so [(1.6)](#eq-1-6) holds for every pair $(p_1, p_2) \in \mathcal{Q}_{N,1}^{(2,1)} \times \mathcal{Q}_{N,1}^{(3,1)}$.

Why can one-prime deletion [(1.5)](#eq-1-5) and bounded-tuple equidistribution [(1.6)](#eq-1-6) never cross to the intact Weyl average $\mathbb{E}_W e(h E_{b,n})$? Our third theorem demonstrates that the exact same deletion and multi-band equidistribution laws hold for explicit rational sequences converging to $0$ at rate $O(n^{-2})$ or $O(2^{-K})$ whose denominators remain supported on odd primes $O(n)$ (and whose intact Weyl average converges to $1$), and identifies $x \in \mathbb{Z}[1/b]$ as the exact threshold where prime-by-prime matching fails.

<a id="theorem-1-3"></a>
> **Theorem 1.3 (Intact-product barriers and the all-prime wall).** 1. **Odd-denominator hexadecimal BBP zero-relation.** The hexadecimal BBP head $H_n = \sum_{k=0}^n 16^{n-k} a(k)$ decomposes identically in $\mathbb{Q}$ into even-character and odd-character modulo $8$ heads $H_n = H_n^{\mathrm{even}} + H_n^{\mathrm{odd}}$. The rescaled even channel $Z_n := 4 H_n^{\mathrm{even}}$ satisfies $Z_0 = -1/15$, the recurrence $Z_n = 16 Z_{n-1} + z(n)$ for every $n \ge 1$ where $z(n)$ is a positive rational function of numerator degree $5$ and denominator degree $7$, odd reduced denominator for every $n \ge 0$, the finite shift identity $Z_n = G_n - 1/(8n+7)$ with the partial head $G_n$ of Bailey's hexadecimal zero-relation [[6](#ref-bailey2023), Formula (111)], and
>   <a id="eq-1-7"></a>
>   $$
>   -\frac{3}{32 n^2} < Z_n < 0 \qquad (n \ge 1). \tag{1.7}
>   $$
>   On $W_N := [N, 9N/8) \cap \mathbb{Z}$, every odd prime $p \in (4N+3, 9N/2]$ satisfies $p Z_n \in \mathbb{Z}_{(p)}$ and $p Z_n \equiv 16^n c_p(n) \pmod p$ with $c_p(n) = 4$ for $p \le 4n+3$ and $c_p(n) = 8$ otherwise. Consequently, $Z_n$ satisfies one-prime-deleted conditional cancellation [(1.5)](#eq-1-5) across all primes $p \in (4N+3, 9N/2]$ with $\operatorname{ord}_p(16) > N^{1/3}$ (via Bourgain–Chang [[17](#ref-bourgain-chang2006), Corollary 4.5]), while $\mathbb{E}_{n \in W_N} e(h Z_n) = 1 + O(|h| N^{-2}) \to 1$.
>
> 2. **Moving-cutoff $R$-band and all-band Euler–Beta zero-heads.** For any $b \ge 2$, $R \ge 1$, and $K \ge 1$, the difference $D_n^{(R)} := b^n\bigl(S_{(2R+1)K} - S_K\bigr)$ satisfies $0 < D_n^{(R)} < 2 b^n / 2^K$, matches $b^n S_{(2R+1)K}$ identically at every prime $p > 2K + 1$, and obeys the flat-plateau reciprocity [(1.2)](#eq-1-2) at every admissible odd prime $p > 2K + 1$; for fixed $b, R$ and moving cutoff $K = K_b(n)$ on $W_N^{(R)}$ ($N$ sufficiently large), this populates $R$ nonempty pairwise-disjoint flat-plateau bands simultaneously. Moreover, for any $K \ge 1$, any prime $r > 6K + 1$, and any rational $U$ with $|U - b^n\pi| \le \delta$, the all-band zero-head $Z_n^{\mathrm{all}} := b^n S_{3K} - \lfloor r^2 U \rfloor / r^2$ satisfies $|Z_n^{\mathrm{all}}| \le 2 b^n/2^{3K} + \delta + r^{-2}$, matches $b^n S_{3K}$ at *every* prime $p \le 6K + 1$ (including $p = 2$), and has $r$ as the only possible prime strictly above $6K + 1$ dividing its reduced denominator.
>
> 3. **Exact all-prime wall.** Conversely, for a real number $x \in \mathbb{R}$ and an integer $b \ge 2$, rational sequences $B_n, Z_n \in \mathbb{Q}$ satisfying $B_n - b^n x \to 0$, $Z_n \to 0$, and $B_n - Z_n \in \mathbb{Z}_{(p)}$ for every prime $p$ and every $n \ge 0$ exist if and only if $x \in \mathbb{Z}[1/b]$; in particular, no such sequences exist for any irrational $x$.

Our fourth main theorem addresses question (ii), turning from analytic series to Diophantine approximation and upgrading the Cantor-set barrier of [[52](#ref-yu2026-ridout), Theorem 1.6] across all integer bases simultaneously. Write $\operatorname{Bad} := \{x \in \mathbb{R} : \exists \kappa > 0,\; \forall p \in \mathbb{Z}, q \ge 1,\; |x - p/q| \ge \kappa/q^2\}$ for the badly approximable numbers (those with bounded continued-fraction partial quotients). For finite prime sets $P, D$ and $n \ge 1$, let $s_P(n) := \prod_{p \in P} p^{v_p(n)}$ be the $P$-smooth part of $n$, and define the two-sided Ridout set

<a id="eq-1-8"></a>
$$
\mathrm{Ridout}(P, D, \varepsilon) := \left\{x \in \mathbb{R} : \exists Q_0 \ge 1,\; \forall q \ge Q_0,\; \forall p \in \mathbb{Z} \setminus \{0\},\; \left|x - \frac{p}{q}\right| > \frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}}\right\}. \tag{1.8}
$$

For every integer base $b \ge 2$ and word length $M \ge 2$, define the forbidden open interval $I_{b,M} := \bigl(\frac{3}{4} b^{-M}, \frac{9}{4} b^{-M}\bigr) \subset (0, 1)$, the fixed-word non-dense set

$$
U_{b,M} := \bigl\{x \in \mathbb{R} : \forall n \ge 0,\; \{b^n x\} \notin I_{b,M}\bigr\}, \qquad \mathrm{ND}_b := \bigcup_{M=2}^{\infty} U_{b,M}.
$$

Because $[b^{-M}, 2 b^{-M}) \subset I_{b,M}$, every $x \in U_{b,M}$ omits the exact length $M$ base $b$ word $0^{M-1}1$ at every index $n \ge 0$ (and has non-dense orbit $\{\{b^n x\} : n \ge 0\}$ in $[0,1]$). Define the simultaneous all-base barrier set

<a id="eq-1-9"></a>
$$
\mathcal{B}_{\mathrm{all}} := (\mathbb{R} \setminus \overline{\mathbb{Q}}) \cap \operatorname{Bad} \cap \bigcap_{\substack{P, D \text{ finite primes} \\ \varepsilon \in \mathbb{Q}_{>0}}} \mathrm{Ridout}(P, D, \varepsilon) \cap \bigcap_{b=2}^{\infty} \mathrm{ND}_b. \tag{1.9}
$$

For $d \ge 1$ and $\varepsilon > 0$, let $\mathcal{S}_2(d, \varepsilon)$ denote the set of reals $x$ for which there exists $C = C(x, d, \varepsilon) > 0$ such that $|x - \alpha| \ge C H(\alpha)^{-2d-\varepsilon}$ for all algebraic numbers $\alpha$ of degree at most $d$ (with minimal-polynomial naive height $H(\alpha)$), and set $\mathcal{B}_{\mathrm{all}}^* := \mathcal{B}_{\mathrm{all}} \cap \bigcap_{d \ge 1,\, \varepsilon \in \mathbb{Q}_{>0}} \mathcal{S}_2(d, \varepsilon)$.

<a id="theorem-1-4"></a>
> **Theorem 1.4 (Simultaneous all-base dimension-one Diophantine barrier).** 1. **Full Hausdorff dimension $1$ everywhere.** For every nontrivial closed interval $[u, v] \subset \mathbb{R}$,
>   $$
>   \dim_H\bigl(\mathcal{B}_{\mathrm{all}} \cap [u, v]\bigr) = 1.
>   $$
>   Every $x \in \mathcal{B}_{\mathrm{all}}$ is transcendental, has bounded partial quotients ($x \in \operatorname{Bad}$, hence $\mu(x) = 2$), satisfies $\mathrm{Ridout}(P, D, \varepsilon)$ for every pair of finite prime sets $P, D$ and every $\varepsilon > 0$ (hence $\mu_b(x) = 1$ for every integer base $b \ge 2$), and lies in $\mathrm{ND}_b$ for every integer base $b \ge 2$.
>
> 2. **Uniform deterministic omitted words across every base.** For every integer $m \ge 12$, define the single $x$-independent length sequence
>   <a id="eq-1-10"></a>
>   $$
>   M_b(m) := \left\lceil \frac{\log 48 + (2m + 8b)\log 2}{\log b} \right\rceil \qquad (b \ge 2), \tag{1.10}
>   $$
>   and set
>   $$
>   \mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m) := (\mathbb{R} \setminus \overline{\mathbb{Q}}) \cap \operatorname{Bad} \cap \bigcap_{\substack{P, D \text{ finite primes} \\ \varepsilon \in \mathbb{Q}_{>0}}} \mathrm{Ridout}(P, D, \varepsilon) \cap \bigcap_{b=2}^\infty U_{b, M_b(m)}.
>   $$
>   Then
>   $$
>   \dim_H\bigl(\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m) \cap [0, 1]\bigr) \ge 1 - \frac{1}{m},
>   $$
>   and every $x \in \mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ simultaneously omits the exact finite word $0^{M_b(m)-1}1$ in every integer base $b \ge 2$.
>
> 3. **Mahler $S$-number refinement.** Intersecting with $\bigcap_{d \ge 1, \varepsilon \in \mathbb{Q}_{>0}} \mathcal{S}_2(d, \varepsilon)$ preserves full dimension: $\dim_H(\mathcal{B}_{\mathrm{all}}^* \cap [u, v]) = 1$ for all $u < v$, and every $x \in \mathcal{B}_{\mathrm{all}}^*$ is a Mahler $S$-number of type at most $3$ obeying $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$ for every nonzero $P \in \mathbb{Z}[X]$ of degree at most $d$.

Notice that in Theorem [1.4](#theorem-1-4)(1), the base $b$ exponent $\mu_b(x) = 1$ comes from the two-sided Ridout property rather than from $\operatorname{Bad}$ alone: van der Poorten and Shallit's folded continued fraction $x = 2\sum_{j \ge 0} 2^{-2^j}$ [[48](#ref-vanderpoorten-shallit1992)] has bounded partial quotients while obeying $\mu_2(x) = 2$. Theorem [1.4](#theorem-1-4) shows that no Diophantine property entailed by bounded partial quotients, two-sided Ridout inequalities, or type $3$ Mahler $S$-number transcendence measures can force normality—or even orbit density—in a single integer base.

We also catalog three companion analytic barriers—for Gauss circle lattice counts $C(q) = \#\{(u,v) \in \mathbb{Z}^2 : u^2 + v^2 \le q^2\}$, arithmetic-geometric mean (AGM) towers, and Mahler generating series—summarized below and proved in Section [5](#sec-5).

<a id="proposition-1-5"></a>
> **Proposition 1.5 (Disk-lattice, AGM, and Mahler barriers).** 1. For every integer $q \ge 1$, $D_4$ symmetry yields the exact congruence $C(q) \equiv 1 + 4q + 4\lfloor q/\sqrt{2}\rfloor \pmod 8$. Moreover, the integer-radius circle error $P(q) = C(q) - \pi q^2$ has exact negative mean drift $\lim_{Q\to\infty} Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} = -c_\square \approx -3.264617$, while for every real $x > 0$ the scaled disk $C_x(q) := C(\sqrt{x/\pi}\, q)$ reproduces the identical all-base Weyl transfer $\sum_{n < N} e(h b^n x) = \sum_{n < N} e(h C_x(b^n)/b^n) + O_{b,x}(|h|)$ and $D_4$ congruence.
>
> 2. In the Gauss–Legendre / Salamin–Brent quadratic AGM tower $K_k = \mathbb{Q}(a_0, b_0, \dots, a_k, b_k)$ for $\pi$ ($\pi_k = (a_k+b_k)^2/(4t_k)$, $k \ge 1$), exact $2$-adic valuations force $[K_k : \mathbb{Q}] = 2^{k+1}$ with Weil height upper bound $h(\pi_k) \le C \cdot 2^k$, while varying $b_0 = \kappa' \in [0.6, 1]$ continuously maps the quadratic limit $\Pi(\kappa')$ onto an interval containing $[3, 4]$.
>
> 3. The regular paperfolding series $F_{\mathrm{PF}}(z) = \sum_{n=1}^\infty p_n z^n = \sum_{m=0}^\infty z^{2^m}/(1 - z^{4\cdot 2^m})$ is hypertranscendental over $\mathbb{C}(z)$ with natural boundary $|z| = 1$, and its value $F_{\mathrm{PF}}(1/2)$ obeys $\mu = 2$ and $\mu_2 = 1$; at $z = 1/2$, the ordinary power series diverges $p$-adically for every prime $p$ whereas the rational-function series converges $2$-adically (and diverges for odd $p$). Consequently, existing $D$-finite differential and Mahler value-independence frameworks lack a bridge relating $\pi$ and $F_{\mathrm{PF}}(1/2)$.

<a id="sec-1-1"></a>
### 1.1. Background and related work

Borel [[15](#ref-borel1909)] introduced normal numbers and proved that almost all real numbers are absolutely normal, while Weyl [[50](#ref-weyl1916)] characterized normality via exponential sums (see Kuipers and Niederreiter [[33](#ref-kuipers-niederreiter1974)] and Bugeaud [[22](#ref-bugeaud2012)] for modern treatments). On the Diophantine side, classical irrationality measures for $\pi$ progressed from Mahler [[36](#ref-mahler1953)] to Zeilberger and Zudilin [[53](#ref-zeilberger-zudilin2020)], culminating in the 2026 separated-weight interpolation proofs of $\mu(\pi) = 2$ [[39](#ref-openai2026)], $\mu(\log r) = 2$ for rational $r > 0$ with $r \ne 1$ [[34](#ref-liu-jiang-zhang2026)], algebraic-logarithm irrationality exponents [[23](#ref-chudnovsky2026a), [24](#ref-chudnovsky2026b)], $\mu_b(\pi) = 1$ [[51](#ref-yu2026-baseb)], and the two-sided Ridout inequality for $\pi$ [[52](#ref-yu2026-ridout)], paralleling Roth's theorem [[43](#ref-roth1955)] and Ridout's $p$-adic extension [[41](#ref-ridout1957), [42](#ref-ridout1958)] for algebraic irrationals (whose subword complexity was studied by Adamczewski and Bugeaud [[1](#ref-adamczewski-bugeaud2007)]). Normality nevertheless decouples orthogonally from rational approximation rates: Becher, Heiber, and Slaman [[12](#ref-becher-heiber-slaman2014), [13](#ref-becher-heiber-slaman2015)] constructed a computable absolutely normal Liouville number and analyzed the Borel hierarchy of normality, while Olsen [[38](#ref-olsen2004)] constructed full-dimension extremely non-normal sets and Hochman [[29](#ref-hochman2026)] recently established dense $\times b$-orbits for typical points of non-atomic zero-entropy $\times a$-invariant measures when $a$ and $b$ are multiplicatively independent—contrasting measure-theoretic typicality with the pointwise all-base non-density of Theorem [1.4](#theorem-1-4).

On the analytic digit-extraction side, Bailey, Borwein, and Plouffe [[7](#ref-bailey-borwein-plouffe1997)] discovered the hexadecimal BBP formula for $\pi$ (alongside hexadecimal zero-relations cataloged in Bailey [[6](#ref-bailey2023)]), and Bailey and Crandall [[8](#ref-bailey-crandall2001), [9](#ref-bailey-crandall2002)] formulated Hypothesis A linking normality to equidistribution of non-autonomous BBP orbits; Rabinowitz and Wagon [[40](#ref-rabinowitz-wagon1995)] popularized the Euler–Beta spigot series [(1.1)](#eq-1-1). For prime-component exponential sums, Weil's curve bound [[49](#ref-weil1948)] handles regular arguments of rational functions whereas BBP prime phases arise solely at pole classes; Bourgain and Chang [[17](#ref-bourgain-chang2006)] proved power savings for incomplete exponential sums over multiplicative subgroups modulo composite numbers with few prime factors, which powers Theorem [1.2](#theorem-1-2). Our companion analytic barriers draw on classical Gauss circle discrepancy estimates of Sierpiński [[45](#ref-sierpinski1906)], Hardy [[28](#ref-hardy1915)], Tsang [[46](#ref-tsang1992)], Huxley [[30](#ref-huxley2003)], and Iwaniec–Kowalski [[31](#ref-iwaniec-kowalski2004)] (with Vaaler's trigonometric majorants [[47](#ref-vaaler1985)]), AGM theory of Borwein and Borwein [[16](#ref-borwein-borwein1987)] and Brent [[18](#ref-brent2020)], and Mahler transcendence theory from Kempner [[32](#ref-kempner1916)], Mahler [[35](#ref-mahler1932)], Baker [[10](#ref-baker1966), [11](#ref-baker1967)], and Nishioka [[37](#ref-nishioka1996)] to Adamczewski and Rivoal [[5](#ref-adamczewski-rivoal2009)], Guo, Wen, and Wu [[27](#ref-guo-wen-wu2014)], Adamczewski and Faverjon [[3](#ref-adamczewski-faverjon2017), [4](#ref-adamczewski-faverjon2026)], Dreyfus, Hardouin, and Roques [[25](#ref-dreyfus-hardouin-roques2018)], Adamczewski, Dreyfus, and Hardouin [[2](#ref-adamczewski-dreyfus-hardouin2021)], and motivic period theory [[21](#ref-brown2017)]. Finally, our self-contained potential-game engine in Section [6](#sec-6) builds on Schmidt's game [[44](#ref-schmidt1966)], winning non-dense orbits of toral endomorphisms [[19](#ref-broderick-fishman-kleinbock2011)], hyperplane absolute winning [[20](#ref-broderick-fishman-kleinbock-reich-weiss2012)], the potential function game of Fishman, Simmons, and Urbański [[26](#ref-fishman-simmons-urbanski2018), Appendix C], and winning algebraic approximation on curves [[14](#ref-beresnevich-nesharim-yang2022)].

<a id="fig-1"></a>

<p align="center">
  <img src="figures/euler-beta-crt-bands.svg" alt="Figure 1: Euler-Beta modulo p CRT reciprocity (p = 5 discrete residues) and disjoint prime bands" width="720">
</p>

**Figure 1.** Left: exact discrete residues $5 S_K \bmod 5 \in \mathbb{F}_5$ across the block $K \in [5, 10)$ ($p = 5$, $\ell = 1$, $m = 2$) from Theorem [1.1](#theorem-1-1), staying flat at $(2, 2)$ ($S_0 \equiv 2$) on $d \in \{0, 1\}$, stepping through $(3, 2, 1)$ on the active transition $d \in \{2, 3, 4\}$, and closing onto $S_1 \equiv 1$ at $K = 10$. Right: pairwise-disjoint flat-plateau prime bands $\mathcal{P}_{N,\ell}^{(R)}$ above $2 K_b(n)+1$ and automatic disjointness of the base $2$ and base $3$ first-plateau bands.

<a id="sec-1-2"></a>
### 1.2. AI Disclosure

The author discloses that artificial intelligence systems assisted in developing the companion formalization and preparing this manuscript. Specifically, Google Gemini (Neon) and OpenAI's GPT-6.2 Astra assisted in deriving the reciprocity and potential-game arguments, checking the analytic countermodels and bibliographic metadata, drafting the Lean 4.36.0 proofs, and preparing the LaTeX exposition. Yin-Kai Yu formulated the research problem, directed the automated verification workflow, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work.

<a id="sec-2"></a>
## 2. Complete Multi-Scale Euler–Beta CRT Reciprocity

We establish the analytic convergence, denominator support, and complete modulo $p$ reciprocity law for the Euler–Beta series [(1.1)](#eq-1-1).

<a id="sec-2-1"></a>
### 2.1. Beta integral, double-factorial identity, and geometric tail

Let $(2n-1)!! := \prod_{j=0}^{n-1} (2j+1)$ denote the odd double factorial (with $(-1)!! = 1$). Every term $t_k$ in [(1.1)](#eq-1-1) is positive with an odd denominator supported exclusively on odd primes at most $2k+1$, and $S_K$ approximates $\pi$ geometrically.

<a id="lemma-2-1"></a>
> **Lemma 2.1 (Analytic and arithmetic basics of the Euler–Beta series).** For every integer $k \ge 0$ and every $K \ge 0$:
>
> 1. $t_k = \dfrac{2\, k!}{(2k+1)!!}$, the reduced denominator of $t_k$ is odd, and every prime $p \mid \operatorname{den}(t_k)$ satisfies $p \ne 2$ and $p \le 2k + 1$.
>
> 2. $t_k = 2 \int_0^1 \bigl(\frac{1 - t^2}{2}\bigr)^k \, dt$, and the remainder satisfies
>   <a id="eq-2-1"></a>
>   $$
>   \pi - S_K = \int_0^1 \frac{4\bigl(\frac{1 - t^2}{2}\bigr)^{K+1}}{1 + t^2}\, dt, \qquad 0 < \pi - S_K \le \frac{2}{2^K}. \tag{2.1}
>   $$
>   In particular, $\sum_{k=0}^\infty t_k = \pi$.

*Proof.* For (1), induction on $k$ gives $(2k)! = 2^k k!\, (2k-1)!!$, so $\binom{2k}{k} = (2k)!/(k!)^2 = 2^k (2k-1)!! / k!$. Substituting into [(1.1)](#eq-1-1) cancels $2^k$ and yields $t_k = 2\, k! / (2k+1)!!$. Since $(2k+1)!!$ is an odd product of factors at most $2k+1$, the reduced denominator of $t_k$ divides $(2k+1)!!$, proving both oddness and $p \le 2k+1$.

For (2), set $I_k := \int_0^1 (1 - t^2)^k \, dt$. Integration by parts on $I_{k+1} = \int_0^1 (1 - t^2)(1 - t^2)^k\, dt$ gives $(2k+3) I_{k+1} = (2k+2) I_k$ with $I_0 = 1$, whence $I_k = 2^k k! / (2k+1)!!$ and $2 \cdot 2^{-k} I_k = 2\, k! / (2k+1)!! = t_k$. Summing the finite geometric progression with ratio $r(t) = (1 - t^2)/2 \in [0, 1/2]$ uses $1 - r(t) = (1 + t^2)/2$:

$$
\sum_{k=0}^K 2 r(t)^k = \frac{2(1 - r(t)^{K+1})}{1 - r(t)} = \frac{4}{1 + t^2} - \frac{4 r(t)^{K+1}}{1 + t^2}.
$$

Integrating over $t \in [0, 1]$ and using $\int_0^1 \frac{4}{1 + t^2}\, dt = 4 \arctan 1 = \pi$ gives the integral identity in [(2.1)](#eq-2-1). The integrand is continuous, nonnegative on $[0, 1]$, and strictly positive at $t = 0$, giving $\pi - S_K > 0$; meanwhile $r(t) \le 1/2$ and $1 + t^2 \ge 1$ yield $\pi - S_K \le 4 (1/2)^{K+1} = 2 / 2^K$, whence $\sum_{k=0}^\infty t_k = \pi$. $\square$

<a id="sec-2-2"></a>
### 2.2. Complete modulo $p$ reciprocity and prime-crossing transitions

Fix an odd prime $p$ and write $m = (p-1)/2$. For a rational number $x \in \mathbb{Z}_{(p)}$ (meaning $p \nmid \operatorname{den}(x)$), its reduction modulo $p$ in $\mathbb{Z}/p\mathbb{Z}$ respects addition and multiplication. The key mechanism behind Theorem [1.1](#theorem-1-1) is that within each length $p$ block $k = u p + r$ ($0 \le r < p$) with $2u + 1 < p$, the prime $p$ first enters the denominator of $t_k$ at the midpoint $r = m$ and thereafter propagates by an elementary rational recurrence.

<a id="lemma-2-2"></a>
> **Lemma 2.2 (Block structure of $t_{u p + r}$ modulo $p$).** Let $p$ be an odd prime and $m = (p-1)/2$.
>
> 1. **Flat half.** If $2u < p$ and $0 \le r < m$, then $t_{up + r} \in \mathbb{Z}_{(p)}$.
>
> 2. **Pole birth.** If $2u + 1 < p$, then $p\, t_{up + m} \in \mathbb{Z}_{(p)}$ and
>   <a id="eq-2-2"></a>
>   $$
>   p\, t_{up + m} \equiv \left(\frac{-2}{p}\right) t_u \pmod{p}. \tag{2.2}
>   $$
>
> 3. **Active transition.** If $2u + 1 < p$ and $0 \le j \le m$, then $p\, t_{up + m + j} \in \mathbb{Z}_{(p)}$ and
>   <a id="eq-2-3"></a>
>   $$
>   p\, t_{up + m + j} \equiv \binom{m}{j}\left(-\frac{1}{2}\right)^j \left(\frac{-2}{p}\right) t_u \pmod{p}. \tag{2.3}
>   $$
>
> 4. **Block closure.** If $2u + 1 < p$, then $p \sum_{r=0}^{p-1} t_{up+r} \in \mathbb{Z}_{(p)}$ and
>   <a id="eq-2-4"></a>
>   $$
>   p \sum_{r=0}^{p-1} t_{up+r} \equiv \left(\frac{-1}{p}\right) t_u \pmod{p}. \tag{2.4}
>   $$

*Proof.* Write $k = u p + r$ ($0 \le r < p$). By Lemma [2.1](#lemma-2-1)(1), $t_k = 2\, k! / (2k+1)!!$ and $(2k+1)!!$ is the product of all odd integers up to $2k+1$.

For (1), if $2u < p$ and $r < m$, then $2k+1 = 2up + (2r+1)$ with $2r+1 < p$. Every odd multiple of $p$ in $[1, 2k+1]$ has the form $(2a+1)p$ with $0 \le a < u$, and there are exactly $u$ such odd multiples (each strictly less than $p^2$ since $2u < p$), so $v_p((2k+1)!!) = u$. On the other hand, $k! = (up + r)!$ contains the $u$ multiples $p, 2p, \dots, up$ ($u < p$), giving $v_p(k!) = u$. Thus $v_p(t_k) = v_p(k!) - v_p((2k+1)!!) = 0$, proving $t_{up+r} \in \mathbb{Z}_{(p)}$.

For (2), suppose $2u + 1 < p$, so $u < m$ and $t_u \in \mathbb{Z}_{(p)}$ by Lemma [2.1](#lemma-2-1)(1). At $k = u p + m$, we have $2k + 1 = (2u+1)p$ and $k < (u+1)p < p^2$. Counting multiples of $p$ in $k!$ gives $v_p(k!) = u$, while the odd multiples of $p$ in $[1, (2u+1)p]$ are $p, 3p, \dots, (2u+1)p$, giving $v_p((2k+1)!!) = u + 1$ (none divisible by $p^2$ since $2u+1 < p$). Thus $p\, t_{up+m} \in \mathbb{Z}_{(p)}$. To evaluate its residue modulo $p$, write

$$
p\, t_{up+m} = \frac{2^{up+m+1} \cdot p}{(2up+p)\binom{2up+p-1}{up+m}} = \frac{2^{up+m+1}}{2u+1} \cdot \frac{\bigl((up+m)!/(p^u u!)\bigr)^2}{(2up+p-1)!/(p^{2u}(2u)!)} \cdot \frac{(u!)^2}{(2u)!}.
$$

By Wilson's theorem $(p-1)! \equiv -1 \pmod p$, for every $q < p$ we have $\frac{(qp)!}{p^q q!} = \prod_{a=0}^{q-1}\prod_{b=1}^{p-1}(ap + b) \equiv (-1)^q \pmod p$. Therefore

$$
\frac{(2up+p-1)!}{p^{2u}(2u)!} = \frac{(2up)!}{p^{2u}(2u)!}\prod_{b=1}^{p-1}(2up+b) \equiv (-1)^{2u}(-1) = -1 \pmod p,
$$

$$
\frac{(up+m)!}{p^u u!} = \frac{(up)!}{p^u u!}\prod_{b=1}^{m}(up+b) \equiv (-1)^u m! \pmod p.
$$

Using Fermat's theorem $2^{up+m+1} \equiv 2^{u+1}\cdot 2^m \pmod p$ and Euler's criterion $2^m \equiv \bigl(\frac{2}{p}\bigr) \pmod p$, together with $(p-1)! = \prod_{b=1}^m b(p-b) \equiv (-1)^m (m!)^2 \equiv -1 \pmod p$ (so $-(m!)^2 \equiv (-1)^m = \bigl(\frac{-1}{p}\bigr) \pmod p$), we obtain

$$
p\, t_{up+m} \equiv 2^{u+1}\cdot 2^m \cdot \frac{(m!)^2}{-(2u+1)\binom{2u}{u}} = -2^m (m!)^2\, t_u \equiv \left(\frac{2}{p}\right)\left(\frac{-1}{p}\right) t_u = \left(\frac{-2}{p}\right) t_u \pmod p,
$$

establishing [(2.2)](#eq-2-2).

For (3), proceed by induction on $0 \le j \le m$. The base case $j = 0$ is [(2.2)](#eq-2-2). For $1 \le j \le m$, Lemma [2.1](#lemma-2-1)(1) gives the exact one-step ratio $t_{k+1}/t_k = (k+1)/(2k+3)$. Applying this at $k = u p + m + j - 1$ gives $2k + 3 = (2u+1)p + 2j$, which is coprime to $p$ because $1 \le j \le m < p/2$. Hence $p\, t_{up+m+j} \in \mathbb{Z}_{(p)}$ and, modulo $p$, using $2m = p - 1 \equiv -1 \pmod p$,

$$
\frac{p\, t_{up+m+j}}{p\, t_{up+m+j-1}} = \frac{up + m + j}{(2u+1)p + 2j} \equiv \frac{m + j}{2j} \equiv \frac{j - 1/2}{2j} \equiv -\frac{m - j + 1}{2j} \pmod p.
$$

Multiplying this factor against $\binom{m}{j-1}(-1/2)^{j-1}$ yields $\binom{m}{j}(-1/2)^j$, proving [(2.3)](#eq-2-3).

For (4), split $\sum_{r=0}^{p-1} t_{up+r}$ into $0 \le r < m$ and $r = m + j$ ($0 \le j \le m$). Every flat term $t_{up+r}$ ($0 \le r < m$) lies in $\mathbb{Z}_{(p)}$ by (1), so $p\, t_{up+r} \equiv 0 \pmod p$. Summing [(2.3)](#eq-2-3) over $0 \le j \le m$ by the binomial theorem and Euler's criterion yields

$$
\begin{aligned}
p \sum_{r=0}^{p-1} t_{up+r}
&\equiv \left(\frac{-2}{p}\right) t_u \sum_{j=0}^{m} \binom{m}{j}\left(-\frac{1}{2}\right)^j
= \left(\frac{-2}{p}\right) t_u \left(\frac{1}{2}\right)^m \\
&\equiv \left(\frac{-2}{p}\right)\left(\frac{2}{p}\right) t_u
= \left(\frac{-1}{p}\right) t_u \pmod p,
\end{aligned}
$$

completing the proof. $\square$

*Proof of Theorem [1.1](#theorem-1-1).* Write $K = \ell p + d$ with $0 \le d < p$. Because $2K + 1 < p^2$, every completed block index $0 \le u < \ell$ satisfies $2u + 1 \le 2(\ell - 1) + 1 < 2K/p < p$, so $t_u \in \mathbb{Z}_{(p)}$ and Lemma [2.2](#lemma-2-2)(4) applies to every completed block $0 \le u < \ell$. Summing [(2.4)](#eq-2-4) over $0 \le u < \ell$ gives $S_{\ell-1} \in \mathbb{Z}_{(p)}$ and

$$
p \sum_{k=0}^{\ell p - 1} t_k = \sum_{u=0}^{\ell-1} p \sum_{r=0}^{p-1} t_{up+r} \equiv \left(\frac{-1}{p}\right) S_{\ell - 1} \pmod p.
$$

If $0 \le d < m$ (flat plateau), we still have $2\ell \le 2K/p < p$, so Lemma [2.2](#lemma-2-2)(1) gives $t_{\ell p + r} \in \mathbb{Z}_{(p)}$ and $p\, t_{\ell p + r} \equiv 0 \pmod p$ for all $0 \le r \le d$, proving [(1.2)](#eq-1-2). If $m \le d \le p-1$ (active transition), then $2\ell p + p = 2(\ell p + m) + 1 \le 2K + 1 < p^2$, which forces $2\ell + 1 < p$ strictly. Hence $t_\ell \in \mathbb{Z}_{(p)}$ and Lemma [2.2](#lemma-2-2)(1), (3) apply at $u = \ell$: the flat terms $0 \le r < m$ vanish modulo $p$ after multiplication by $p$, and summing [(2.3)](#eq-2-3) over $0 \le j \le d - m$ establishes [(1.3)](#eq-1-3). Finally, for $p - 1 \le K$ with $2K + 1 < 3p$: if $K = p - 1$, then $\ell = 0$, $d = p-1$, and [(1.3)](#eq-1-3) evaluates at $t_0 = 2$ to $\bigl(\frac{-1}{p}\bigr)\cdot 2$; if $p \le K$ and $2K + 1 < 3p$, then $\ell = 1$ and $d < m$, so [(1.2)](#eq-1-2) gives $\bigl(\frac{-1}{p}\bigr) S_0 = 2\bigl(\frac{-1}{p}\bigr)$. $\square$

**Remark (Boundary comparison with $\log 2$).** At the $p \approx \sqrt{n}$ square-prime boundary ($M = p - 1$), the binary BBP head $H_n(\log 2) = \sum_{k=1}^n 2^{n-k}/k$ obeys $p H_{p^2-1}(\log 2) \equiv \sum_{k=1}^{p-1} 2^{-k}/k \equiv q_p(2) := (2^{p-1}-1)/p \pmod p$ (by expanding $(1 - 1/2)^p = 2^{-p}$ modulo $p^2$), vanishing precisely at Wieferich primes ($p = 1093, 3511, \dots$). By contrast, Theorem [1.1](#theorem-1-1)(1) at the boundary $\ell = (p-1)/2$ gives $p S_K \equiv \bigl(\frac{-1}{p}\bigr) S_{(p-3)/2} \pmod p$, which vanishes already at $p = 13$ and $p = 31$ (where $q_p(2) \not\equiv 0 \pmod p$). Because this boundary zone contributes only $O(\sqrt{n})$ to the log-denominator, neither boundary invariant couples distinct large primes.

<a id="sec-3"></a>
## 3. CRT Unit-Lift Factorization and Multi-Base Equidistribution

We now build the exact algebraic bridge from Theorem [1.1](#theorem-1-1) to Theorem [1.2](#theorem-1-2): a cross-base CRT unit lift, disjointness of multi-scale and cross-base prime bands, a block-splitting bound, and a Hilbert–Gram conditional cancellation inequality.

<a id="sec-3-1"></a>
### 3.1. Cross-base CRT unit lift and disjoint plateau bands

To apply a single composite exponential-sum estimate across prime components drawn from *different* bases $b_1, \dots, b_s$ (such as $b_1 = 2$ and $b_2 = 3$), we lift the local base powers $b_i^n \bmod p_i$ simultaneously into a single unit $\gamma \in (\mathbb{Z}/Q\mathbb{Z})^\times$.

<a id="lemma-3-1"></a>
> **Lemma 3.1 (Cross-base CRT unit lift).** Let $p_1, \dots, p_s$ be pairwise distinct primes, let $b_1, \dots, b_s \in \mathbb{N}$ satisfy $\gcd(b_i, p_i) = 1$, and let $A_1, \dots, A_s \in \mathbb{Z}$ satisfy $\gcd(A_i, p_i) = 1$. Set $Q := \prod_{i=1}^s p_i$. Then there exist integers $\gamma$ and $A$, both coprime to $Q$, such that for every $1 \le i \le s$:
>
> 1. $\gamma \equiv b_i \pmod{p_i}$ and $\operatorname{ord}_{p_i}(\gamma) = \operatorname{ord}_{p_i}(b_i)$;
>
> 2. for every integer $n \ge 0$,
>   <a id="eq-3-1"></a>
>   $$
>   \prod_{i=1}^{s} e_{p_i}\bigl(A_i b_i^n\bigr) = e_Q\bigl(A \gamma^n\bigr). \tag{3.1}
>   $$

*Proof.* Put $M_i := Q / p_i = \prod_{j \ne i} p_j$. Since the primes $p_i$ are pairwise distinct, $\gcd(M_i, p_i) = 1$, so there exist integers $u_i$ with $M_i u_i \equiv 1 \pmod{p_i}$. Define

$$
\gamma := \sum_{i=1}^s M_i u_i b_i, \qquad A := \sum_{i=1}^s M_i A_i.
$$

Modulo each $p_i$, every term $j \ne i$ has $p_i \mid M_j$, so $\gamma \equiv M_i u_i b_i \equiv b_i \pmod{p_i}$ and $A \equiv M_i A_i \pmod{p_i}$. Since $\gcd(b_i, p_i) = \gcd(M_i, p_i) = \gcd(A_i, p_i) = 1$, both $\gamma$ and $A$ are coprime to every prime divisor $p_i$ of $Q$, hence coprime to $Q$. The equality $\gamma \equiv b_i \pmod{p_i}$ yields $\operatorname{ord}_{p_i}(\gamma) = \operatorname{ord}_{p_i}(b_i)$ immediately. Finally, for every $n \ge 0$,

$$
\frac{A \gamma^n}{Q} = \sum_{i=1}^s \frac{A_i \gamma^n}{p_i} \equiv \sum_{i=1}^s \frac{A_i b_i^n}{p_i} \pmod{\mathbb{Z}},
$$

because $p_i \mid (\gamma^n - b_i^n)$. Exponentiating $2\pi\mathrm{i}(\cdot)$ gives [(3.1)](#eq-3-1). $\square$

<a id="lemma-3-2"></a>
> **Lemma 3.2 (Disjointness of multi-scale and cross-base plateau bands).** 1. For every integer $R \ge 1$ and every $1 \le \ell \le R$,
>   <a id="eq-3-2"></a>
>   $$
>   \frac{1 + \frac{1}{4R}}{\ell + \frac{1}{2}} < \frac{1}{\ell}, \qquad 2 \le \frac{2R + 1}{\ell + \frac{1}{2}}, \qquad \text{and}\quad \ell < R \implies \frac{1}{\ell + 1} < \frac{1 + \frac{1}{4R}}{\ell + \frac{1}{2}}. \tag{3.2}
>   $$
>
> 2. For every $N > 0$, $N < \frac{5}{6} N \frac{\log 3}{\log 2}$.

*Proof.* In (1), cross-multiplying the first inequality reduces to $\ell/(4R) < 1/2$, which holds since $\ell \le R$ gives $\ell/(4R) \le 1/4$. The second holds because $\ell + 1/2 \le R + 1/2 = (2R+1)/2$. For the third, $\ell + 1/2 < (\ell + 1)(1 + \frac{1}{4R})$ holds already since $\ell + 1/2 < \ell + 1$. In (2), $2^6 = 64 < 243 = 3^5$ gives $6\log 2 < 5\log 3$, i.e., $1 < \frac{5}{6}\frac{\log 3}{\log 2}$. $\square$

<a id="sec-3-2"></a>
### 3.2. Block splitting, Gram cancellation, and proof of Theorem [1.2](#theorem-1-2)

We isolate the two elementary harmonic-analysis lemmas that turn blockwise exponential-sum savings into window-averaged and bin-conditioned cancellation.

<a id="lemma-3-3"></a>
> **Lemma 3.3 (Block-splitting window average).** Let $g : \mathbb{N} \to \mathbb{C}$ satisfy $|g(n)| \le 1$ for all $n$. Let $N, L, t \in \mathbb{N}$ with $L, t \ge 1$, and suppose $C \ge 0$ and $\varepsilon \in \mathbb{R}$ satisfy $\bigl|\sum_{n=a}^{a+t-1} g(n)\bigr| \le C t^{1-\varepsilon}$ for every $a$ with $N \le a$ and $a + t \le N + L$. Then
>
> <a id="eq-3-3"></a>
> $$
> \left|\frac{1}{L}\sum_{n=N}^{N+L-1} g(n)\right| \le C t^{-\varepsilon} + \frac{t}{L}. \tag{3.3}
> $$

*Proof.* Write $L = q t + r$ with $0 \le r < t$. Partition $[N, N + L)$ into $q$ consecutive blocks $[N + j t, N + (j+1)t)$ ($0 \le j < q$) plus a final tail of length $r < t$. By the triangle inequality,

$$
\left|\sum_{n=N}^{N+L-1} g(n)\right| \le q \cdot C t^{1-\varepsilon} + r \le \frac{L}{t} C t^{1-\varepsilon} + t = L C t^{-\varepsilon} + t.
$$

Dividing by $L$ gives [(3.3)](#eq-3-3). $\square$

<a id="lemma-3-4"></a>
> **Lemma 3.4 (Hilbert–Gram conditional cancellation).** Let $W \subset \mathbb{N}$ be a finite nonempty window, let $M \ge 1$, and let $f_1, \dots, f_M : \mathbb{N} \to \mathbb{C}$ satisfy $|f_p(n)| = 1$ for all $p, n$ and $\bigl|\mathbb{E}_{n \in W} f_p(n)\overline{f_q(n)}\bigr| \le \delta$ for all $p \ne q$ ($\delta \ge 0$).
>
> 1. For every weight $w : \mathbb{N} \to \mathbb{C}$,
>   <a id="eq-3-4"></a>
>   $$
>   \frac{1}{M}\sum_{p=1}^M \left|\mathbb{E}_{n \in W} w(n)\overline{f_p(n)}\right|^2 \le \left(\frac{1}{M} + \delta\right) \mathbb{E}_{n \in W} |w(n)|^2. \tag{3.4}
>   $$
>
> 2. For every $J \ge 1$, every partition map $\mathrm{bin} : \mathbb{N} \to \{1, \dots, J\}$, and every $v : \mathbb{N} \to \mathbb{C}$ with $|v(n)| \le 1$,
>   <a id="eq-3-5"></a>
>   $$
>   \frac{1}{M}\sum_{p=1}^M \left(\sum_{j=1}^J \left|\mathbb{E}_{n \in W} \mathbf{1}_{\{\mathrm{bin}(n) = j\}} v(n)\overline{f_p(n)}\right|\right)^2 \le J\left(\frac{1}{M} + \delta\right). \tag{3.5}
>   $$

*Proof.* For (1), put $c_p := \mathbb{E}_{n \in W} w(n)\overline{f_p(n)}$ and $S := \sum_{p=1}^M |c_p|^2$. By Cauchy–Schwarz on $W$,

$$
\begin{aligned}
S &= \sum_{p=1}^M \overline{c_p}\,\mathbb{E}_{n \in W} w(n)\overline{f_p(n)}
= \mathbb{E}_{n \in W}\!\left(w(n)\overline{\sum_{p=1}^M c_p f_p(n)}\right) \\
&\le \left(\mathbb{E}_{n \in W} |w|^2\right)^{1/2} \left(\mathbb{E}_{n \in W} \left|\sum_{p=1}^M c_p f_p\right|^2\right)^{1/2}.
\end{aligned}
$$

Expanding the second factor via $|f_p(n)| = 1$ and the pairwise bound $|\mathbb{E}_W f_p\overline{f_q}| \le \delta$ ($p \ne q$), and applying $\sum_{p \ne q} |c_p||c_q| \le (\sum_p |c_p|)^2 \le M S$, we obtain

$$
\mathbb{E}_{n \in W}\left|\sum_{p=1}^M c_p f_p(n)\right|^2 = \sum_{p=1}^M |c_p|^2 + \sum_{p \ne q} c_p \overline{c_q}\,\mathbb{E}_W f_p \overline{f_q} \le (1 + M\delta) S.
$$

Hence $S^2 \le (1 + M\delta) S \,\mathbb{E}_W |w|^2$, and dividing by $M S$ (trivial when $S = 0$) yields [(3.4)](#eq-3-4).

For (2), apply Cauchy–Schwarz over $1 \le j \le J$ to bound $\bigl(\sum_{j=1}^J |u_{p,j}|\bigr)^2 \le J \sum_{j=1}^J |u_{p,j}|^2$, swap the sums over $p$ and $j$, and apply [(3.4)](#eq-3-4) to each $w_j(n) = \mathbf{1}_{\{\mathrm{bin}(n)=j\}} v(n)$:

$$
\frac{1}{M}\sum_{p=1}^M \left(\sum_{j=1}^J |u_{p,j}|\right)^2 \le J\left(\frac{1}{M} + \delta\right) \sum_{j=1}^J \mathbb{E}_{n \in W} \mathbf{1}_{\{\mathrm{bin}(n)=j\}} |v(n)|^2 \le J\left(\frac{1}{M} + \delta\right),
$$

because the indicator functions partition $W$ and $|v(n)| \le 1$. $\square$

*Proof of Theorem [1.2](#theorem-1-2).* First verify the zero-jump plateau formula on $W_N^{(R)} = [N, (1 + \frac{1}{4R})N) \cap \mathbb{Z}$. Fix any base $b \ge 2$, $1 \le \ell \le R$, and $p \in \mathcal{Q}_{N,\ell}^{(b,R)}$ as in [(1.4)](#eq-1-4). For $n \in W_N^{(R)}$ and large $N$, we have $A_b + 2\log_2 N - 1 \le K_b(n) \le (1 + \frac{1}{4R})A_b + 2\log_2(2N)$. Thus $\ell p \le A_b \le K_b(n)$, while

$$
\left(\ell + \frac{1}{2}\right)p > \left(1 + \frac{1}{4R}\right)A_b + 3\left(\ell + \frac{1}{2}\right)\log_2 N > K_b(n) + \frac{1}{2},
$$

so $K_b(n) \in [\ell p, \ell p + (p-1)/2 - 1]$ throughout $n \in W_N^{(R)}$ (with $2K_b(n) + 1 < p^2$ for large $N$). By Lemma [3.2](#lemma-3-2)(1), the bands $\mathcal{Q}_{N,\ell}^{(b,R)}$ ($1 \le \ell \le R$) are pairwise disjoint of positive width; discarding primes with $\operatorname{ord}_p(b) \le N^{1/3}$ removes only prime divisors of $\prod_{d \le N^{1/3}}(b^d - 1) = \exp(O_b(N^{2/3}))$, leaving $M_{b,R} \asymp_{b,R} N/\log N$ primes by the Prime Number Theorem. Since $S_{\ell-1} \in [2, \pi)$ is a fixed positive rational, choosing $N \ge N_0(b, R, |h|)$ guarantees $p \nmid b h\,\mathrm{num}(S_{\ell-1})\mathrm{den}(S_{\ell-1})$, so Theorem [1.1](#theorem-1-1)(1) yields

<a id="eq-3-6"></a>
$$
e\bigl(h X_{p,n}^{(b)}\bigr) = e_p\bigl(A_{p,\ell,h}\, b^n\bigr), \qquad A_{p,\ell,h} \equiv h\left(\frac{-1}{p}\right) S_{\ell-1} \pmod p, \quad p \nmid A_{p,\ell,h}. \tag{3.6}
$$

We now prove (2) directly. Given $(p_1, \dots, p_r)$ pairwise distinct with $p_i \in \mathcal{Q}_{N,\ell_i}^{(b_i, R)}$ and $\mathbf{h} \ne \mathbf{0}$, discard all indices with $h_i = 0$, leaving $1 \le s \le r$ active distinct primes $p_{i_1}, \dots, p_{i_s}$. By [(3.6)](#eq-3-6) and Lemma [3.1](#lemma-3-1), for $N \ge N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$,

$$
\exp\!\left(2\pi\mathrm{i}\sum_{a=1}^s h_{i_a} X_{p_{i_a}, n}^{(b_{i_a})}\right) = e_Q\bigl(A \gamma^n\bigr), \qquad Q = \prod_{a=1}^s p_{i_a},
$$

with $\gcd(A, Q) = \gcd(\gamma, Q) = 1$ and $\operatorname{ord}_{p_{i_a}}(\gamma) = \operatorname{ord}_{p_{i_a}}(b_{i_a}) > N^{1/3}$. Since $Q \ll_{\mathbf{b}} N^s \le N^r$, setting $\delta_r = 1/(5r)$ and block length $t = \lfloor N^{1/4}\rfloor$ satisfies $t > Q^{\delta_r}$ and $\operatorname{ord}_{p_{i_a}}(\gamma) > Q^{\delta_r}$ for large $N$. Applying Bourgain–Chang [[17](#ref-bourgain-chang2006), Corollary 4.5] on each length $t$ subblock of $W_N^{(R)}$ (noting that shifting $n \mapsto n + a$ multiplies $A$ by the unit $\gamma^a \bmod Q$) yields $\bigl|\sum_{n=a}^{a+t-1} e_Q(A\gamma^n)\bigr| \ll t^{1 - \varepsilon_{\mathrm{BC}}(s, \delta_r)}$. Lemma [3.3](#lemma-3-3) on $W_N^{(R)}$ (length $L \asymp N/R$) then yields [(1.6)](#eq-1-6) with $\eta_r := \min\bigl(1/2,\, \min_{1 \le s \le r} \frac{1}{4}\varepsilon_{\mathrm{BC}}(s, \frac{1}{5r})\bigr) > 0$. For $(b_1, b_2) = (2, 3)$ and $R = 1$, Lemma [3.2](#lemma-3-2)(2) confirms $\mathcal{Q}_{N,1}^{(2,1)} \subset (\frac{5}{6}N, N]$ and $\mathcal{Q}_{N,1}^{(3,1)} \subset (\frac{5}{6}N\log_2 3, N\log_2 3]$ are disjoint.

For (1), put $f_p(n) := e(h X_{p,n}^{(b)})$ for $p \in \mathcal{Q}_N^{(b,R)}$. For distinct $p, q \in \mathcal{Q}_N^{(b,R)}$, $Q = pq \le A_b^2 = (\log_2 b)^2 N^2$, so for $N \ge N_0(b, R, |h|)$ we have $Q^{1/12} < t = \lfloor N^{1/4}\rfloor < N^{1/3} < \min(\operatorname{ord}_p(b), \operatorname{ord}_q(b))$. Applying Lemma [3.1](#lemma-3-1) (with $s = 2$, $b_1 = b_2 = b$), Bourgain–Chang [[17](#ref-bourgain-chang2006), Corollary 4.5] at $(2, 1/12)$, and Lemma [3.3](#lemma-3-3) (with $L \asymp N/R$) gives $|\mathbb{E}_{W_N^{(R)}} f_p \overline{f_q}| \ll N^{-\eta} + R N^{-3/4} \ll R N^{-\eta}$ where $\eta := \min(3/4, \frac{1}{4}\varepsilon_{\mathrm{BC}}(2, 1/12)) > 0$ is absolute. Applying Lemma [3.4](#lemma-3-4)(2) with $v(n) = e(h E_{b,n})$ and $\mathrm{bin}(n) = j \iff U_n^{(b)} \in I_j$ proves [(1.5)](#eq-1-5). $\square$

<a id="sec-4"></a>
## 4. Hexadecimal BBP Structure and the Odd-Denominator Zero-Relation

We now turn to the classical hexadecimal BBP series [[7](#ref-bailey-borwein-plouffe1997)], establishing its integral identity, resultant coprimality, exact non-autonomous shift conjugacy, and modulo $8$ four-character splitting, which produces the odd-denominator finite zero-relation $Z_n$ of Theorem [1.3](#theorem-1-3)(1).

<a id="sec-4-1"></a>
### 4.1. BBP integral, resultant coprimality, and shift conjugacy

Define the rational BBP summand, partial head, and analytic tail for $k, n \ge 0$ by

<a id="eq-4-1"></a>
$$
a(k) := \frac{4}{8k+1} - \frac{2}{8k+4} - \frac{1}{8k+5} - \frac{1}{8k+6}, \quad H_n := \sum_{k=0}^n 16^{n-k} a(k), \quad \tau_n := \sum_{j=0}^\infty \frac{a(n+1+j)}{16^{j+1}}. \tag{4.1}
$$

Define also the Bailey–Crandall [[8](#ref-bailey-crandall2001)] non-autonomous orbit $x_0(y) := \{y\}$, $x_{n+1}(y) := \{16 x_n(y) + a(n)\}$ ($n \ge 0$).

<a id="proposition-4-1"></a>
> **Proposition 4.1 (Hexadecimal BBP formula, resultant coprimality, and shift conjugacy).** For all integers $k, n \ge 0$ and every real $y \in \mathbb{R}$:
>
> 1. Writing $P(k) := 120 k^2 + 151 k + 47$ and $V(k) := (8k+1)(2k+1)(8k+5)(4k+3)$, we have $a(k) = P(k)/V(k)$, $0 < a(k) < 15/(8k+1)^2$, and odd reduced denominators for $a(k)$ and $H_n$. Moreover, for every prime $p \ge 7$, $\gcd(P(k), V(k))$ is coprime to $p$.
>
> 2. Setting $B(u) := 4 - 2 u^3 - u^4 - u^5$, we have $a(k)/16^k = \int_0^1 B(u)(u^8/16)^k\, du$,
>   $$
>   \pi = \int_0^1 \frac{B(u)}{1 - u^8/16}\, du = \sum_{k=0}^\infty \frac{a(k)}{16^k}, \qquad \left|\pi - \sum_{k=0}^{n-1} \frac{a(k)}{16^k}\right| \le \frac{5}{16^n}.
>   $$
>
> 3. $H_n + \tau_n = 16^n \pi$, with $0 < \tau_n < 1/(8n+9)^2$, and the non-autonomous BBP orbit obeys the exact shift conjugacy
>   <a id="eq-4-2"></a>
>   $$
>   x_{n+1}(y) = \bigl\{16^{n+1} y + H_n\bigr\} = \bigl\{16^{n+1}(y + \pi/16) - \tau_n\bigr\}. \tag{4.2}
>   $$

*Proof.* For (1), clearing common denominators in [(4.1)](#eq-4-1) using $2/(8k+4) = 1/(4k+2)$ and factoring $1/2$ out of $8k+4$ and $8k+6$ yields $a(k) = P(k)/V(k)$ with odd denominator $V(k)$, so $\operatorname{den}(a(k))$ is odd; since $H_{n+1} = 16 H_n + a(n+1)$, $\operatorname{den}(H_n)$ is odd by induction. Because $P(k), V(k) > 0$ and direct expansion gives the polynomial identity

$$
15 V(k) - P(k)(8k+1)^2 = (8k+1)\bigl(472 k^2 + 583 k + 178\bigr) > 0 \qquad (k \ge 0),
$$

dividing by $V(k)(8k+1)^2$ yields $0 < a(k) < 15/(8k+1)^2$ for every $k \ge 0$. For any linear factor $c k + d$ of $V(k)$, eliminating $k$ gives $\operatorname{Res}(P, ck+d) = 120 d^2 - 151 c d + 47 c^2$, which evaluates at $(8,1), (2,1), (8,5), (4,3)$ to $1920 = 2^7\cdot 3\cdot 5$, $6$, $-32$, and $20$. Every resultant is $\{2, 3, 5\}$-smooth, so no prime $p \ge 7$ divides both $P(k)$ and $V(k)$.

For (2), integrating $\int_0^1 u^m\, du = 1/(m+1)$ termwise on $B(u)(u^8/16)^k$ reproduces $a(k)/16^k$. Factoring

$$
\begin{aligned}
B(u) &= (1 - u)(2 + u^2)(u^2 + 2u + 2), \\
16 - u^8 &= (2 - u^2)(u^2 - 2u + 2)(2 + u^2)(u^2 + 2u + 2)
\end{aligned}
$$

reduces the integrand cleanly to

$$
\frac{B(u)}{1 - u^8/16} = \frac{16(1 - u)}{(2 - u^2)(u^2 - 2u + 2)} = \frac{8 - 4u}{u^2 - 2u + 2} - \frac{4u}{2 - u^2}.
$$

An explicit antiderivative on $[0, 1]$ is $4\arctan(u - 1) - 2\log(u^2 - 2u + 2) + 2\log(2 - u^2)$, whose difference between $u = 1$ and $u = 0$ equals $(0 - 0 + 0) - (-\pi - 2\log 2 + 2\log 2) = \pi$. Subtracting the geometric partial sum leaves $\int_0^1 \frac{B(u)}{1 - u^8/16}(u^8/16)^n\, du$, bounded in magnitude by $(16/15)\cdot 4 \cdot 16^{-n} < 5/16^n$, proving $\sum_{k=0}^\infty a(k)/16^k = \pi$.

For (3), multiplying $\pi = \sum_{k=0}^n a(k)/16^k + 16^{-n}\tau_n$ by $16^n$ gives $H_n + \tau_n = 16^n\pi$. By (1), $a(n+1+j) < 15/(8n+9)^2$ for all $j \ge 0$, so $0 < \tau_n < \frac{15}{(8n+9)^2}\sum_{j=0}^\infty 16^{-(j+1)} = \frac{1}{(8n+9)^2}$. Finally, induction on $n$ gives $x_{n+1}(y) = \{16^{n+1} y + H_n\}$ because $\{16\{z\} + r\} = \{16 z + r\}$ for $z, r \in \mathbb{R}$ and $H_{n+1} = 16 H_n + a(n+1)$; substituting $H_n = 16^n\pi - \tau_n = 16^{n+1}(\pi/16) - \tau_n$ yields [(4.2)](#eq-4-2). $\square$

**Remark (Algebraic invariants and four-pole linear independence).** The numerator $P(k) = 120k^2 + 151k + 47$ has prime discriminant $241$ (hence is irreducible over $\mathbb{Q}$). Note that Weil's bound [[49](#ref-weil1948)] on $\sum_k e_p(h a(k))$ sums over regular arguments where $a(k)$ has zero $p$-primary component, whereas the BBP prime phase comes entirely from the omitted pole classes. On the $4$-pole space $\{8k+1, 8k+4, 8k+5, 8k+6\}$, put $J_r := \sum_{k=0}^\infty 16^{-k}/(8k+r) = \int_0^1 u^{r-1}(1 - u^8/16)^{-1}\, du$ ($r \in \{1, 4, 5, 6\}$). Elementary partial fractions evaluate $J_4 = \frac{1}{2}\log(5/3)$, $J_6 = \log 3 - \pi + 2\arctan 2$, $J_1 + \frac{1}{4}J_5 = \frac{1}{\sqrt{2}}\bigl(\log(1+\sqrt{2}) + \arctan(1/\sqrt{2})\bigr)$, and $J_1 - \frac{1}{4}J_5 = \frac{1}{4}\log 5 + \frac{1}{2}\arctan 2$. Thus any rational combination $L = c_1 J_1 + c_4 J_4 + c_5 J_5 + c_6 J_6$ becomes an algebraic linear form in the six logarithms $\log 3$, $\log 5$, $\log(1+\sqrt{2})$, $\log(-1) = \mathrm{i}\pi$, $\log\frac{1+2\mathrm{i}}{1-2\mathrm{i}} = 2\mathrm{i}\arctan 2$, and $\log\frac{\sqrt{2}+\mathrm{i}}{\sqrt{2}-\mathrm{i}} = 2\mathrm{i}\arctan(1/\sqrt{2})$. These six logarithms are $\mathbb{Q}$-linearly independent: separating real and imaginary parts, $3^{a_1} 5^{a_2} (1+\sqrt{2})^{a_3} = 1$ forces $a_1 = a_2 = a_3 = 0$ via the norm $N_{\mathbb{Q}(\sqrt{2})/\mathbb{Q}}$, while in $\mathcal{O}_{\mathbb{Q}(\sqrt{2},\mathrm{i})}$ the ideals $(1+2\mathrm{i})$ and $(1-2\mathrm{i})$ are coprime above $5$ (coprime to $3$) and $(\sqrt{2}+\mathrm{i})$ and $(\sqrt{2}-\mathrm{i})$ are coprime above $3$, forcing $a_5 = a_6 = a_4 = 0$. Setting $u = (c_1 + 4c_5)/2$ and $v = (c_1 - 4c_5)/2$, the six algebraic coefficients of $L$ vanish simultaneously only when $u = c_6 = c_6 - c_4/2 = v/4 + c_4/2 = 0$, i.e., $c_1 = c_4 = c_5 = c_6 = 0$. By Baker's theorem on linear forms in logarithms [[10](#ref-baker1966), [11](#ref-baker1967)], every nonzero rational combination of $J_1, J_4, J_5, J_6$ is transcendental and in particular nonzero, precluding any $4$-pole zero-relation; passing to the modulo $8$ splitting below introduces the odd-denominator zero-relation $Z_n$ directly.

<a id="sec-4-2"></a>
### 4.2. Mod $8$ four-character splitting and the zero-relation $Z_n$

Let $\chi_0, \chi_{-4}, \chi_8, \chi_{-8}$ be the four Dirichlet characters modulo $8$, vanishing on even integers and taking values on $(1, 3, 5, 7) \bmod 8$ given respectively by $(1, 1, 1, 1)$, $(1, -1, 1, -1)$, $(1, -1, -1, 1)$, and $(1, 1, -1, -1)$ (so $\chi_8(p) = \bigl(\frac{2}{p}\bigr)$ for odd $p$). For $n \ge 0$, define the even-character and odd-character partial heads

$$
\begin{aligned}
H_n^{\mathrm{even}} &:= 16^n\!\left(\sum_{j=0}^{4n+2} \frac{2\,\chi_8(2j+1)}{(2j+1) 2^j} - \sum_{j=0}^{2n+1} \frac{4^{-j}}{2j+1} - \frac{1}{2}\sum_{j=0}^{n} \frac{16^{-j}}{2j+1}\right), \\
H_n^{\mathrm{odd}} &:= 16^n\!\left(\sum_{j=0}^{4n+2} \frac{2\,\chi_{-8}(2j+1)}{(2j+1) 2^j} + \sum_{j=0}^{2n+1} \frac{\chi_{-4}(2j+1)}{(2j+1) 4^j}\right),
\end{aligned}
$$

and define the rescaled zero-relation $Z_n := 4 H_n^{\mathrm{even}}$ together with the one-step increments

$$
\begin{aligned}
a^{\mathrm{even}}(n) &:= \frac{4}{8n-1} + \frac{2}{8n+1} - \frac{1}{4n+1} - \frac{1}{8n+3} - \frac{1}{2(2n+1)} - \frac{1}{2(8n+5)} - \frac{1}{4(4n+3)}, \\
a^{\mathrm{odd}}(n) &:= -\frac{4}{8n-1} + \frac{2}{8n+1} + \frac{1}{4n+1} + \frac{1}{8n+3} - \frac{1}{2(8n+5)} - \frac{1}{4(4n+3)},
\end{aligned}
$$

and $z(n) := 4 a^{\mathrm{even}}(n)$ ($n \ge 1$). For comparison with Bailey's compendium of BBP-type zero-relations [[6](#ref-bailey2023), Formula (111)], put $c := (8, -8, -4, -8, -2, -2, 1, 0)$ (the negative of Bailey's coefficient vector) and define the corresponding partial head

$$
G_n := \sum_{k=0}^{n} 16^{n-k} \sum_{j=1}^{8} \frac{c_j}{8k + j} \qquad (n \ge 0).
$$

<a id="proposition-4-2"></a>
> **Proposition 4.2 (Exact four-character splitting, Bailey shift identity, and $O(n^{-2})$ decay of $Z_n$).** 1. For every $n \ge 0$, $a^{\mathrm{even}}(n) + a^{\mathrm{odd}}(n) = a(n)$ and $H_n = H_n^{\mathrm{even}} + H_n^{\mathrm{odd}}$ identically in $\mathbb{Q}$.
>
> 2. With $Z_0 = -1/15$, every $n \ge 1$ satisfies $Z_n = 16 Z_{n-1} + z(n)$, where
>   <a id="eq-4-3"></a>
>   $$
>   z(n) = \frac{184320 n^5 + 385536 n^4 + 299328 n^3 + 105144 n^2 + 15918 n + 723}{(8n-1)(8n+1)(8n+3)(8n+5)(4n+1)(4n+3)(2n+1)}, \tag{4.3}
>   $$
>   the reduced denominator of $Z_n$ is odd for all $n \ge 0$, and $Z_n$ satisfies the exact finite shift identity
>   <a id="eq-4-4"></a>
>   $$
>   Z_n = G_n - \frac{1}{8n + 7} \qquad (n \ge 0). \tag{4.4}
>   $$
>
> 3. For every $n \ge 1$, $0 < a^{\mathrm{even}}(n) < 45/(128 n^2)$. Moreover, $\lim_{n\to\infty} H_n^{\mathrm{even}}/16^n = 0$, and for every $n \ge 1$,
>   <a id="eq-4-5"></a>
>   $$
>   -\frac{3}{32 n^2} < Z_n < 0. \tag{4.5}
>   $$

*Proof.* For (1), direct addition of the partial fractions gives $a^{\mathrm{even}}(n) + a^{\mathrm{odd}}(n) = a(n)$. At $n = 0$, direct arithmetic checks $H_0^{\mathrm{even}} = -1/60$ and $H_0^{\mathrm{odd}} = 63/20$, summing to $47/15 = H_0$. Comparing the upper limits of $H_{n+1}^{\mathrm{even}} - 16 H_n^{\mathrm{even}}$ isolates the four new indices $j \in \{4n+3, 4n+4, 4n+5, 4n+6\}$ in the first sum (with $2j+1 = 8n+7, 8n+9, 8n+11, 8n+13$ and $\chi_8 = 1, 1, -1, -1$), the two indices $j \in \{2n+2, 2n+3\}$ in the second sum, and $j = n+1$ in the third sum, yielding $H_{n+1}^{\mathrm{even}} = 16 H_n^{\mathrm{even}} + a^{\mathrm{even}}(n+1)$; the same check yields $H_{n+1}^{\mathrm{odd}} = 16 H_n^{\mathrm{odd}} + a^{\mathrm{odd}}(n+1)$. Induction on $n$ proves $H_n^{\mathrm{even}} + H_n^{\mathrm{odd}} = H_n$.

For (2), multiplying $a^{\mathrm{even}}(n)$ by $4$ clears all powers of $2$ in the denominators, and combining the seven fractions gives [(4.3)](#eq-4-3) with odd denominator. Since $Z_0 = -1/15$ also has odd denominator, $Z_n = 16 Z_{n-1} + z(n)$ preserves oddness of $\operatorname{den}(Z_n)$ for all $n \ge 0$. For [(4.4)](#eq-4-4), at $n = 0$ we have $G_0 - 1/7 = 8 - 4 - 4/3 - 2 - 2/5 - 1/3 = -1/15 = Z_0$, and for $n \ge 1$, since $G_n - 16 G_{n-1} = \sum_{j=1}^8 c_j/(8n+j)$, shifting the $1/(8k+7)$ term by one index gives

$$
\begin{aligned}
\left(G_n - \frac{1}{8n+7}\right) - 16\left(G_{n-1} - \frac{1}{8n-1}\right)
&= \frac{16}{8n-1} + \sum_{j=1}^{6} \frac{c_j}{8n+j} = z(n),
\end{aligned}
$$

proving [(4.4)](#eq-4-4) by induction. Thus $Z_n$ is the exact endpoint-shifted finite head of Bailey's infinite zero-relation [[6](#ref-bailey2023), Formula (111)]; the shift eliminates the $1/(8n+7)$ pole from $H_n^{\mathrm{even}}$ and produces the explicit $O(n^{-2})$ decay and $4/8$ top-band residues below.

For (3), rewrite $a^{\mathrm{even}}(n)$ by pairing $\frac{2}{8n+1} - \frac{1}{4n+1} = \frac{2}{(8n+1)(8n+2)}$ and splitting $\frac{4}{8n-1}$ with weights $1, 2, 1/2, 1/2$ against the four remaining negative terms:

$$
a^{\mathrm{even}}(n) = \frac{2}{(8n+1)(8n+2)} + \frac{1}{8n-1}\!\left(\frac{4}{8n+3} + \frac{10}{8n+4} + \frac{3}{8n+5} + \frac{7/2}{8n+6}\right).
$$

For every $n \ge 1$, every denominator product strictly exceeds $64 n^2$ (the smallest being $(8n-1)(8n+3) = 64 n^2 + 16n - 3 > 64 n^2$), while the five numerators sum to $45/2$; hence $0 < a^{\mathrm{even}}(n) < 45/(128 n^2)$.

To prove $H_n^{\mathrm{even}}/16^n \to 0$, note that for any $r \in (0, 1)$, $\sum_{j=0}^\infty r^j/(2j+1) = \int_0^1 \frac{du}{1 - r u^2} = \frac{1}{2\sqrt{r}}\log\frac{1+\sqrt{r}}{1-\sqrt{r}}$, giving $\sum_{j=0}^\infty 4^{-j}/(2j+1) = \log 3$ and $\frac{1}{2}\sum_{j=0}^\infty 16^{-j}/(2j+1) = \log\frac{5}{3}$. Grouping the first sum of $H_n^{\mathrm{even}}/16^n$ in blocks of four terms ($j = 4k + r$, $r \in \{0, 1, 2, 3\}$) uses the polynomial $2 - u^2 - u^4/2 + u^6/4$ and geometric ratio $u^8/16$:

$$
\sum_{j=0}^\infty \frac{2\,\chi_8(2j+1)}{(2j+1) 2^j} = \int_0^1 \frac{2 - u^2 - u^4/2 + u^6/4}{1 - u^8/16}\, du = \int_0^1 \frac{8 - 4u^2}{4 + u^4}\, du = \log 5,
$$

using the factorization $4 + u^4 = (u^2 - 2u + 2)(u^2 + 2u + 2)$ and antiderivative $\log\frac{u^2 + 2u + 2}{u^2 - 2u + 2}$ on $[0, 1]$. Thus $H_n^{\mathrm{even}}/16^n \to \log 5 - \log 3 - \log\frac{5}{3} = 0$. Telescoping $H_{n+M}^{\mathrm{even}}/16^{n+M} - H_n^{\mathrm{even}}/16^n = \sum_{\ell=1}^M 16^{-\ell} a^{\mathrm{even}}(n+\ell)$ and letting $M \to \infty$ gives $H_n^{\mathrm{even}} = -\sum_{\ell=1}^\infty 16^{-\ell} a^{\mathrm{even}}(n+\ell)$. Since $0 < a^{\mathrm{even}}(n+\ell) < 45/(128 n^2)$ and $\sum_{\ell=1}^\infty 16^{-\ell} = 1/15$, multiplying by $4$ yields

$$
-\frac{3}{32 n^2} = -4 \cdot \frac{1}{15}\cdot \frac{45}{128 n^2} < Z_n < 0 \qquad (n \ge 1),
$$

proving [(4.5)](#eq-4-5). $\square$

<a id="sec-4-3"></a>
### 4.3. Top-band residue, exact CRT numerator, and proof of Theorem [1.3](#theorem-1-3)(1)

We determine the exact top-band modulo $p$ residue of $Z_n$ on $W_N = [N, 9N/8) \cap \mathbb{Z}$ and prove coprimality of the combined two-prime CRT numerator.

<a id="proposition-4-3"></a>
> **Proposition 4.3 (Top-band residue and CRT numerator coprimality for $Z_n$).** 1. Let $p$ be an odd prime and $N, n \in \mathbb{N}$ satisfy $4N + 3 < p \le \frac{9}{2} N$ and $N \le n < \frac{9}{8} N$. Then $p Z_n \in \mathbb{Z}_{(p)}$ and
>   <a id="eq-4-6"></a>
>   $$
>   p Z_n \equiv 16^n c_p(n) \pmod{p}, \qquad c_p(n) := \begin{cases} 4, & p \le 4n + 3, \\ 8, & p > 4n + 3. \end{cases} \tag{4.6}
>   $$
>
> 2. Let $p \ne q$ be distinct odd primes, let $h \in \mathbb{Z} \setminus \{0\}$ satisfy $|h| < \min(p, q)$, and let $c_p, c_q \in \{4, 8\}$. Then $A := h(c_p q - c_q p)$ satisfies $\gcd(A, pq) = 1$, and for every $n \ge 0$,
>   <a id="eq-4-7"></a>
>   $$
>   e_p\bigl(h c_p 16^n\bigr)\,\overline{e_q\bigl(h c_q 16^n\bigr)} = e_{pq}\bigl(A \cdot 16^n\bigr). \tag{4.7}
>   $$

*Proof.* For (1), examine the three finite sums in $Z_n = 4 H_n^{\mathrm{even}}$, where each odd denominator $m = 2j + 1$ appears with power $2$ controlled by Fermat's theorem and Euler's criterion:

- First sum ($m = 2j+1 \le 8n+5$): since $p \le \frac{9}{2}N < 8N + 5 \le 8n + 5 < 9N + 5 < 12N + 9 < 3p$, the index $j = (p-1)/2$ ($m = p$) is the unique multiple of $p$ in this sum. Its contribution to $p Z_n$ is $4 \cdot 16^n \cdot 2\chi_8(p) \cdot 2^{-(p-1)/2} \equiv 8 \cdot 16^n \chi_8(p)^2 = 8 \cdot 16^n \pmod p$ because $2^{(p-1)/2} \equiv \chi_8(p) \pmod p$ and $\chi_8(p)^2 = 1$.

- Second sum ($m = 2j+1 \le 4n+3$): we have $4n + 3 < \frac{9}{2}N + 3 < 3p$, so $m = p$ appears if and only if $p \le 4n+3$, in which case $j = (p-1)/2$ contributes $-4 \cdot 16^n \cdot 4^{-(p-1)/2} \equiv -4 \cdot 16^n \pmod p$ by Fermat's theorem $2^{p-1} \equiv 1 \pmod p$.

- Third sum ($m = 2j+1 \le 2n+1$): since $2n + 1 < \frac{9}{4}N + 1 < 4N + 3 < p$, every denominator is strictly less than $p$ and hence coprime to $p$.

Adding the three channels yields $p Z_n \in \mathbb{Z}_{(p)}$ and $p Z_n \equiv 16^n(8 - 4\,\mathbf{1}_{p \le 4n+3}) = 16^n c_p(n) \pmod p$.

For (2), because $p \nmid h$, $p \nmid c_p$ (as $c_p \in \{4, 8\}$ and $p$ is odd), and $p \nmid q$, we have $p \nmid h c_p q$, hence $p \nmid A = h(c_p q - c_q p)$; symmetrically $q \nmid A$, so $\gcd(A, pq) = 1$. Finally, $\frac{h c_p 16^n}{p} - \frac{h c_q 16^n}{q} = \frac{h(c_p q - c_q p) 16^n}{pq} = \frac{A \cdot 16^n}{pq}$, proving [(4.7)](#eq-4-7). $\square$

*Proof of Theorem [1.3](#theorem-1-3)(1).* The splitting, oddness of $\operatorname{den}(Z_n)$, rational forcing [(4.3)](#eq-4-3), Bailey shift identity [(4.4)](#eq-4-4), and decay [(1.7)](#eq-1-7) are proved in Proposition [4.2](#proposition-4-2); in particular, $|e(h Z_n) - 1| \le 2\pi |h| |Z_n| = O(|h| N^{-2})$ on $W_N$, so $\mathbb{E}_{W_N} e(h Z_n) = 1 + O(|h| N^{-2}) \to 1$. For the prime band $\mathcal{P}_N^{(Z)} := \{p \text{ prime} : 4N+3 < p \le \frac{9}{2}N,\; \operatorname{ord}_p(16) > N^{1/3}\}$ (of size $M_Z \sim N/(2\log N)$), Proposition [4.3](#proposition-4-3)(1) gives $f_p(n) := e(h X_{p,n}^{(Z)}) = e_p(h c_p(n) 16^n)$ with at most one jump across $W_N$ (at $n = \lceil(p-3)/4\rceil$). For distinct $p, q \in \mathcal{P}_N^{(Z)}$ and $N > |h|$, splitting $W_N$ at the at most two jump points leaves at most three subintervals on each of which Proposition [4.3](#proposition-4-3)(2) gives $f_p(n)\overline{f_q(n)} = e_{pq}(A \cdot 16^n)$ with $\gcd(A, pq) = 1$. Applying Bourgain–Chang [[17](#ref-bourgain-chang2006), Corollary 4.5] on blocks of length $t = \lfloor N^{1/4}\rfloor$ and Lemma [3.3](#lemma-3-3) on each subinterval gives $|\mathbb{E}_{W_N} f_p\overline{f_q}| \ll N^{-\eta}$, and Lemma [3.4](#lemma-3-4)(2) with $v(n) = e(h Z_n)$ establishes one-prime-deleted conditional cancellation [(1.5)](#eq-1-5) for $Z_n$. $\square$

**Remark (Fourier duality and $1$-pole universality).** Three structural features illuminate Theorem [1.3](#theorem-1-3)(1). First, if $Z_n \equiv U_n^{(Z)} + V_n^{(Z)} \pmod 1$ is split into small- and large-prime parts without deleting a prime, then $V_n^{(Z)} \equiv -U_n^{(Z)} + O(N^{-2}) \pmod 1$ forces the intact conditioned sum $\frac{1}{N}\sum_{j < J}\bigl|\sum_{n < N, U_n^{(Z)} \in I_j} e(h V_n^{(Z)})\bigr|$ to remain at least $\cos(\pi|h|/J) - O(|h|/N)$. Second, for any sequence $(U_n, V_n) \in \mathbb{T}^2$, vanishing of the conditioned sum for arbitrarily large $J$ implies $\mathbb{E}_N e(\ell U_n + h V_n) \to 0$ for every $\ell \in \mathbb{Z}$ (by approximating $e(\ell u)$ on arcs of width $1/J$), placing the original Weyl sum $\ell = h$ verbatim inside the conditional target. Third, the intact-product barrier is universal across BBP constants: even for the simplest $1$-pole constant $\log 2 = \sum_{k=1}^\infty 1/(k 2^k)$ (whose irrationality exponent is $\mu(\log 2) = 2$ [[34](#ref-liu-jiang-zhang2026)]), its head $H_n(\log 2)$ obeys one-prime deletion on $p \in (N/2, N]$ while the moving-cutoff zero-difference $2^n \sum_{k=K(n)+1}^{(R+1)K(n)} 1/(k 2^k)$ reproduces one-prime deletion across $R$ disjoint bands while converging to $0$.

<a id="sec-5"></a>
## 5. Multi-Band Zero-Heads and Companion Analytic Barriers

We complete the proof of Theorem [1.3](#theorem-1-3)(2)–(3) and establish the three companion analytic obstructions of Proposition [1.5](#proposition-1-5).

<a id="sec-5-1"></a>
### 5.1. Moving-cutoff differences, all-band zero-heads, and the irrationality wall

For integers $b, R, K \ge 1$ and $n \ge 0$, define the moving-cutoff $R$-band Euler–Beta zero-difference and all-band zero-head (given a prime $r > 6K + 1$ and rational $U \in \mathbb{Q}$) by

$$
D_n^{(R)} := b^n\bigl(S_{(2R+1)K} - S_K\bigr), \qquad Z_n^{\mathrm{all}} := b^n S_{3K} - \frac{\lfloor r^2 U \rfloor}{r^2}.
$$

<a id="proposition-5-1"></a>
> **Proposition 5.1 (Properties of $D_n^{(R)}$ and $Z_n^{\mathrm{all}}$).** 1. For all $b, R, K \ge 1$ and $n \ge 0$, we have $0 < D_n^{(R)} < 2 b^n / 2^K$, and for every prime $p > 2K + 1$, $b^n S_{(2R+1)K} - D_n^{(R)} = b^n S_K \in \mathbb{Z}_{(p)}$. If $p$ is odd with $p > 2K + 1$, $2(2R+1)K + 1 < p^2$, and $((2R+1)K) \bmod p < (p-1)/2$, then $p D_n^{(R)} \in \mathbb{Z}_{(p)}$ and
>   <a id="eq-5-1"></a>
>   $$
>   p D_n^{(R)} \equiv \left(\frac{-1}{p}\right) S_{\lfloor (2R+1)K / p \rfloor - 1}\, b^n \pmod{p}. \tag{5.1}
>   $$
>
> 2. For all $K \ge 1$, $b, n \ge 0$, every prime $r > 6K + 1$, and every $U \in \mathbb{Q}$ with $|U - b^n\pi| \le \delta$:
>   (a) $|Z_n^{\mathrm{all}}| \le 2 b^n / 2^{3K} + \delta + 1/r^2$;
>   (b) $Z_n^{\mathrm{all}} - b^n S_{3K} \in \mathbb{Z}_{(p)}$ for every prime $p \le 6K + 1$ (including $p = 2$, since $6K + 1 \ge 7$);
>   (c) every prime $p \mid \operatorname{den}(Z_n^{\mathrm{all}})$ satisfies either $p \le 6K + 1$ or $p = r$ (so $r$ is the only possible prime strictly above $6K + 1$ dividing the reduced denominator).

*Proof.* For (1), since $S_{(2R+1)K} > S_K$ (as $t_k > 0$) and $S_{(2R+1)K} < \pi$, Lemma [2.1](#lemma-2-1)(2) gives $0 < S_{(2R+1)K} - S_K < \pi - S_K \le 2/2^K$, so $0 < D_n^{(R)} < 2 b^n / 2^K$. By Lemma [2.1](#lemma-2-1)(1), every prime dividing $\operatorname{den}(S_K)$ is at most $2K+1$, so $b^n S_K \in \mathbb{Z}_{(p)}$ for $p > 2K + 1$. Thus $p b^n S_K \equiv 0 \pmod p$, and Theorem [1.1](#theorem-1-1)(1) applied to $S_{(2R+1)K}$ proves [(5.1)](#eq-5-1).

For (2), writing $Z_n^{\mathrm{all}} = (b^n S_{3K} - b^n\pi) + (b^n\pi - U) + (U - \lfloor r^2 U\rfloor/r^2)$ and bounding the three terms via Lemma [2.1](#lemma-2-1)(2), $|U - b^n\pi| \le \delta$, and $0 \le r^2 U - \lfloor r^2 U\rfloor < 1$ proves (a). For (b), $Z_n^{\mathrm{all}} - b^n S_{3K} = -\lfloor r^2 U\rfloor / r^2$ has denominator dividing $r^2$, which is coprime to every prime $p \le 6K + 1 < r$. For (c), Lemma [2.1](#lemma-2-1)(1) ensures every prime divisor of $\operatorname{den}(b^n S_{3K})$ is at most $6K + 1$, while $\operatorname{den}(\lfloor r^2 U\rfloor/r^2) \mid r^2$, so any prime dividing $\operatorname{den}(Z_n^{\mathrm{all}})$ satisfies $p \le 6K + 1$ or $p = r$. $\square$

*Proof of Theorem [1.3](#theorem-1-3)(2)–(3).* Part (2) follows directly from Proposition [5.1](#proposition-5-1): for fixed $b \ge 2$ and $R \ge 1$ with moving cutoff $K = K_b(n)$ on $W_N^{(R)}$ and $N$ sufficiently large, Lemma [3.2](#lemma-3-2)(1) together with the Prime Number Theorem and small-order exclusion confirms that the $R$ bands

$$
\mathcal{P}_{N,\ell}^{(R)} := \left\{p \text{ prime} : \frac{(2R+1)(1 + \tfrac{1}{4R})}{\ell + \tfrac{1}{2}} A_b + 6R\log_2 N < p \le \frac{2R+1}{\ell} A_b,\; \operatorname{ord}_p(b) > N^{1/3}\right\}
$$

($1 \le \ell \le R$) are nonempty, pairwise disjoint, and lie strictly above $2 K_b(n) + 1$.

For (3), if $x = a/b^M \in \mathbb{Z}[1/b]$ ($a \in \mathbb{Z}$, $M \ge 0$), then setting $B_n := 0$ for $n < M$, $B_n := b^n x \in \mathbb{Z}$ for $n \ge M$, and $Z_n := 0$ satisfies $B_n - b^n x \to 0$, $Z_n \to 0$, and $B_n - Z_n \in \mathbb{Z} \subset \mathbb{Z}_{(p)}$ for every prime $p$. Conversely, suppose $x \in \mathbb{R}$, $b \ge 2$, and rational sequences $B_n, Z_n \in \mathbb{Q}$ satisfy $B_n - b^n x \to 0$, $Z_n \to 0$, and $B_n - Z_n \in \mathbb{Z}_{(p)}$ for every prime $p$ and every $n$. Because no prime divides $\operatorname{den}(B_n - Z_n)$, each difference $m_n := B_n - Z_n$ is an integer. Thus $b^n x - m_n = (b^n x - B_n) + Z_n \to 0$ as $n \to \infty$. Put $\delta_n := b^n x - m_n \to 0$, and choose $N$ such that $|\delta_n| < 1/(2b + 2)$ for all $n \ge N$. For every $n \ge N$, the integer $m_{n+1} - b m_n = b \delta_n - \delta_{n+1}$ has absolute value strictly less than $(b + 1)/(2b + 2) = 1/2$, forcing $m_{n+1} = b m_n$ for all $n \ge N$. By induction $m_{N+k} = b^k m_N$ for all $k \ge 0$, whence $b^N x - m_N = b^{-k}(b^{N+k} x - m_{N+k}) = b^{-k}\delta_{N+k} \to 0$ as $k \to \infty$, giving $x = m_N / b^N \in \mathbb{Z}[1/b]$. In particular, no such sequences exist when $x$ is irrational. $\square$

<a id="sec-5-2"></a>
### 5.2. Gauss disk lattice sums, negative drift $-c_\square$, and Dirichlet hyperbola

For $R > 0$, let $C(R) := \#\{(u,v) \in \mathbb{Z}^2 : u^2 + v^2 \le R^2\}$ and $P(R) := C(R) - \pi R^2$. By Sierpiński's bound $|P(q)| \ll q^{2/3}$ [[45](#ref-sierpinski1906)] (refined to $O_\varepsilon(q^{131/208+\varepsilon})$ by Huxley [[30](#ref-huxley2003)]), $P(b^n)/b^n = O(b^{-n/3})$ is summable in $n$, yielding the all-base integer-ratio Weyl transfer

<a id="eq-5-2"></a>
$$
\sum_{n=0}^{N-1} e(h b^n \pi) = \sum_{n=0}^{N-1} e\!\left(\frac{h C(b^n)}{b^n}\right) + O_b(|h|). \tag{5.2}
$$

<a id="proposition-5-2"></a>
> **Proposition 5.2 (Exact $D_4$ congruence, square-resonance drift, and scaled-disk / hyperbola barriers).** 1. **Exact $D_4$ modulo $8$ congruence.** For every integer $q \ge 0$,
>   <a id="eq-5-3"></a>
>   $$
>   C(q) \equiv 1 + 4q + 4\lfloor q / \sqrt{2} \rfloor \pmod{8}. \tag{5.3}
>   $$
>
> 2. **Negative mean drift at integer radii and scaled-disk countermodel.** With $r_2(m) = 4\sum_{d \mid m}\chi_{-4}(d)$ and
>   $$
>   c_\square := \frac{1}{\pi\sqrt{2}}\sum_{s=1}^\infty \frac{r_2(s^2)}{s^{3/2}} = \frac{2\sqrt{2}}{\pi(1 + 2^{-3/2})}\cdot\frac{\zeta(3/2)^2 L(3/2, \chi_{-4})}{\zeta(3)} = 3.26461662\dots > 0,
>   $$
>   the integer average satisfies $\lim_{Q\to\infty} Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} = -c_\square$. Furthermore, for every real $x > 0$, putting $r_x := \sqrt{x/\pi}$ and $C_x(q) := C(r_x q)$ gives $C_x(q) = x q^2 + O_x(q^{2/3})$, reproducing [(5.2)](#eq-5-2) with $x$ in place of $\pi$ and the identical $D_4$ congruence $C_x(q) \equiv 1 + 4\lfloor r_x q\rfloor + 4\lfloor r_x q / \sqrt{2}\rfloor \pmod 8$.
>
> 3. **Dirichlet-hyperbola splitting and doubly-exponential Leibniz denominator.** Writing $L(q) := 4q\sum_{d=1}^q \chi_{-4}(d)/d$, $c(X) := \sum_{1 \le d \le X} \chi_{-4}(d) \in \{0, 1\}$, $\psi(x) := \{x\} - 1/2$, and $\tilde{\psi}(x) := c(x) - 1/2$, every integer $q \ge 1$ obeys $C(q)/q = q^{-1} + L(q) + \Sigma_1(q) + \Sigma_2(q)$ where the $O(1)$ constants $4c(q) - 2$ in $L(q) - q\pi$ and $2 - 4c(q)$ in $\Sigma_2(q)$ cancel identically, leaving mean-zero remainder sums $|\Sigma_1^*(q)|, |\Sigma_2^*(q)| \ll q^{-1/3}\log(2q)$ and $\sum_{n < N} e(h b^n\pi) = \sum_{n < N} e(h L(b^n)) + O_b(|h|)$, while the reduced denominator $Q_L(b^n)$ of $L(b^n)$ grows doubly exponentially: $\log Q_L(b^n) \ge (\frac{1}{2} + o(1)) b^n$.

*Proof.* For (1), partition $\{(u,v) \in \mathbb{Z}^2 : u^2 + v^2 \le q^2\}$ under the dihedral group $D_4$ generated by sign flips and coordinate swaps: the origin $(0,0)$ contributes $1$; the nonzero axis points $(\pm k, 0), (0, \pm k)$ ($1 \le k \le q$) contribute $4q$; the diagonal points $(\pm k, \pm k)$ ($1 \le k \le \lfloor q/\sqrt{2}\rfloor$, equivalently $2k^2 \le q^2$) contribute $4\lfloor q/\sqrt{2}\rfloor$; and all remaining lattice points ($|u| > |v| \ge 1$) partition into free $D_4$-orbits of size $8$, proving [(5.3)](#eq-5-3).

For (2), since $\rho(m) = r_2(m)/4 = \sum_{d \mid m}\chi_{-4}(d)$ is multiplicative with $\rho(2^{2a}) = 1$, $\rho(p^{2a}) = 1$ ($p \equiv 3 \pmod 4$), and $\rho(p^{2a}) = 2a+1$ ($p \equiv 1 \pmod 4$), comparing Euler products gives $\sum_{s=1}^\infty r_2(s^2) s^{-z} = \frac{4}{1+2^{-z}}\frac{\zeta(z)^2 L(z,\chi_{-4})}{\zeta(2z)}$; evaluating at $z = 3/2$ and dividing by $\pi\sqrt{2}$ yields the closed form for $c_\square$. Let $C^*(x) := \sum_{0 \le n < x} r_2(n) + \frac{1}{2} r_2(x)$ (with $r_2(x) = 0$ for $x \notin \mathbb{Z}$) be the boundary-weighted circle count. By the truncated Hardy–Voronoï formula for the circle problem (Hardy [[28](#ref-hardy1915)]; see Tsang [[46](#ref-tsang1992)] and Iwaniec–Kowalski [[31](#ref-iwaniec-kowalski2004), Chapter 4]), for $x \ge 1$ and $1 \le M \le x$,

$$
C^*(x) - \pi x = \frac{x^{1/4}}{\pi}\sum_{1 \le m \le M} \frac{r_2(m)}{m^{3/4}}\cos\!\left(2\pi\sqrt{m x} - \frac{3\pi}{4}\right) + O_\varepsilon\!\left(x^{1/2+\varepsilon} M^{-1/2} + x^\varepsilon\right).
$$

At integer radius $x = q^2$, the unweighted count satisfies $P(q) = C(q) - \pi q^2 = \bigl(C^*(q^2) - \pi q^2\bigr) + \frac{1}{2} r_2(q^2)$. Because $r_2(q^2) \le 4\tau(q^2) \ll_\varepsilon q^\varepsilon$, the boundary discrepancy $\frac{1}{2}r_2(q^2)/\sqrt{q}$ is absorbed into $O_\varepsilon(q^{-1/2+\varepsilon})$, yielding

$$
\frac{P(q)}{\sqrt{q}} = \frac{1}{\pi}\sum_{1 \le m \le M} \frac{r_2(m)}{m^{3/4}}\cos\!\left(2\pi q\sqrt{m} - \frac{3\pi}{4}\right) + O_\varepsilon\!\left(q^\varepsilon\bigl(q^{-1/2} + q^{1/2} M^{-1/2}\bigr)\right).
$$

Every square $m = s^2$ locks identically to $\cos(2\pi q s - 3\pi/4) = -1/\sqrt{2}$, producing $-c_\square + O_\varepsilon(M^{-1/4+\varepsilon})$. Setting $Q_0 = \lfloor Q^{4/5}\rfloor$ and $M = \lfloor Q^{6/5}\rfloor$, the range $q \le Q_0$ contributes $O(Q^{-1} Q_0^{7/6}) = O(Q^{-1/15})$ (using $|P(q)|/\sqrt{q} \ll q^{1/6}$), the truncation and boundary errors on $Q_0 < q \le Q$ average to $O_\varepsilon(Q^{-1/10+\varepsilon})$, and each non-square $m \le M$ satisfies $\|\sqrt{m}\| \ge (2\sqrt{m}+1)^{-1}$ (so geometric summation over $Q_0 < q \le Q$ is bounded by $\frac{1}{2}\|\sqrt{m}\|^{-1} \le \sqrt{m} + 1/2$), giving total non-square average $O_\varepsilon(Q^{-1} M^{3/4+\varepsilon}) = O_\varepsilon(Q^{-1/10+\varepsilon}) \to 0$. Thus $Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} \to -c_\square$. The scaled-disk claims follow immediately by evaluating Sierpiński's bound and $D_4$ orbit counting at $R = r_x q$ ($\pi R^2 = x q^2$).

For (3), applying Dirichlet's hyperbola method at symmetric cutoff $q$ to $C(q) = 1 + 4\sum_{d\ell \le q^2} \chi_{-4}(d)$ yields $C(q)/q = q^{-1} + L(q) + \Sigma_1(q) + \Sigma_2(q)$ with

$$
\Sigma_1(q) = -\frac{4}{q}\sum_{d=1}^q \chi_{-4}(d)\left\{\frac{q^2}{d}\right\}, \qquad \Sigma_2(q) = \frac{4}{q}\sum_{\ell=1}^q \bigl(c(q^2/\ell) - c(q)\bigr).
$$

Pairing consecutive terms in the alternating Leibniz tail $\pi/4 - \sum_{d=1}^q \chi_{-4}(d)/d$ gives $L(q) - q\pi = (4c(q) - 2) + O(q^{-1})$, cancelling the constant $(2 - 4c(q))$ in $\Sigma_2(q)$ identically and leaving $\Sigma_1^*(q) = -\frac{4}{q}\sum_{d=1}^q \chi_{-4}(d)\psi(q^2/d)$ and $\Sigma_2^*(q) = \frac{4}{q}\sum_{\ell=1}^q \tilde{\psi}(q^2/\ell)$. To bound $\Sigma_1^*(q)$, the range $d \le q^{2/3}$ contributes $O(q^{-1/3})$ trivially. Decompose $q^{2/3} < d \le q$ into $O(\log(2q))$ dyadic blocks $I_D = (D, \min(2D, q)]$ and split $\chi_{-4}(d)$ into the two modulo $4$ residue classes $d = 4r + a$ ($a \in \{1, 3\}$) with $r \in I_{D,a}$ (length at most $D/4$). For any degree $H \ge 1$, Vaaler's theorem [[47](#ref-vaaler1985)] supplies trigonometric polynomials $A_H(t) = \sum_{1 \le |h| \le H} a_h e(h t)$ and $B_H(t) = \sum_{|h| \le H} b_h e(h t)$ with $|a_h| \ll |h|^{-1}$, $b_0 = \frac{1}{2(H+1)}$, and $|b_h| \ll (H+1)^{-1}$ obeying $|\psi(t) - A_H(t)| \le B_H(t)$. On each $I_{D,a}$, the phase $f(r) = h q^2/(4r + a)$ ($1 \le h \le H$) has second derivative $f''(r) = 32 h q^2/(4r + a)^3 \asymp h q^2 D^{-3}$, so van der Corput's second-derivative test [[31](#ref-iwaniec-kowalski2004), Theorem 8.20] yields

$$
\left|\sum_{r \in I_{D,a}} e\bigl(f(r)\bigr)\right| \ll D\bigl(h q^2 D^{-3}\bigr)^{1/2} + \bigl(h q^2 D^{-3}\bigr)^{-1/2} = h^{1/2} q D^{-1/2} + h^{-1/2} q^{-1} D^{3/2}.
$$

Summing with weights $|a_h| + |b_h| \ll h^{-1}$ over $1 \le h \le H$ (plus $O(D/H)$ from $h = 0$) and setting $H = \lfloor D q^{-2/3}\rfloor \ge 1$ gives

$$
\left|\sum_{r \in I_{D,a}} \psi\!\left(\frac{q^2}{4r+a}\right)\right| \ll \frac{D}{H} + H^{1/2} q D^{-1/2} + q^{-1} D^{3/2} \ll q^{2/3} + q^{1/2} \ll q^{2/3},
$$

and dividing by $q$ and summing over $O(\log(2q))$ dyadic blocks yields $|\Sigma_1^*(q)| \ll q^{-1/3}\log(2q)$. For $\Sigma_2^*(q)$, away from the at most $\tau(q^2) \ll_\varepsilon q^\varepsilon$ divisors $\ell \mid q^2$ (whose contribution is $O_\varepsilon(q^{-1+\varepsilon})$), we have the identity $\tilde{\psi}(x) = \psi\bigl(\frac{x-3}{4}\bigr) - \psi\bigl(\frac{x-1}{4}\bigr)$; applying the same dyadic Vaaler and van der Corput estimate to $f_b(\ell) = h\bigl(\frac{q^2}{4\ell} - \frac{b}{4}\bigr)$ ($b \in \{1, 3\}$, with $f_b''(\ell) = h q^2/(2\ell^3) \asymp h q^2 D^{-3}$) gives $|\Sigma_2^*(q)| \ll q^{-1/3}\log(2q)$. Hence $\Sigma_1(b^n)$ and $\Sigma_2(b^n)$ vanish summably modulo $1$, transferring the Weyl sum to $L(b^n)$; meanwhile, every odd prime $p \in (b^n/2, b^n]$ with $p \nmid b$ occurs uniquely at $d = p$ in $L(b^n)$, forcing $p \mid Q_L(b^n)$ and $\log Q_L(b^n) \ge (\frac{1}{2} + o(1)) b^n$ by the Prime Number Theorem. $\square$

<a id="sec-5-3"></a>
### 5.3. AGM $2$-adic tower degree and continuous modular deformation

Consider the Gauss–Legendre / Salamin–Brent quadratic AGM recurrence [[16](#ref-borwein-borwein1987), [18](#ref-brent2020)] starting from $(a_0, b_0, t_0) = (1, \kappa', 1/4)$ ($\kappa' \in (0, 1]$, $\kappa = \sqrt{1 - (\kappa')^2}$):

$$
\begin{aligned}
a_{j+1} &= \frac{a_j + b_j}{2}, & b_{j+1} &= \sqrt{a_j b_j}, & c_{j+1} &= \frac{a_j - b_j}{2}, \\
t_{j+1} &= t_j - 2^j c_{j+1}^2, & \pi_k(\kappa') &:= \frac{(a_k + b_k)^2}{4 t_k} \quad (k \ge 1),
\end{aligned}
$$

setting $\pi_k := \pi_k(2^{-1/2})$ for $\pi$, where $0 < \pi - \pi_k \sim 8\pi^2 \cdot 2^{k+1} e^{-\pi \cdot 2^{k+1}}$ as $k \to \infty$ [[18](#ref-brent2020), expansion following (20)].

<a id="proposition-5-3"></a>
> **Proposition 5.3 (AGM $2$-adic tower degree and continuous Cantor barrier).** 1. For $\kappa' = 2^{-1/2}$, the tower $K_k := \mathbb{Q}(a_0, b_0, \dots, a_k, b_k)$ ($k \ge 0$) satisfies $[K_k : \mathbb{Q}] = 2^{k+1}$ unconditionally, while the absolute logarithmic Weil height obeys the upper bound $h(\pi_k) \le C \cdot 2^k$ for an absolute constant $C > 0$ (this establishes the field-tower degree and height upper bound rather than a lower bound on $[\mathbb{Q}(\pi_k) : \mathbb{Q}]$ or $h(\pi_k)$). Thus the ambient algebraic-complexity upper budget $[K_k : \mathbb{Q}]\cdot 2^k \asymp 4^k$ grows quadratically in $-\log|\pi - \pi_k| \sim \pi \cdot 2^{k+1}$.
>
> 2. For $\kappa' \in [0.6, 1]$, the limit
>   $$
>   \Pi(\kappa') := \lim_{k\to\infty} \pi_k(\kappa') = \frac{\pi^2}{K(\kappa)\bigl(4 E(\kappa) - (1 + 2(\kappa')^2)K(\kappa)\bigr)}
>   $$
>   is continuous with $\Pi(0.6) < 2.957 < 3 < \pi = \Pi(2^{-1/2}) < 4 = \Pi(1)$, so $\Pi([0.6, 1]) \supset [3, 4]$ reproduces quadratic convergence for every non-normal barrier point $3 + y \in [3, 4]$.

*Proof.* For (1), $[K_0 : \mathbb{Q}] = [\mathbb{Q}(\sqrt{2}) : \mathbb{Q}] = 2$ and $[K_{j+1} : K_j] \le 2$ give $[K_k : \mathbb{Q}] \le 2^{k+1}$. Extend the normalized $2$-adic valuation $v_2(2) = 1$ to an embedding of $K_k$ into $\overline{\mathbb{Q}}_2$. Initially $v_2(a_0) = 0$ and $v_2(b_0) = -1/2$. We prove by induction on $k \ge 1$ that

$$
v_2(a_k) = -\left(k + \frac{1}{2}\right), \qquad v_2(b_k) = \frac{o_k}{2^{k+1}} > v_2(a_k) \qquad (o_k \text{ odd integer}).
$$

At $k = 1$, $v_2(a_1) = v_2(1 + 2^{-1/2}) - 1 = -3/2$ and $v_2(b_1) = (0 - 1/2)/2 = -1/4 > -3/2$ ($o_1 = -1$). Assuming the claim at $k$, since $v_2(a_k) < v_2(b_k)$, the ultrametric triangle inequality gives $v_2(a_{k+1}) = v_2(a_k) - 1 = -(k + 3/2)$, while

$$
v_2(b_{k+1}) = \frac{v_2(a_k) + v_2(b_k)}{2} = \frac{-(2k+1)\cdot 2^k + o_k}{2^{k+2}} > -\left(k + \frac{3}{2}\right),
$$

whose numerator is odd because $k \ge 1$ makes $2^k$ even and $o_k$ is odd. Consequently, the $2$-adic ramification index of $K_k/\mathbb{Q}$ is at least $2^{k+1}$, forcing $[K_k : \mathbb{Q}] = 2^{k+1}$ unconditionally. For the Weil height upper bound, put $H_j := \max(h(a_j), h(b_j))$. Standard height rules give $h(a_{j+1}) \le 2H_j + 2\log 2$ and $h(b_{j+1}) = \frac{1}{2}h(a_j b_j) \le H_j$, hence $H_k \le (H_0 + 2\log 2)2^k$; similarly $h(2^j c_{j+1}^2) \le 4 H_j + (j+4)\log 2$, so summing over $j < k$ gives $h(t_k) \ll 2^k$ and $h(\pi_k) \le C \cdot 2^k$.

For (2), Gauss's elliptic-integral identities $\mathrm{AGM}(1, \kappa') = \pi/(2 K(\kappa))$ and $t_\infty(\kappa') = \frac{E(\kappa)}{K(\kappa)} - \frac{1+2(\kappa')^2}{4}$ give the formula for $\Pi(\kappa')$ on $(0, 1)$ [[16](#ref-borwein-borwein1987), [18](#ref-brent2020)], extending continuously to $\kappa' = 1$ where $a_j = b_j = 1$, $c_{j+1} = 0$, $t_j = 1/4$, and $\Pi(1) = 4$. Induction shows $a_j(\kappa'), b_j(\kappa')$ increase with $\kappa'$ while $c_j(\kappa')$ decreases, so $t_\infty(\kappa') \ge t_\infty(0.6)$ on $[0.6, 1]$. For a rigorous enclosure at $\kappa' = 3/5 = 0.6$, note $a_1 = 0.8$, $c_1 = 0.2$, $t_1 = 0.25 - 0.04 = 0.21$, and $0.7745^2 = 0.59985025 < 0.6 < 0.60000516 = 0.7746^2$, giving $0.7745 < b_1 = \sqrt{3/5} < 0.7746$. Hence $a_\infty(0.6) \le a_2 = (0.8 + b_1)/2 < 0.7873$, $c_2 = (0.8 - b_1)/2 < 0.01275$, and $t_2 = t_1 - 2 c_2^2 > 0.209674$. For every $j \ge 2$, $c_{j+1} = c_j^2/\bigl(2(a_j + b_j)\bigr) \le c_j^2/(4 b_1) < c_j^2/3.098$, so $c_3 < 5.3 \times 10^{-5}$ and inductively $c_{j+1} < c_j / 2$, bounding the tail by $\sum_{j=2}^\infty 2^j c_{j+1}^2 \le 4 c_3^2 \sum_{r=0}^\infty 2^{-r} = 8 c_3^2 < 3 \times 10^{-8}$. Therefore $t_\infty(0.6) > 0.20967 > 0$ (uniform positivity on $[0.6, 1]$) and $\Pi(0.6) = a_\infty(0.6)^2 / t_\infty(0.6) < 0.7873^2 / 0.20967 < 2.957 < 3$. Continuity and the Intermediate Value Theorem yield $\Pi([0.6, 1]) \supset [3, 4]$. $\square$

<a id="sec-5-4"></a>
### 5.4. Hypertranscendence of regular paperfolding and the Mahler barrier

The regular paperfolding sequence $(p_n)_{n \ge 1} \in \{0, 1\}^\mathbb{N}$ ($p_{2n} = p_n$, $p_{4n+1} = 1$, $p_{4n+3} = 0$) has generating series $F_{\mathrm{PF}}(z) = \sum_{n=1}^\infty p_n z^n = \sum_{m=0}^\infty z^{2^m}/(1 - z^{4\cdot 2^m})$ obeying the linear $2$-Mahler equation $F_{\mathrm{PF}}(z) - F_{\mathrm{PF}}(z^2) = z/(1 - z^4)$. Every block of four consecutive terms contains both $p_{4k+1} = 1$ and $p_{4k+3} = 0$, so $|F_{\mathrm{PF}}(1/2) - p/2^N| \ge 2^{-N-4}$ ($\mu_2 = 1$), while Guo, Wen, and Wu [[27](#ref-guo-wen-wu2014)] proved $\mu(F_{\mathrm{PF}}(1/b)) = 2$ unconditionally (for Rudin–Shapiro, Adamczewski and Rivoal [[5](#ref-adamczewski-rivoal2009)] established finite irrationality measure). We give a self-contained elementary proof of the hypertranscendence of $F_{\mathrm{PF}}(z)$; after homogenizing the Mahler equation into a first-order matrix system, this also follows from the general rationality-or-hypertranscendence dichotomy of Adamczewski, Dreyfus, and Hardouin [[2](#ref-adamczewski-dreyfus-hardouin2021), Theorem 1.2] and Dreyfus, Hardouin, and Roques [[25](#ref-dreyfus-hardouin-roques2018)].

<a id="proposition-5-4"></a>
> **Proposition 5.4 (Hypertranscendence of $F_{\mathrm{PF}}(z)$).** There exists no nonzero polynomial $P \in \mathbb{C}(z)[Y_0, \dots, Y_r]$ ($r \ge 0$) such that $P\bigl(z, F_{\mathrm{PF}}(z), \delta F_{\mathrm{PF}}(z), \dots, \delta^r F_{\mathrm{PF}}(z)\bigr) = 0$ identically on $|z| < 1$, where $\delta = z\frac{d}{dz}$.

*Proof.* Set $y_j(z) := \delta^j F_{\mathrm{PF}}(z)$ ($j \ge 0$). Since $\delta(f(z^2)) = 2(\delta f)(z^2)$, applying $\delta^j$ to $F_{\mathrm{PF}}(z^2) = F_{\mathrm{PF}}(z) - z/(1 - z^4)$ yields $y_j(z^2) = 2^{-j} y_j(z) + r_j(z)$ with $r_j(z) := -2^{-j}\delta^j\bigl(z/(1 - z^4)\bigr) \in \mathbb{Q}(z)$. To verify that $|z| = 1$ is a natural boundary of every $y_j$, write $F_{\mathrm{PF}}(z) = \sum_{m=0}^\infty g(z^{2^m})$ with $g(w) := w/(1 - w^4) = \sum_{n=0}^\infty w^{4n+1}$, so $y_j(z) = \sum_{m=0}^\infty 2^{jm}(\delta^j g)(z^{2^m})$. Let $\zeta$ be any primitive $2^N$-th root of unity with $N \ge 3$ (a dense subset of $|z| = 1$), and approach $\zeta$ radially along $z = \rho\zeta$ ($\rho \uparrow 1^-$). For every $m \ge N - 1$, $\zeta^{2^m} \in \{-1, 1\}$, so $z^{2^m} \in (-1, 1)$ is real and every summand $2^{jm}(\delta^j g)(z^{2^m})$ has zero imaginary part. For $0 \le m \le N - 3$, $\zeta^{4\cdot 2^m} = \zeta^{2^{m+2}} \ne 1$, so each of these finitely many terms stays bounded as $\rho \uparrow 1^-$. At $m = N - 2$, we have $\zeta^{2^{N-2}} = \sigma\mathrm{i}$ ($\sigma \in \{1, -1\}$), hence $(\sigma\mathrm{i})^{4n+1} = \sigma\mathrm{i}$ for all $n \ge 0$ and

$$
2^{j(N-2)}(\delta^j g)\bigl(\rho^{2^{N-2}}\sigma\mathrm{i}\bigr) = \sigma\mathrm{i}\, 2^{j(N-2)} \sum_{n=0}^\infty (4n+1)^j \rho^{(4n+1)2^{N-2}},
$$

whose imaginary part diverges monotonically in magnitude to $+\infty$ as $\rho \uparrow 1^-$. Thus $|\operatorname{Im} y_j(\rho\zeta)| \to +\infty$, proving $|z| = 1$ is a natural boundary and $y_j(z) \notin \mathbb{C}(z)$ for every $j \ge 0$.

Suppose for contradiction that a nonzero $P(z, Y) = \sum_\alpha c_\alpha(z) Y^\alpha \in \mathbb{C}(z)[Y_0, \dots, Y_r]$ vanishes at $(y_0, \dots, y_r)$. Choose $P$ of minimal total degree $D \ge 1$ in $Y$, and among all such relations of total degree $D$, choose $P$ with the minimal number of nonzero degree-*D* coefficients $\#\{\alpha : |\alpha| = D,\; c_\alpha(z) \ne 0\}$. Set $w(\alpha) := \sum_{j=0}^r j\alpha_j$, pick $\alpha^*$ with $|\alpha^*| = D$ and $c_{\alpha^*}(z) \ne 0$, and normalize $c_{\alpha^*}(z) = 1$. Define

$$
Q(z, Y) := P\bigl(z^2,\, 2^0 Y_0 + r_0(z),\, \dots,\, 2^{-r} Y_r + r_r(z)\bigr) - 2^{-w(\alpha^*)} P(z, Y).
$$

Then $Q(z, Y)$ vanishes at $(y_0, \dots, y_r)$ and has total degree at most $D$. Moreover, translating $Y_j \mapsto 2^{-j} Y_j + r_j(z)$ preserves the support of degree-*D* monomials while cancelling the $Y^{\alpha^*}$-coefficient, so $Q$ has strictly fewer nonzero degree-*D* coefficients than $P$. By minimality of $D$ and of the number of degree-*D* monomials, $Q(z, Y) \equiv 0$ identically. For every $|\alpha| = D$, equating coefficients gives $c_\alpha(z^2) = 2^{w(\alpha) - w(\alpha^*)} c_\alpha(z)$. Comparing leading Laurent exponents at $z = 0$ and applying $2$-adic descent to Taylor coefficients forces each nonzero top-degree $c_\alpha(z)$ to be a nonzero constant $\gamma_\alpha \in \mathbb{C}$ with identical weight $w(\alpha) = w(\alpha^*) =: W$. Pick $j \in \{0, \dots, r\}$ and $|\beta| = D - 1$ such that $A_\beta := [Y^\beta]\frac{\partial P_D}{\partial Y_j} \in \mathbb{C} \setminus \{0\}$, where $P_D = \sum_{|\alpha|=D} \gamma_\alpha Y^\alpha$. Because every monomial of $P_D$ has weight $W$, any index $i$ with $[Y^\beta]\frac{\partial P_D}{\partial Y_i} \ne 0$ must satisfy $w(\beta) + i = W$, forcing $i = j$ uniquely. Equating the $Y^\beta$-coefficient of $Q \equiv 0$ gives

$$
2^{-W} A_\beta \cdot 2^j r_j(z) + 2^{-w(\beta)} c_\beta(z^2) - 2^{-W} c_\beta(z) = 0.
$$

Setting $\tilde{c}(z) := -c_\beta(z)/A_\beta \in \mathbb{C}(z)$ and multiplying by $2^W/A_\beta$ yields $2^j \tilde{c}(z^2) = \tilde{c}(z) + 2^j r_j(z)$. Therefore $h(z) := y_j(z) - \tilde{c}(z)$ is meromorphic near $0$ and obeys $h(z^2) = 2^{-j} h(z)$. Expanding $h(z) = \sum_{n \ge n_0} h_n z^n$, comparing leading terms forces $n_0 \ge 0$, and $2$-adic descent forces $h_n = 0$ for all $n \ge 1$, so $h(z) \equiv h_0$ is constant and $y_j(z) = \tilde{c}(z) + h_0 \in \mathbb{C}(z)$, contradicting the natural boundary $|z| = 1$. $\square$

Proposition [5.4](#proposition-5-4) highlights the structural mismatch separating $\pi$ from automatic constants in existing transcendence theorems. First, at $z = 1/2$, the ordinary power series $\sum_{n=1}^\infty p_n (1/2)^n$ diverges $p$-adically for every prime $p$ (having $|p_{4k+1} 2^{-(4k+1)}|_2 = 2^{4k+1} \to \infty$ and $|p_{4k+1} 2^{-(4k+1)}|_p = 1$ for odd $p$), whereas the rational-function Mahler series $\sum_{m=0}^\infty 2^{3\cdot 2^m}/(2^{4\cdot 2^m} - 1)$ converges $2$-adically (its $m$-th term has $2$-adic valuation $3\cdot 2^m \to \infty$) while still diverging $p$-adically at every odd prime $p$. Second, value-independence theorems for Mahler functions (Nishioka [[37](#ref-nishioka1996)], Adamczewski–Faverjon [[3](#ref-adamczewski-faverjon2017), [4](#ref-adamczewski-faverjon2026)]) govern algebraic relations among values of Mahler functions at algebraic points (excluding $D$-finite Tate-period functions [[21](#ref-brown2017)] such as $\arctan z$ and $\log(1+z)$), while differential-algebraic tools require $D$-finiteness (excluded for $F_{\mathrm{PF}}(z)$ by Proposition [5.4](#proposition-5-4) and for Rudin–Shapiro by [[25](#ref-dreyfus-hardouin-roques2018)], paralleling Kempner-type boundaries [[32](#ref-kempner1916)]). Thus neither framework provides hypotheses bridging $\pi$ and $F_{\mathrm{PF}}(1/2)$, completing Proposition [1.5](#proposition-1-5). Table [1](#tab-1) summarizes the landscape of analytic mechanisms and obstructions.

<a id="tab-1"></a>

**Table 1.** Summary of prime-component equidistribution and analytic barriers for $\pi$.

| Channel | Positive Result | Structural Obstruction | Reference |
| --- | --- | --- | --- |
| Euler–Beta CRT | Full flat/active law + multi-base equidist. | $D_n^{(R)}$ ($p > 2K+1$); $Z_n^{\mathrm{all}}$ ($p \le 6K+1$) | Thms [1.1](#theorem-1-1)–[1.3](#theorem-1-3) |
| Hexadecimal BBP $H_n$ | Shift conjugacy, $p \ge 7$ coprimality | Odd-denom. $Z_n = G_n - \frac{1}{8n+7} \to 0$ | Props. [4.1](#proposition-4-1)–[4.3](#proposition-4-3) |
| Gauss disk $C(q)$ | $D_4$ mod $8$ law + drift $-c_\square$ | Scaled $C_x(q)$ matches all $x > 0$ | Prop. [5.2](#proposition-5-2)(1)–(2) |
| Dirichlet hyperbola | $\pm 2$ cancel; $\Sigma_1^*, \Sigma_2^* \ll q^{-1/3}\log q$ | $\log Q_L(b^n) \gtrsim \frac{1}{2} b^n$ | Prop. [5.2](#proposition-5-2)(3) |
| AGM tower | $2$-adic degree $[K_k:\mathbb{Q}] = 2^{k+1}$ | Budget $4^k \gg 2^k$; $\Pi([0.6,1]) \supset [3,4]$ | Prop. [5.3](#proposition-5-3) |
| Mahler series | $F_{\mathrm{PF}}(1/2)$ has $\mu = 2$, $\mu_2 = 1$ | Hypertranscendental; $\lvert z\rvert=1$ wall | Prop. [5.4](#proposition-5-4) |

<a id="sec-6"></a>
## 6. Self-Contained $(c, \beta)$-Potential Games and Hausdorff Dimension One

To prove Theorem [1.4](#theorem-1-4) cleanly on paper without invoking external metric-space machinery, we develop a self-contained one-dimensional $(c, \beta)$-potential game adapted from [[44](#ref-schmidt1966), [20](#ref-broderick-fishman-kleinbock-reich-weiss2012), [26](#ref-fishman-simmons-urbanski2018)].

<a id="sec-6-1"></a>
### 6.1. Game rules and countable intersection stability

Fix $c > 0$ and $\beta \in (0, 1/4)$. A closed ball $B = [x - \rho, x + \rho]$ has center $x \in \mathbb{R}$ and radius $\rho > 0$; an open ball $A = (a - r, a + r)$ has radius $\mathrm{rad}(A) = r > 0$. In the *$(c, \beta)$-potential game* for a target set $S \subseteq \mathbb{R}$ starting from an initial closed ball $B_0$:

- On turn $k \ge 0$, given Bob's closed ball $B_k$ of radius $\rho_k > 0$, Alice chooses a countable (possibly empty) family $\mathcal{A}_k$ of open balls satisfying the *$c$-potential budget*
  <a id="eq-6-1"></a>
  $$
  \sum_{A \in \mathcal{A}_k} \mathrm{rad}(A)^c \le (\beta \rho_k)^c. \tag{6.1}
  $$

- Bob then chooses a closed ball $B_{k+1} \subseteq B_k$ of radius $\rho_{k+1} \ge \beta \rho_k$, subject to $\rho_k \to 0$ as $k \to \infty$.

- Alice *wins* for $S$ if the unique point $x_\infty \in \bigcap_{k=0}^\infty B_k$ satisfies $x_\infty \in S \cup \bigcup_{k=0}^\infty \bigcup_{A \in \mathcal{A}_k} A$.

We say $S$ is *$(c, \beta)$-winning on $B_0$* if Alice has a winning strategy starting from $B_0$, and *$c$-potential winning* if $S$ is $(c, \beta)$-winning on every closed ball $B_0$ for every $\beta \in (0, 1/4)$.

<a id="lemma-6-1"></a>
> **Lemma 6.1 (Countable intersection stability).** Let $c > 0$, $\beta > 0$, and let $B_0$ be a closed ball.
>
> 1. If $S_0, S_1, \dots \subseteq \mathbb{R}$ are sets such that each $S_j$ is $\bigl(c,\, 2^{-(j+1)/c}\beta\bigr)$-winning on $B_0$, then $\bigcap_{j=0}^\infty S_j$ is $(c, \beta)$-winning on $B_0$.
>
> 2. Any countable intersection of $c$-potential winning sets is $c$-potential winning.

*Proof.* Set $\beta_j := 2^{-(j+1)/c}\beta < \beta$ ($j \ge 0$). Every legal Bob play $(B_k)$ in the $(c, \beta)$-game satisfies $\rho_{k+1} \ge \beta\rho_k \ge \beta_j\rho_k$, so it is automatically a legal Bob play in the $(c, \beta_j)$-game. On turn $k$, Alice plays the countable union $\mathcal{A}_k := \bigcup_{j=0}^\infty \mathcal{A}_k^{(j)}$ of her $(c, \beta_j)$-winning moves for $S_j$ on $(B_0, \dots, B_k)$. Its total $c$-potential is bounded by

$$
\sum_{j=0}^\infty \sum_{A \in \mathcal{A}_k^{(j)}} \mathrm{rad}(A)^c \le \sum_{j=0}^\infty (\beta_j \rho_k)^c = (\beta\rho_k)^c \sum_{j=0}^\infty 2^{-(j+1)} = (\beta\rho_k)^c.
$$

If $x_\infty \in \bigcap_k B_k$ avoids $\bigcup_{k, A \in \mathcal{A}_k} A$, then it avoids Alice's deleted balls in every $j$-th game, so $x_\infty \in S_j$ for all $j \ge 0$, proving (1). Part (2) follows immediately since $\beta_j \in (0, 1/4)$ whenever $\beta \in (0, 1/4)$. $\square$

<a id="sec-6-2"></a>
### 6.2. Dyadic pruning and full Hausdorff dimension

Fix a closed interval $[u, v]$ ($u < v$) and an integer $m \ge 2$, and set $B := 2^m$ and $\beta := 1/B = 2^{-m}$. For each level $k \ge 0$ and index $0 \le \mathrm{idx} < B^k$, define the closed dyadic cell

$$
J_{k, \mathrm{idx}} := \left[u + (v - u)\frac{\mathrm{idx}}{B^k},\; u + (v - u)\frac{\mathrm{idx} + 1}{B^k}\right], \qquad \rho_k := \frac{v - u}{2 B^k}.
$$

The following elementary overlap bound controls how many adjacent grid cells an open interval can intersect.

<a id="lemma-6-2"></a>
> **Lemma 6.2 (Open-ball grid overlap bound).** Let $a \in \mathbb{R}$, $w > 0$, $N \ge 0$, and let $A = (c_0 - r, c_0 + r)$ be an open ball. The number of indices $i \in \{0, \dots, N-1\}$ such that $A \cap [a + w i, a + w(i+1)] \ne \varnothing$ is at most $2$ when $2r \le w$, and at most $\lfloor 2r/w \rfloor + 2$ in general.

*Proof.* If $i_1 \le i_2$ both satisfy $A \cap [a + w i, a + w(i+1)] \ne \varnothing$, pick $x_1 \in A \cap [a + w i_1, a + w(i_1+1)]$ and $x_2 \in A \cap [a + w i_2, a + w(i_2+1)]$. Then $w(i_2 - i_1 - 1) \le x_2 - x_1 < 2r$, so $i_2 - i_1 < 2r/w + 1$. When $2r \le w$, this gives $i_2 - i_1 < 2$, hence $i_2 - i_1 \le 1$ (at most $2$ indices); in general $i_2 - i_1 \le \lfloor 2r/w \rfloor + 1$ (at most $\lfloor 2r/w\rfloor + 2$ indices). $\square$

For any ancestor moves $\mathcal{A}_0, \dots, \mathcal{A}_{k-1}$ and a level $k$ cell $J$ of radius $\rho_k$, define the *accumulated small-ball potential*

$$
\Phi_k(J) := \sum_{j=0}^{k-1} \sum_{\substack{A \in \mathcal{A}_j \\ A \cap J \ne \varnothing,\; \mathrm{rad}(A) \le \rho_k}} \mathrm{rad}(A)^c.
$$

<a id="lemma-6-3"></a>
> **Lemma 6.3 (Inductive dyadic subtree pruning).** Let $u < v$, $0 < c < 1$, and $m \ge 2$ satisfy
>
> <a id="eq-6-2"></a>
> $$
> 2 \cdot (2^m)^c + 24 \le \frac{1}{4}\cdot 2^m. \tag{6.2}
> $$
>
> Suppose a level $k$ cell $J$ of radius $\rho_k$ obeys $\Phi_k(J) \le \frac{1}{12} \rho_k^c$, and Alice plays a legal move $\mathcal{A}_k$ obeying $\sum_{A \in \mathcal{A}_k} \mathrm{rad}(A)^c \le (\beta \rho_k)^c = \rho_{k+1}^c$. Then among the $B = 2^m$ level $(k+1)$ children $J'$ of $J$, at least $2^{m-1} = B/2$ children simultaneously:
>
> 1. are disjoint from every ball $A \in \bigcup_{j=0}^{k-1} \mathcal{A}_j$ with $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$;
>
> 2. preserve the potential invariant $\Phi_{k+1}(J') \le \frac{1}{12} \rho_{k+1}^c$.

*Proof.* Every $A \in \mathcal{A}_k$ has $\mathrm{rad}(A)^c \le \rho_{k+1}^c$, hence $\mathrm{rad}(A) \le \rho_{k+1}$. We count the children $J'$ (each of width $w = 2\rho_{k+1}$) violating (1) or (2).

*Type (a) (violation of (1)).* For each ball $A$ contributing to $\Phi_k(J)$ with $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$, Lemma [6.2](#lemma-6-2) bounds the number of children $J'$ meeting $A$ by $\mathrm{rad}(A)/\rho_{k+1} + 2 < 3\,\mathrm{rad}(A)/\rho_{k+1}$. Since $0 < c < 1$ and $\mathrm{rad}(A) \le \rho_k = B \rho_{k+1}$, we have

$$
\frac{\mathrm{rad}(A)}{\rho_{k+1}} = \left(\frac{\mathrm{rad}(A)}{\rho_{k+1}}\right)^{1-c}\left(\frac{\mathrm{rad}(A)}{\rho_{k+1}}\right)^c \le B^{1-c} \frac{\mathrm{rad}(A)^c}{\rho_{k+1}^c}.
$$

Summing over all resolved balls $A$ (whose total $c$-potential is at most $\Phi_k(J) \le \frac{1}{12}\rho_k^c = \frac{1}{12} B^c \rho_{k+1}^c$) bounds the number of Type (a) children by $3 B^{1-c} \cdot \frac{1}{12} B^c = \frac{1}{4} B$.

*Type (b) (violation of (2)).* Every ball $A$ contributing to $\Phi_{k+1}(J')$ has $\mathrm{rad}(A) \le \rho_{k+1} = w/2$ and therefore meets at most $2$ children $J'$ by Lemma [6.2](#lemma-6-2). Summing $\Phi_{k+1}(J')$ over all $B$ children $J'$ gives

$$
\sum_{J'} \Phi_{k+1}(J') \le 2\bigl(\Phi_k(J) + \rho_{k+1}^c\bigr) \le 2\left(\frac{1}{12} B^c + 1\right)\rho_{k+1}^c.
$$

By Markov's inequality, the number of children with $\Phi_{k+1}(J') > \frac{1}{12}\rho_{k+1}^c$ is at most $12 \cdot 2\bigl(\frac{1}{12} B^c + 1\bigr) = 2 B^c + 24 \le \frac{1}{4} B$ by [(6.2)](#eq-6-2).

Removing Type (a) and Type (b) children leaves at least $B - \frac{1}{4} B - \frac{1}{4} B = 2^{m-1}$ surviving children. $\square$

<a id="theorem-6-4"></a>
> **Theorem 6.4 (Hausdorff dimension of potential-winning sets).** Let $u < v$ and $0 < c < 1$.
>
> 1. If $m \ge 2$ satisfies [(6.2)](#eq-6-2) and $S \subseteq \mathbb{R}$ is $(c, 2^{-m})$-winning on $[u, v]$, then there exists a $2^{m-1}$-ary regular Cantor subtree $K_{\mathcal{T}} \subseteq S \cap [u, v]$ with $\dim_H(S \cap [u, v]) \ge \dim_H(K_{\mathcal{T}}) \ge 1 - 1/m$.
>
> 2. If $S \subseteq \mathbb{R}$ is $c$-potential winning, then $\dim_H(S \cap [u, v]) = 1$.

*Proof.* For (1), fix Alice's $(c, 2^{-m})$-winning strategy on $B_0 = [u, v]$ ($\Phi_0(B_0) = 0$). Applying Lemma [6.3](#lemma-6-3) inductively constructs a regular subtree $\mathcal{T}$ in which every level $k$ node has exactly $M := 2^{m-1}$ distinct children among the $B = 2^m$ level $(k+1)$ subcells of $J$, with every branch $(B_k)$ forming a legal Bob play that avoids every open ball $A \in \mathcal{A}_j$ ($j \ge 0$): indeed, each $A \in \mathcal{A}_j$ has $\mathrm{rad}(A) \le \rho_{j+1}$, so there is a unique level $k \ge j+1$ with $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$, at which step (1) of Lemma [6.3](#lemma-6-3) keeps $B_{k+1}$ disjoint from $A$. Because Alice wins, every branch limit $x_\infty \in \bigcap_k B_k$ lies in $S \cap [u, v]$, giving a continuous map $\pi : \{1, \dots, M\}^\mathbb{N} \to S \cap [u, v]$ onto its compact image $K_{\mathcal{T}} := \pi(\{1, \dots, M\}^\mathbb{N})$ (adjacent closed dyadic cells share an endpoint, so $\pi$ is a continuous surjection onto $K_{\mathcal{T}}$, which suffices for the mass-distribution bound below).

To bound $\dim_H(K_{\mathcal{T}})$ from below, push forward the uniform product probability measure $\tilde{\nu}$ on $\{1, \dots, M\}^\mathbb{N}$ to $\nu := \pi_*\tilde{\nu}$ on $K_{\mathcal{T}}$. Let $U \subset \mathbb{R}$ be any nonempty set with $0 < \operatorname{diam}(U) < v - u$, and pick $k \ge 0$ such that $(v - u)/B^{k+1} \le \operatorname{diam}(U) < (v - u)/B^k$. Because $U$ has diameter strictly less than the level $k$ cell width $w_k = (v - u)/B^k$, it intersects at most $2$ closed level $k$ cells of $\mathcal{T}$. Since $\pi^{-1}(U)$ is covered by the corresponding at most $2$ cylinder sets of $\tilde{\nu}$-measure $M^{-k}$ each, and $M = B^{1 - 1/m}$, we obtain

$$
\nu(U) = \tilde{\nu}\bigl(\pi^{-1}(U)\bigr) \le 2 M^{-k} = 2 B^{1 - 1/m} \left(\frac{1}{B^{k+1}}\right)^{1 - 1/m} \le 2\left(\frac{B}{v - u}\right)^{1 - 1/m} \operatorname{diam}(U)^{1 - 1/m}.
$$

Summing over any countable cover $\{U_i\}$ of $K_{\mathcal{T}}$ yields

$$
1 = \nu(K_{\mathcal{T}}) \le \sum_i \nu(U_i) \le 2\left(\frac{B}{v - u}\right)^{1 - 1/m} \sum_i \operatorname{diam}(U_i)^{1 - 1/m},
$$

proving $\mathcal{H}^{1 - 1/m}(K_{\mathcal{T}}) > 0$ and hence $\dim_H(S \cap [u, v]) \ge \dim_H(K_{\mathcal{T}}) \ge 1 - 1/m$.

For (2), since $c < 1$, condition [(6.2)](#eq-6-2) holds for all sufficiently large $m$, so $\dim_H(S \cap [u, v]) \ge \sup_{m \ge m_0}(1 - 1/m) = 1$, while $\dim_H(S \cap [u, v]) \le \dim_H(\mathbb{R}) = 1$. $\square$

**Remark (Missing-digit Cantor sets).** Replacing dyadic bisection ($b_0 = s = 2$, $\alpha = 1$) in Lemma [6.3](#lemma-6-3) and Theorem [6.4](#theorem-6-4) by any base $b_0 \ge 3$ and digit subset $\Sigma \subseteq \{0, \dots, b_0 - 1\}$ of size $s = |\Sigma| \ge 2$ ($\alpha = \frac{\log s}{\log b_0}$, $B = b_0^m$, $s^m = B^\alpha$) yields $\dim_H(S \cap K_\Sigma([u, v])) = \alpha$ whenever $S$ is $c$-potential winning for some $c \in (0, \alpha)$. Indeed, for any open ball $A$ of radius $r$ with $\rho_{k+1} < r \le \rho_k$ inside an allowed level $k$ cell $J$ of width $w_k = 2\rho_k$, choosing $t \in \{0, \dots, m-1\}$ with $b_0^{-t-1} w_k < 2r \le b_0^{-t} w_k$ covers $A$ by at most $2$ allowed sub-cells at depth $t$ (Lemma [6.2](#lemma-6-2)), each containing $s^{m-t} = (b_0^{m-t})^\alpha < s (r/\rho_{k+1})^\alpha$ allowed level $(k+1)$ descendants, so $A$ meets at most $2s (r/\rho_{k+1})^\alpha \le 2s B^{\alpha - c} (r/\rho_{k+1})^c$ allowed children. Running Lemma [6.3](#lemma-6-3) with potential threshold $\frac{1}{8s}\rho_k^c$ therefore removes at most $\frac{1}{4} s^m$ Type (a) and (for large $m$, since $c < \alpha$) at most $2 B^c + 16s \le \frac{1}{4} s^m$ Type (b) allowed children, preserving a $\lceil s^m / 2 \rceil$-ary regular subtree of dimension at least $\alpha - \frac{\log 2}{m\log b_0} \to \alpha$.

<a id="fig-2"></a>

<p align="center">
  <img src="figures/all-base-potential-barrier.svg" alt="Figure 2: Dyadic potential-game pruning and simultaneous all-base barrier" width="720">
</p>

**Figure 2.** Left: inductive dyadic $(c, 2^{-m})$-potential pruning (Lemma [6.3](#lemma-6-3) and Theorem [6.4](#theorem-6-4)), removing at most $\frac{1}{4}B$ Type (a) and $\frac{1}{4}B$ Type (b) children to preserve a $2^{m-1}$-ary Cantor subtree of Hausdorff dimension at least $1 - 1/m$. Right: countable intersection of $c$-potential winning families producing the simultaneous all-base dimension-one Diophantine barrier (Theorem [1.4](#theorem-1-4)).

<a id="sec-7"></a>
## 7. Simultaneous All-Base Dimension-One Diophantine Barrier

We now verify that every constituent family of $\mathcal{B}_{\mathrm{all}}$ and $\mathcal{B}_{\mathrm{all}}^*$ is $c$-potential winning for every $c > 0$, while each fixed-word set $U_{b, M_b(m)}$ entering $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ satisfies a local $(1/2, \beta_b)$-winning budget on $[0, 1]$ (a fixed $U_{b,M}$ cannot be globally $c$-potential winning for $0 < c < 1$, since an initial closed ball $B_0$ can lie entirely inside a forbidden interval $J_{n,t}$), proving Theorem [1.4](#theorem-1-4).

<a id="sec-7-1"></a>
### 7.1. Transcendental numbers, badly approximable numbers, and two-sided Ridout sets

<a id="lemma-7-1"></a>
> **Lemma 7.1 (Countable complements and $\operatorname{Bad}$).** For every $c > 0$:
>
> 1. If $E \subset \mathbb{R}$ is countable, then $\mathbb{R} \setminus E$ is $c$-potential winning. In particular, both $\mathbb{R} \setminus \overline{\mathbb{Q}}$ and $\mathbb{R} \setminus \mathbb{Q}$ are $c$-potential winning.
>
> 2. $\operatorname{Bad}$ is $c$-potential winning.

*Proof.* For (1), enumerate $E = \{e_0, e_1, \dots\}$ (empty if $E = \varnothing$). Given $\beta \in (0, 1/4)$ and $B_0$ of radius $\rho_0 > 0$, on turn $0$ Alice plays the open balls $A_n = (e_n - r_n, e_n + r_n)$ with $r_n := 2^{-(n+1)/c}\beta\rho_0$ and plays $\mathcal{A}_k = \varnothing$ for $k \ge 1$. Their total $c$-potential is $\sum_{n=0}^\infty r_n^c = (\beta\rho_0)^c$, and every $e_n$ lies inside $A_n$. Since $\overline{\mathbb{Q}}$ and $\mathbb{Q}$ are countable, their complements are $c$-potential winning.

For (2), fix $c > 0$, $\beta \in (0, 1/4)$ ($R := \beta^{-1} > 4$), and $B_0$ of radius $\rho_0 > 0$. Set $H := R^2 > 16$, and choose $\kappa > 0$ small enough that

$$
\kappa \le \min\!\left(\frac{\beta}{4 R^5},\; \frac{\beta\rho_0 (1 - H^{-2c})^{1/c}}{2}\right).
$$

In particular $\kappa < 1/(4 H^2)$, so for any two distinct rationals $p/q \ne p'/q'$ with $q, q' \in [H^m, H^{m+1})$, we have $|p/q - p'/q'| \ge 1/(q q') > H^{-2(m+1)}$. Partition all denominators $q \ge 1$ into scales $m \ge 0$ via $q \in [H^m, H^{m+1})$, assigning scale $m$ to turn $0$ if $H^{-2(m+1)} \ge 4\rho_0$, and otherwise to the unique turn $k(m) \ge 1$ where $\rho_k \le \frac{1}{4} H^{-2(m+1)} < \rho_{k-1}$. At turn $0$, $B_0$ has diameter $2\rho_0 \le \frac{1}{2} H^{-2(m+1)}$, so at most one rational $p/q$ at scale $m$ can come within $\kappa/q^2 < \frac{1}{4} H^{-2(m+1)}$ of $B_0$; Alice deletes its $\kappa/q^2$-ball, using total turn-0 potential at most $\sum_{m=0}^\infty (\kappa H^{-2m})^c = \kappa^c/(1 - H^{-2c}) \le (\beta\rho_0)^c$. At turn $k \ge 1$, every scale $m$ assigned to turn $k$ satisfies $4\rho_k \le H^{-2(m+1)} < 4 R \rho_k$; because $H^2 = R^4 > R$, at most one scale $m$ falls in this factor $R$ window, and again at most one rational $p/q$ at that scale meets $B_k$ within $\kappa/q^2$, so deleting its ball consumes $c$-potential at most $(\kappa H^{-2m})^c = (\kappa H^2 \cdot H^{-2(m+1)})^c < (4\kappa H^2 R \rho_k)^c = (4\kappa R^5 \rho_k)^c \le (\beta\rho_k)^c$. Every point $x_\infty \in \bigcap_k B_k$ avoiding Alice's balls satisfies $|x_\infty - p/q| \ge \kappa/q^2$ for all $p/q \in \mathbb{Q}$, hence $x_\infty \in \operatorname{Bad}$. $\square$

Next we treat the full two-sided Ridout sets [(1.8)](#eq-1-8) for arbitrary (possibly overlapping) finite prime sets $P, D$ and every $\varepsilon > 0$. Define the reduced-fraction counterpart $\mathrm{Ridout}^*(P, D, \varepsilon)$ by restricting [(1.8)](#eq-1-8) to reduced fractions $\gcd(|p|, q) = 1$.

<a id="lemma-7-2"></a>
> **Lemma 7.2 (Reduced separation and unreduced reduction for Ridout sets).** Let $P, D$ be finite sets of primes and $\varepsilon > 0$.
>
> 1. If $p/q \ne p'/q'$ ($p, p' \ne 0$, $q, q' \ge 1$) with $\gcd(|p|, q) = 1$, $s_P(|p|) = s_P(|p'|) = u$, and $s_D(q) = s_D(q') = v$, then $\gcd(u, v) = 1$ and
>   <a id="eq-7-1"></a>
>   $$
>   \left|\frac{p}{q} - \frac{p'}{q'}\right| \ge \frac{u v}{q q'}. \tag{7.1}
>   $$
>
> 2. If $x \in (\mathbb{R} \setminus \mathbb{Q}) \cap \mathrm{Ridout}^*(P, D, \varepsilon)$, then $x \in \mathrm{Ridout}(P, D, \varepsilon)$.

*Proof.* For (1), since $u \mid |p|$, $v \mid q$, and $\gcd(|p|, q) = 1$, we have $\gcd(u, v) = 1$. Moreover $u \mid p$ and $u \mid p'$ imply $u \mid (p q' - p' q)$, while $v \mid q$ and $v \mid q'$ imply $v \mid (p q' - p' q)$. Since $\gcd(u, v) = 1$ and $p q' - p' q \ne 0$, we obtain $u v \mid (p q' - p' q)$ and hence $|p q' - p' q| \ge u v$, proving [(7.1)](#eq-7-1).

For (2), let $Q_1' \ge 1$ witness $x \in \mathrm{Ridout}^*(P, D, \varepsilon)$ and set $Q_1 := \max(Q_1', 2) \ge 2$ so that $\{1 \le b < Q_1\}$ is nonempty. Because $x$ is irrational, $m_0 := \min\{|x - a/b| : 1 \le b < Q_1,\; a \in \mathbb{Z}\} > 0$. Choose $Q_0 \ge Q_1$ large enough that $Q_0^\varepsilon > \max\bigl(2,\, 2(|x| + 1)/m_0\bigr)$. Take any $q \ge Q_0$ and $p \ne 0$, and write $d = \gcd(|p|, q) \ge 1$, $p = d p_0$, $q = d q_0$ ($\gcd(|p_0|, q_0) = 1$). Since $s_P(|p|) \le d\, s_P(|p_0|)$ and $s_D(q) \le d\, s_D(q_0)$, we have $s_P(|p|) s_D(q) \le d^2 s_P(|p_0|) s_D(q_0)$. If $q_0 \ge Q_1$, then $x \in \mathrm{Ridout}^*(P, D, \varepsilon)$ gives

$$
\begin{aligned}
\left|x - \frac{p}{q}\right| = \left|x - \frac{p_0}{q_0}\right|
&> \frac{s_P(|p_0|) s_D(q_0)}{q_0^{2+\varepsilon}}
= \frac{d^{2+\varepsilon} s_P(|p_0|) s_D(q_0)}{q^{2+\varepsilon}} \\
&\ge \frac{d^\varepsilon s_P(|p|) s_D(q)}{q^{2+\varepsilon}}
\ge \frac{s_P(|p|) s_D(q)}{q^{2+\varepsilon}}.
\end{aligned}
$$

If $1 \le q_0 < Q_1$ and $|p|/q \le 2(|x| + 1)$, then $s_P(|p|) s_D(q) \le |p| q \le 2(|x| + 1) q^2$, so $s_P(|p|) s_D(q)/q^{2+\varepsilon} \le 2(|x| + 1) q^{-\varepsilon} < m_0 \le |x - p/q|$. If $|p|/q > 2(|x| + 1)$, then $|x| < |p|/(2q)$ and hence $|x - p/q| \ge |p|/q - |x| > |p|/(2q)$, whereas $q^\varepsilon \ge Q_0^\varepsilon > 2$ gives $s_P(|p|) s_D(q)/q^{2+\varepsilon} \le |p|/q^{1+\varepsilon} < |p|/(2q)$. Thus $x \in \mathrm{Ridout}(P, D, \varepsilon)$. $\square$

<a id="lemma-7-3"></a>
> **Lemma 7.3 (Two-sided Ridout sets are $c$-potential winning).** For every pair of finite prime sets $P, D$, every $\varepsilon > 0$, and every $c > 0$, both $\mathrm{Ridout}^*(P, D, \varepsilon)$ and $\mathrm{Ridout}(P, D, \varepsilon)$ are $c$-potential winning.

*Proof.* By Lemma [7.1](#lemma-7-1)(1), Lemma [7.2](#lemma-7-2)(2), and Lemma [6.1](#lemma-6-1)(2), it suffices to show that $\mathrm{Ridout}^*(P, D, \varepsilon)$ is $c$-potential winning. Fix $\beta \in (0, 1/4)$ ($R = \beta^{-1} > 4$) and $B_0 = [x_0 - \rho_0, x_0 + \rho_0]$, put $\varepsilon' := \varepsilon / 2 > 0$, and set $M_0 := 2(|x_0| + \rho_0 + 1)$. Take $m_1(\varepsilon') \ge 1$ such that $2^{-\varepsilon' m_1} < 1/2$. For any reduced fraction $p/q$ with $q \ge 2^{m_1}$ and $|p|/q > M_0$, every $x \in B_0$ satisfies $|x| \le |x_0| + \rho_0 < M_0 / 2 < |p|/(2q)$, whence $|p/q - x| \ge |p|/q - |x| > |p|/(2q) > 2^{-\varepsilon' m_1} |p|/q \ge s_P(|p|) s_D(q)/q^{2+\varepsilon'}$; thus any reduced fraction with $q \ge 2^{m_1}$ whose open target ball of radius $s_P(|p|) s_D(q) / q^{2+\varepsilon'}$ meets $B_0$ obeys $|p/q| \le M_0$.

For each dyadic scale $m \ge m_0$ (with $m_0 \ge m_1$ chosen large below), partition all reduced fractions $p/q$ with $q \in [2^m, 2^{m+1})$ and $|p| \le M_0 2^{m+1}$ into groups indexed by the smooth pair $(u, v) = (s_P(|p|), s_D(q))$. Each prime exponent in $u \le M_0 2^{m+1}$ is at most $\log_2(M_0 2^{m+1})$ and each in $v < 2^{m+1}$ is at most $m + 1$, so the number of pairs $(u, v)$ at scale $m$ is bounded polynomially:

$$
G(m) \le \bigl(m + \log_2(2 M_0) + 2\bigr)^{|P| + |D|}.
$$

Inside a fixed group $(m, u, v)$, Lemma [7.2](#lemma-7-2)(1) guarantees that any two distinct reduced fractions satisfy $|p/q - p'/q'| \ge r_{m,u,v} := u v / 2^{2m+2}$, whereas their open target balls have radius at most $\delta_{m,u,v} := u v / 2^{(2+\varepsilon')m} = 4 r_{m,u,v} 2^{-\varepsilon' m}$. Assign each triple $(m, u, v)$ ($m \ge m_0$) to turn $0$ if $r_{m,u,v} \ge 4\rho_0$, and otherwise to the unique turn $k \ge 1$ where $\rho_k \le r_{m,u,v}/4 < \rho_{k-1}$ (so $r_{m,u,v} < 4 R \rho_k$). Choosing $m_0 \ge m_1$ large enough that $16 \cdot 2^{-\varepsilon' m_0} < 1$, at the assigned turn $k$ we have $2\rho_k \le r_{m,u,v}/2$ and $2\delta_{m,u,v} = 8 r_{m,u,v} 2^{-\varepsilon' m} < r_{m,u,v}/2$, so $2\rho_k + 2\delta_{m,u,v} < r_{m,u,v}$; hence *at most one* fraction in group $(m, u, v)$ can have its open target ball intersect $B_k$. Including all such intersecting open balls in $\mathcal{A}_k$:

- On turn $0$, $\delta_{m,u,v} \le M_0 2^{m+1} \cdot 2^{m+1} / 2^{(2+\varepsilon')m} = 4 M_0 2^{-\varepsilon' m}$, so the total $c$-potential is at most $\sum_{m \ge m_0} G(m) (4 M_0 2^{-\varepsilon' m})^c \le (\beta\rho_0)^c$ for $m_0$ sufficiently large (because $G(m)$ grows polynomially while $2^{-c\varepsilon' m}$ decays exponentially).

- On turn $k \ge 1$, every triple $(m, u, v)$ assigned to turn $k$ has $\delta_{m,u,v} = 4 r_{m,u,v} 2^{-\varepsilon' m} < 16 R \rho_k 2^{-\varepsilon' m}$, so the total $c$-potential is at most $\sum_{m \ge m_0} G(m) (16 R \rho_k 2^{-\varepsilon' m})^c \le (\beta\rho_k)^c$ for $m_0$ sufficiently large.

Any $x_\infty \in \bigcap_k B_k$ avoiding Alice's open balls satisfies, for every reduced $p/q$ with $q \ge 2^{m_0} \ge 2$, the weak avoidance bound $|x_\infty - p/q| \ge s_P(|p|) s_D(q)/q^{2+\varepsilon/2} > s_P(|p|) s_D(q)/q^{2+\varepsilon}$ (strictly since $q^{\varepsilon/2} > 1$ and $s_P(|p|) s_D(q) \ge 1$), proving $x_\infty \in \mathrm{Ridout}^*(P, D, \varepsilon)$. $\square$

<a id="sec-7-2"></a>
### 7.2. Base $b$ non-dense sets, quantifier order, and proof of Theorem [1.4](#theorem-1-4)(1)–(2)

A key subtlety governs fixed-word sets $U_{b,M}$ versus the union $\mathrm{ND}_b = \bigcup_{M \ge 2} U_{b,M}$: for fixed $M$, Bob can jump inside a forbidden interval once $\beta \ll b^{-M/2}$, so $U_{b,M}$ is $(c, \beta)$-winning only when $M$ satisfies an explicit budget in terms of $(b, c, \beta, \rho_0)$, whereas $\mathrm{ND}_b$ lets Alice select $M$ at turn $0$ after $\beta$ and $B_0$ are revealed and is therefore $c$-potential winning for every $c > 0$.

<a id="lemma-7-4"></a>
> **Lemma 7.4 (Fixed-word budget and $c$-potential winning for $\mathrm{ND}_b$).** Let $b \ge 2$, $M \ge 2$, and $c > 0$.
>
> 1. Every $x \in U_{b,M}$ satisfies $\{b^n x\} \notin [b^{-M}, 2 b^{-M})$ for every $n \ge 0$ (omitting the base $b$ word $0^{M-1}1$).
>
> 2. Given $\beta \in (0, 1/4)$ ($R = \beta^{-1} > 4$) and a closed ball $B_0$ of radius $\rho_0 > 0$, if
>   <a id="eq-7-2"></a>
>   $$
>   \frac{1}{1 - b^{-c}} \max\!\left\{(3 R^2)^c,\; \left(\frac{3 R}{4\rho_0}\right)^c\right\} \le b^{M c}, \tag{7.2}
>   $$
>   then $U_{b,M}$ is $(c, \beta)$-winning on $B_0$.
>
> 3. Consequently, $\mathrm{ND}_b = \bigcup_{M \ge 2} U_{b,M}$ is $c$-potential winning for every $b \ge 2$ and every $c > 0$.

*Proof.* Part (1) is immediate from $[b^{-M}, 2 b^{-M}) \subset (\frac{3}{4} b^{-M}, \frac{9}{4} b^{-M}) = I_{b,M}$.

For (2), for each integer $n \ge 0$, the forbidden set $\{x \in \mathbb{R} : \{b^n x\} \in I_{b,M}\}$ is the disjoint union over $t \in \mathbb{Z}$ of open intervals

$$
J_{n,t} := \left(\frac{t + \frac{3}{4} b^{-M}}{b^n},\; \frac{t + \frac{9}{4} b^{-M}}{b^n}\right), \qquad \mathrm{rad}(J_{n,t}) = \frac{3}{4} b^{-n - M}.
$$

Because $b \ge 2$ and $M \ge 2$, the gap between consecutive intervals $J_{n,t}$ and $J_{n,t+1}$ is $b^{-n}(1 - \frac{3}{2} b^{-M}) \ge \frac{5}{8} b^{-n} > \frac{1}{2} b^{-n}$. Assign each $n \ge 0$ to turn $0$ if $b^{-n} \ge 4\rho_0$, and otherwise to the unique turn $k(n) \ge 1$ with $\rho_k \le \frac{1}{4} b^{-n} < \rho_{k-1}$. At turn $k = k(n)$, $\operatorname{diam}(B_k) = 2\rho_k \le \frac{1}{2} b^{-n} < \frac{5}{8} b^{-n}$, so *at most one* interval $J_{n,t}$ intersects $B_k$. Alice deletes every such intersecting interval:

- On turn $0$, the total $c$-potential is bounded by $\sum_{n=0}^\infty \bigl(\frac{3}{4} b^{-n-M}\bigr)^c = \frac{(3/4)^c}{1 - b^{-c}} b^{-Mc} \le (\beta\rho_0)^c$ by [(7.2)](#eq-7-2).

- On turn $k \ge 1$, every $n$ assigned to turn $k$ satisfies $b^{-n} < 4\rho_{k-1} \le 4 R \rho_k$. Letting $n_1$ be the least such $n$, every assigned index has $n = n_1 + j$ ($j \ge 0$) and $b^{-n} < 4 R \rho_k b^{-j}$, so the total $c$-potential is bounded by
  $$
  \sum_{j=0}^\infty \left(\frac{3}{4}\cdot 4 R \rho_k b^{-j-M}\right)^c = \frac{(3 R)^c}{1 - b^{-c}} b^{-Mc} \rho_k^c = \frac{(3 R^2)^c}{1 - b^{-c}} b^{-Mc} (\beta\rho_k)^c \le (\beta\rho_k)^c
  $$
  by [(7.2)](#eq-7-2).

If $x_\infty \in \bigcap_k B_k$ avoids all deleted intervals, then for every $n \ge 0$ we have $x_\infty \in B_{k(n)}$ and hence $x_\infty \notin \bigcup_{t \in \mathbb{Z}} J_{n,t}$, so $\{b^n x_\infty\} \notin I_{b,M}$, proving $x_\infty \in U_{b,M}$.

For (3), given any $\beta \in (0, 1/4)$ and $B_0$, pick $M \ge 2$ large enough to satisfy [(7.2)](#eq-7-2); since $U_{b,M} \subseteq \mathrm{ND}_b$, monotonicity gives $(c, \beta)$-winning for $\mathrm{ND}_b$ on $B_0$. $\square$

*Proof of Theorem [1.4](#theorem-1-4)(1)–(2).* For (1), $\mathcal{B}_{\mathrm{all}}$ in [(1.9)](#eq-1-9) is a countable intersection of sets that are $c$-potential winning for every $c > 0$: $\mathbb{R} \setminus \overline{\mathbb{Q}}$ and $\operatorname{Bad}$ by Lemma [7.1](#lemma-7-1), every $\mathrm{Ridout}(P, D, 1/(k+1))$ ($P, D$ finite sets of primes, $k \ge 0$) by Lemma [7.3](#lemma-7-3), and every $\mathrm{ND}_b$ ($b \ge 2$) by Lemma [7.4](#lemma-7-4)(3). By Lemma [6.1](#lemma-6-1)(2), $\mathcal{B}_{\mathrm{all}}$ is $c$-potential winning for every $c > 0$. Taking $c = 1/2$ in Theorem [6.4](#theorem-6-4)(2) gives $\dim_H(\mathcal{B}_{\mathrm{all}} \cap [u, v]) = 1$ for every $u < v$. Every $x \in \mathcal{B}_{\mathrm{all}}$ satisfies $\mathrm{Ridout}(P, D, \varepsilon)$ for arbitrary real $\varepsilon > 0$ by picking $k$ with $1/(k+1) \le \varepsilon$. Moreover, $x \in \operatorname{Bad}$ gives $\mu(x) = 2$, while for each integer base $b \ge 2$, taking $P = \varnothing$, $D = D_b$ (the finite set of prime divisors of $b$), and $q = b^n$ gives $s_\varnothing(|p|) = 1$ and $s_{D_b}(b^n) = b^n$, so $x \in \mathrm{Ridout}(\varnothing, D_b, \varepsilon)$ yields $|x - p/b^n| > b^n / (b^n)^{2+\varepsilon} = (b^n)^{-(1+\varepsilon)}$ for all sufficiently large $n$ and all $p \in \mathbb{Z} \setminus \{0\}$ (while $p = 0$ is immediate since $x \ne 0$ is irrational); combined with $\inf_{p \in \mathbb{Z}} |x - p/b^n| \le \frac{1}{2} b^{-n}$, this proves $\mu_b(x) = 1$.

For (2), fix $m \ge 12$, $c = 1/2$, $\beta = 2^{-m}$, and $B_0 = [0, 1]$ ($\rho_0 = 1/2$). Note $2\cdot (2^m)^{1/2} + 24 \le \frac{1}{4}\cdot 2^m$ holds for every $m \ge 12$ (at $m = 12$, $2\cdot 64 + 24 = 152 \le 1024$). Enumerate all constituent sets of $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ by $j \in \mathbb{N}$ so that $U_{b, M_b(m)}$ ($b \ge 2$) sits at index $j = 2b - 1$, leaving all even indices for $\mathbb{R} \setminus \overline{\mathbb{Q}}$, $\operatorname{Bad}$, and all $\mathrm{Ridout}(P, D, 1/(k+1))$. In Lemma [6.1](#lemma-6-1)(1) at $c = 1/2$, index $j = 2b - 1$ receives parameter $\beta_j = 2^{-2(j+1)}\beta = 2^{-(m + 4b)}$, so $R_b := \beta_j^{-1} = 2^{m + 4b}$. For every $b \ge 2$, we have $(1 - b^{-1/2})^{-1} \le (1 - 2^{-1/2})^{-1} < 4$ and $\frac{3 R_b}{4\rho_0} = \frac{3}{2} R_b < 3 R_b^2$, while $M_b(m) = \lceil(\log 48 + (2m + 8b)\log 2)/\log b\rceil$ satisfies $b^{M_b(m)} \ge 48 \cdot 2^{2m + 8b} = 48 R_b^2$ (and $M_b(m) \ge 2$ since $48 \cdot 4^{12+4b} > b^2$). Taking square roots gives

$$
\frac{1}{1 - b^{-1/2}}\max\!\left\{(3 R_b^2)^{1/2},\, \left(\frac{3 R_b}{4\rho_0}\right)^{1/2}\right\} < 4\sqrt{3}\, R_b = (48 R_b^2)^{1/2} \le b^{M_b(m)/2},
$$

verifying [(7.2)](#eq-7-2) for every $b \ge 2$ simultaneously. Thus Lemma [7.4](#lemma-7-4)(2) and Lemma [6.1](#lemma-6-1)(1) prove that $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ is $(1/2, 2^{-m})$-winning on $[0, 1]$, whence Theorem [6.4](#theorem-6-4)(1) yields $\dim_H(\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m) \cap [0, 1]) \ge 1 - 1/m$, and Lemma [7.4](#lemma-7-4)(1) ensures omission of $0^{M_b(m)-1}1$ across every base $b \ge 2$. $\square$

<a id="sec-7-3"></a>
### 7.3. Mahler $S$-number refinement of type at most $3$

Finally, we verify on paper that intersecting $\mathcal{B}_{\mathrm{all}}$ with all algebraic separation sets $\mathcal{S}_2(d, \varepsilon)$ preserves Hausdorff dimension $1$ and produces Mahler $S$-numbers [[35](#ref-mahler1932)] of type at most $3$.

<a id="proposition-7-5"></a>
> **Proposition 7.5 (All-degree algebraic separation and Mahler $S$-number measure).** 1. For every $d \ge 1$, $\varepsilon > 0$, and $c > 0$, the set $\mathcal{S}_2(d, \varepsilon)$ is $c$-potential winning.
>
> 2. Every $x \in \operatorname{Bad} \cap \bigcap_{d \ge 1,\, \varepsilon \in \mathbb{Q}_{>0}} \mathcal{S}_2(d, \varepsilon)$ satisfies $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$ for every nonzero polynomial $P \in \mathbb{Z}[X]$ of degree at most $d$.

*Proof.* For (1), fix $\beta \in (0, 1/4)$ and $B_0$ of radius $\rho_0 > 0$, and put $\beta_1 := 2^{-2/c}\beta$ ($R_1 := \beta_1^{-1}$). Consider two distinct algebraic numbers $\alpha_1 \ne \alpha_2 \in \mathbb{C}$ of degrees $d_1, d_2 \le d$ and heights $H(\alpha_i) \in [H, 2H)$ ($H = 2^m$), with primitive irreducible minimal polynomials $P_1, P_2 \in \mathbb{Z}[X]$ and Mahler measures $M(P_i) \le \sqrt{d+1}\, H(P_i) < 2\sqrt{d+1}\, H$. If $P_1 \ne P_2$, their nonzero integer resultant obeys $1 \le |\operatorname{Res}(P_1, P_2)| \le |\alpha_1 - \alpha_2|\cdot 2^{d_1 d_2 - 1} M(P_1)^{d_2} M(P_2)^{d_1}$, yielding $|\alpha_1 - \alpha_2| \ge c_2(d) H^{-2d}$ with $c_2(d) := 2^{-(d^2+2d-1)}(d+1)^{-d}$. If $P_1 = P_2 = P$ ($d_1 \ge 2$), applying Hadamard's inequality to the Vandermonde matrix $V$ after subtracting row $1$ from row $2$ in $1 \le |\operatorname{Disc}(P)|^{1/2} = |a_{d_1}|^{d_1-1}|\det V|$ yields $|\alpha_1 - \alpha_2| \ge d_1^{-(d_1+2)/2} M(P)^{-(d_1-1)} \ge c_2(d) H^{-2d}$. Thus every distinct pair at scale $m$ obeys $|\alpha_1 - \alpha_2| \ge r_m := c_2(d) 2^{-2dm}$, whereas the target intervals $I_\mathbb{R}(\alpha) = \{x \in \mathbb{R} : |x - \alpha| < \delta_m\}$ have radius at most $\delta_m := 2^{-(2d+\varepsilon)m} = c_2(d)^{-1} r_m 2^{-\varepsilon m}$. Choose $m_0$ large enough that $4 c_2(d)^{-1} 2^{-\varepsilon m_0} < 1$ and the geometric series $\sum_{m \ge m_0} 2^{-c\varepsilon m}$ satisfies Alice's $(c, \beta_1)$-potential budget on every turn: assigning scale $m \ge m_0$ to turn $0$ when $r_m \ge 4\rho_0$ and to the unique first turn $k(m) \ge 1$ with $\rho_k \le r_m/4$ otherwise ensures $2\rho_k + 2\delta_m < r_m$, so at most one nonempty $I_\mathbb{R}(\alpha)$ at scale $m$ meets $B_{k(m)}$ (by the complex triangle inequality). Hence the large-height set $\mathcal{S}_2^{\ge m_0}(d, \varepsilon) := \{x \in \mathbb{R} : \forall \alpha \in \overline{\mathbb{Q}} \text{ with } \deg(\alpha) \le d,\; H(\alpha) \ge 2^{m_0},\; |x - \alpha| \ge H(\alpha)^{-2d-\varepsilon}\}$ is $(c, \beta_1)$-winning on $B_0$. Since $\mathbb{R} \setminus \overline{\mathbb{Q}}$ is $c$-potential winning by Lemma [7.1](#lemma-7-1)(1) (in particular $(c, 2^{-1/c}\beta)$-winning on $B_0$), Lemma [6.1](#lemma-6-1)(1) shows that $(\mathbb{R} \setminus \overline{\mathbb{Q}}) \cap \mathcal{S}_2^{\ge m_0}(d, \varepsilon)$ is $(c, \beta)$-winning on $B_0$. For any $x$ in this intersection, the small-height set $E_{d, m_0} := \{\alpha \in \overline{\mathbb{Q}} : \deg(\alpha) \le d,\; H(\alpha) < 2^{m_0}\}$ is finite and avoids $x$, so $C(x, d, \varepsilon) := \min\bigl(1,\, \min_{\alpha \in E_{d, m_0}} |x - \alpha| H(\alpha)^{2d+\varepsilon}\bigr) > 0$ gives $|x - \alpha| \ge C(x, d, \varepsilon) H(\alpha)^{-2d-\varepsilon}$ for every algebraic $\alpha$ of degree at most $d$. By monotonicity, $\mathcal{S}_2(d, \varepsilon)$ is $(c, \beta)$-winning on $B_0$, hence $c$-potential winning.

For (2), let $P(X) = a_d \prod_{i=1}^d (X - \alpha_i) \in \mathbb{Z}[X]$ be primitive irreducible of degree $d \ge 2$, with $\alpha_1$ closest to $x$. Then $|\alpha_1 - \alpha_i| \le 2|x - \alpha_i|$ for $i \ge 2$ gives $|P(x)| \ge 2^{-(d-1)}|x - \alpha_1||P'(\alpha_1)|$. Factoring $1 \le |\operatorname{Disc}(P)|^{1/2} = |P'(\alpha_1)| \cdot |a_d|^{d-2} |\det V(\alpha_2, \dots, \alpha_d)|$ and applying Hadamard's inequality yields $|P'(\alpha_1)| \ge c_3(d) H(P)^{-(d-2)}$, which combines with $|x - \alpha_1| \ge C(x, d, \varepsilon) H(P)^{-2d-\varepsilon}$ to give $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$ (while degree $1$ follows directly from $x \in \operatorname{Bad}$). Factoring a general nonzero $P \in \mathbb{Z}[X]$ into primitive irreducible factors $Q_1 \cdots Q_r$ and using $\prod_j H(Q_j) \le 2^d M(P) \le 2^d \sqrt{d+1}\, H(P)$ extends the bound to all nonzero polynomials of degree at most $d$. Combining (1) with Lemma [6.1](#lemma-6-1)(2) and Theorem [6.4](#theorem-6-4)(2) completes Theorem [1.4](#theorem-1-4)(3). $\square$

**Remark (Relation to stronger winning theorems).** Stronger winning properties are known separately for each component: Beresnevich, Nesharim, and Yang [[14](#ref-beresnevich-nesharim-yang2022)] proved that badly approximable points on Veronese curves are hyperplane absolute winning (yielding optimal algebraic-approximation exponents rather than $2d + \varepsilon$), while Broderick, Fishman, and Kleinbock [[19](#ref-broderick-fishman-kleinbock2011)] established winning properties for non-dense orbits of toral endomorphisms under Schmidt's game. The self-contained one-dimensional $(c, \beta)$-potential game in Sections [6](#sec-6)–[7](#sec-7) yields both full Hausdorff dimension for $\mathcal{B}_{\mathrm{all}}$ and $\mathcal{B}_{\mathrm{all}}^*$ and the explicit $x$-independent word-length budget $M_b(m)$ of Theorem [1.4](#theorem-1-4)(2) in a single elementary framework.

<a id="tab-2"></a>

**Table 2.** Alignment between manuscript theorems, Lean 4.36.0 modules (74 audited endpoints), and external / paper-only companions.

| Manuscript Result | Lean 4 Module | Audited Scope | External / Paper Companion |
| --- | --- | --- | --- |
| Thm [1.1](#theorem-1-1), Lems. [2.1](#lemma-2-1)–[2.2](#lemma-2-2) | `EulerBetaReciprocity` | $14$ (series + mod $p$ CRT) | $\log 2$ boundary remark |
| Thm [1.2](#theorem-1-2), Lems. [3.1](#lemma-3-1)–[3.4](#lemma-3-4) | `EulerBetaReciprocity` | $6$ (lift, band ineq., split, Gram) | PNT + [[17](#ref-bourgain-chang2006), Cor. 4.5] |
| Prop. [4.1](#proposition-4-1) | `BBPFormula` | $12$ (BBP, resultant, shift) | $4$-pole Baker remark |
| Thm [1.3](#theorem-1-3)(1), Props. [4.2](#proposition-4-2)–[4.3](#proposition-4-3) | `BBPZeroRelation` | $10$ (mod $8$ split, $Z_n$, CRT) | Bailey [[6](#ref-bailey2023)] + [[17](#ref-bourgain-chang2006), Cor. 4.5] |
| Thm [1.3](#theorem-1-3)(2)–(3), Prop. [5.2](#proposition-5-2)(1) | `AllBandAndDisk` | $6$ ($D_n^{(R)}$, $Z_n^{\mathrm{all}}$, wall, $D_4$) | Disk, AGM, Mahler barriers |
| Thm [6.4](#theorem-6-4), Lems. [6.1](#lemma-6-1)–[6.3](#lemma-6-3) | `PotentialGame` | $9$ (games, pruning, $\dim_H=1$) | Missing-digit $K_\Sigma$ remark |
| Thm [1.4](#theorem-1-4)(1)–(2), Lems. [7.1](#lemma-7-1)–[7.4](#lemma-7-4) | `BarrierAllBase` | $17$ ($\operatorname{Bad}$, Ridout, $\mathrm{ND}_b$, unif.) | $\mu, \mu_b$; Prop. [7.5](#proposition-7-5) |

**Remark (Verification alignment).** The companion Lean 4.36.0 formalization (`lean/Main.lean`, 7 cold-built and `leanchecker -v` replayed modules totaling 7,673 lines, with all 74 audited endpoints depending exclusively on `propext`, `Classical.choice`, and `Quot.sound`) verifies the finite, algebraic, game-theoretic, and Hausdorff-dimension results listed in Table [2](#tab-2). Specifically, `EulerBetaReciprocity.lean` verifies Lemma [2.1](#lemma-2-1), Lemma [2.2](#lemma-2-2), Theorem [1.1](#theorem-1-1), and Lemmas [3.1](#lemma-3-1)–[3.4](#lemma-3-4): note that `bourgain_chang_block_split` assumes the blockwise bound as a hypothesis and `eulerBeta_plateau_bands_disjoint` and `cross_base_band_disjoint_2_3` verify the band-endpoint inequalities, while the Prime Number Theorem count and final application of Bourgain–Chang [[17](#ref-bourgain-chang2006), Corollary 4.5] concluding Theorem [1.2](#theorem-1-2) are proved on paper. The modules `BBPFormula.lean` and `BBPZeroRelation.lean` verify Proposition [4.1](#proposition-4-1), Proposition [4.2](#proposition-4-2) (other than the Bailey shift comparison [(4.4)](#eq-4-4)), and Proposition [4.3](#proposition-4-3), while `AllBandAndDisk.lean` verifies Proposition [5.1](#proposition-5-1) (`allBandZeroHead_spec` gives the error bound, prime matching, and denominator containment), the irrationality wall of Theorem [1.3](#theorem-1-3)(3), and the $D_4$ congruence [(5.3)](#eq-5-3). Finally, `PotentialGame.lean` and `BarrierAllBase.lean` verify Lemmas [6.1](#lemma-6-1)–[6.3](#lemma-6-3), Theorem [6.4](#theorem-6-4) (`dyadic_tree_dimH_ge` establishes the Hausdorff-dimension bound for the image of the dyadic coding), Lemmas [7.1](#lemma-7-1)–[7.4](#lemma-7-4), and the dimension and membership assertions of Theorem [1.4](#theorem-1-4)(1)–(2) (`allBaseBarrier_mem_props` establishes transcendence, $\operatorname{Bad}$, Ridout, and $\mathrm{ND}_b$ membership, from which $\mu(x) = 2$ and $\mu_b(x) = 1$ follow on paper). The external Bourgain–Chang step, the companion barriers of Propositions [5.2](#proposition-5-2)(2)–(3), [5.3](#proposition-5-3), [5.4](#proposition-5-4), and the Mahler $S$-number refinement of Proposition [7.5](#proposition-7-5) are presented directly on paper above.

<a id="sec-references"></a>
## References

<a id="ref-adamczewski-bugeaud2007"></a>
1. Boris Adamczewski and Yann Bugeaud. On the complexity of algebraic numbers. I. Expansions in integer bases. *Ann. of Math. (2)*, 165(2):547–565, 2007. [doi:10.4007/annals.2007.165.547](https://doi.org/10.4007/annals.2007.165.547)

<a id="ref-adamczewski-dreyfus-hardouin2021"></a>
2. Boris Adamczewski, Thomas Dreyfus, and Charlotte Hardouin. Hypertranscendence and linear difference equations. *J. Amer. Math. Soc.*, 34(2):475–503, 2021. arXiv:1910.01874. [doi:10.1090/jams/960](https://doi.org/10.1090/jams/960)

<a id="ref-adamczewski-faverjon2017"></a>
3. Boris Adamczewski and Colin Faverjon. Méthode de Mahler : relations linéaires, transcendance et applications aux nombres automatiques. *Proc. Lond. Math. Soc. (3)*, 115(1):55–90, 2017. [doi:10.1112/plms.12038](https://doi.org/10.1112/plms.12038)

<a id="ref-adamczewski-faverjon2026"></a>
4. Boris Adamczewski and Colin Faverjon. Mahler's method in several variables and finite automata. *Ann. of Math. (2)*, 204(2):455–533, 2026. [doi:10.4007/annals.2026.204.2.1](https://doi.org/10.4007/annals.2026.204.2.1)

<a id="ref-adamczewski-rivoal2009"></a>
5. Boris Adamczewski and Tanguy Rivoal. Irrationality measures for some automatic real numbers. *Math. Proc. Cambridge Philos. Soc.*, 147(3):659–678, 2009. [doi:10.1017/S0305004109002643](https://doi.org/10.1017/S0305004109002643)

<a id="ref-bailey2023"></a>
6. David H. Bailey. A Compendium of BBP-Type Formulas for Mathematical Constants. Online compendium, updated edition, April 2023. [https://www.davidhbailey.com/dhbpapers/bbp-formulas.pdf](https://www.davidhbailey.com/dhbpapers/bbp-formulas.pdf).

<a id="ref-bailey-borwein-plouffe1997"></a>
7. David H. Bailey, Peter B. Borwein, and Simon Plouffe. On the rapid computation of various polylogarithmic constants. *Math. Comp.*, 66(218):903–913, 1997. [doi:10.1090/S0025-5718-97-00856-9](https://doi.org/10.1090/S0025-5718-97-00856-9)

<a id="ref-bailey-crandall2001"></a>
8. David H. Bailey and Richard E. Crandall. On the random character of fundamental constant expansions. *Experiment. Math.*, 10(2):175–190, 2001. [doi:10.1080/10586458.2001.10504441](https://doi.org/10.1080/10586458.2001.10504441)

<a id="ref-bailey-crandall2002"></a>
9. David H. Bailey and Richard E. Crandall. Random generators and normal numbers. *Experiment. Math.*, 11(4):527–546, 2002. [doi:10.1080/10586458.2002.10504704](https://doi.org/10.1080/10586458.2002.10504704)

<a id="ref-baker1966"></a>
10. Alan Baker. Linear forms in the logarithms of algebraic numbers. *Mathematika*, 13(2):204–216, 1966. [doi:10.1112/S0025579300003971](https://doi.org/10.1112/S0025579300003971)

<a id="ref-baker1967"></a>
11. Alan Baker. Linear forms in the logarithms of algebraic numbers (III). *Mathematika*, 14(2):220–228, 1967. [doi:10.1112/S0025579300003843](https://doi.org/10.1112/S0025579300003843)

<a id="ref-becher-heiber-slaman2014"></a>
12. Verónica Becher, Pablo Ariel Heiber, and Theodore A. Slaman. Normal numbers and the Borel hierarchy. *Fund. Math.*, 226(1):63–77, 2014. [doi:10.4064/fm226-1-4](https://doi.org/10.4064/fm226-1-4)

<a id="ref-becher-heiber-slaman2015"></a>
13. Verónica Becher, Pablo Ariel Heiber, and Theodore A. Slaman. A computable absolutely normal Liouville number. *Math. Comp.*, 84(296):2939–2952, 2015. [doi:10.1090/mcom/2964](https://doi.org/10.1090/mcom/2964)

<a id="ref-beresnevich-nesharim-yang2022"></a>
14. Victor Beresnevich, Erez Nesharim, and Lei Yang. Winning property of badly approximable points on curves. *Duke Math. J.*, 171(14):2841–2880, 2022. arXiv:2005.02128. [doi:10.1215/00127094-2022-0038](https://doi.org/10.1215/00127094-2022-0038)

<a id="ref-borel1909"></a>
15. Émile Borel. Les probabilités dénombrables et leurs applications arithmétiques. *Rend. Circ. Mat. Palermo*, 27(1):247–271, 1909. [doi:10.1007/BF03019651](https://doi.org/10.1007/BF03019651)

<a id="ref-borwein-borwein1987"></a>
16. Jonathan M. Borwein and Peter B. Borwein. *Pi and the AGM: A Study in Analytic Number Theory and Computational Complexity*. *Canadian Mathematical Society Series of Monographs and Advanced Texts*. Wiley-Interscience, New York, 1987.

<a id="ref-bourgain-chang2006"></a>
17. Jean Bourgain and Mei-Chu Chang. Exponential sum estimates over subgroups and almost subgroups of $\mathbb{Z}_Q^*$, where $Q$ is composite with few prime factors. *Geom. Funct. Anal.*, 16(2):327–366, 2006. [doi:10.1007/s00039-006-0558-7](https://doi.org/10.1007/s00039-006-0558-7)

<a id="ref-brent2020"></a>
18. Richard P. Brent. The Borwein brothers, Pi and the AGM. In *From Analysis to Visualization: A Celebration of the Life and Legacy of Jonathan M. Borwein*, volume 313 of *Springer Proceedings in Mathematics & Statistics*, pages 323–347. Springer, Cham, 2020. arXiv:1802.07558. [doi:10.1007/978-3-030-36568-4_21](https://doi.org/10.1007/978-3-030-36568-4_21)

<a id="ref-broderick-fishman-kleinbock2011"></a>
19. Ryan Broderick, Lior Fishman, and Dmitry Kleinbock. Schmidt's game, fractals, and orbits of toral endomorphisms. *Ergodic Theory Dynam. Systems*, 31(4):1095–1107, 2011. arXiv:1001.0318. [doi:10.1017/S0143385710000374](https://doi.org/10.1017/S0143385710000374)

<a id="ref-broderick-fishman-kleinbock-reich-weiss2012"></a>
20. Ryan Broderick, Lior Fishman, Dmitry Kleinbock, Asaf Reich, and Barak Weiss. The set of badly approximable vectors is strongly $C^1$ incompressible. *Math. Proc. Cambridge Philos. Soc.*, 153(2):319–339, 2012. [doi:10.1017/S0305004112000242](https://doi.org/10.1017/S0305004112000242)

<a id="ref-brown2017"></a>
21. Francis Brown. Notes on motivic periods. *Commun. Number Theory Phys.*, 11(3):557–655, 2017. [doi:10.4310/CNTP.2017.v11.n3.a2](https://doi.org/10.4310/CNTP.2017.v11.n3.a2)

<a id="ref-bugeaud2012"></a>
22. Yann Bugeaud. *Distribution Modulo One and Diophantine Approximation*. Volume 193 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2012. [doi:10.1017/CBO9781139017732](https://doi.org/10.1017/CBO9781139017732)

<a id="ref-chudnovsky2026a"></a>
23. Gregory V. Chudnovsky. Irrationality exponents of logarithmic numbers: Values, quotients, and graded approximation. Preprint, arXiv:2610.28079, October 2026. [https://arxiv.org/abs/2610.28079](https://arxiv.org/abs/2610.28079).

<a id="ref-chudnovsky2026b"></a>
24. Gregory V. Chudnovsky. Logarithms of algebraic numbers: the irrationality exponent and the rank of conjugate ratios. Preprint, arXiv:2611.35134, November 2026. [https://arxiv.org/abs/2611.35134](https://arxiv.org/abs/2611.35134).

<a id="ref-dreyfus-hardouin-roques2018"></a>
25. Thomas Dreyfus, Charlotte Hardouin, and Julien Roques. Hypertranscendence of solutions of Mahler equations. *J. Eur. Math. Soc. (JEMS)*, 20(9):2209–2238, 2018. [doi:10.4171/JEMS/810](https://doi.org/10.4171/JEMS/810)

<a id="ref-fishman-simmons-urbanski2018"></a>
26. Lior Fishman, David Simmons, and Mariusz Urbański. Diophantine approximation and the geometry of limit sets in Gromov hyperbolic metric spaces. *Mem. Amer. Math. Soc.*, 254(1215):v+137, 2018. arXiv:1301.5630; Appendix C develops the potential function game. [doi:10.1090/memo/1215](https://doi.org/10.1090/memo/1215)

<a id="ref-guo-wen-wu2014"></a>
27. Ying-Jun Guo, Zhi-Xiong Wen, and Wen Wu. On the irrationality exponent of the regular paperfolding numbers. *Linear Algebra Appl.*, 446:237–264, 2014. [doi:10.1016/j.laa.2013.12.023](https://doi.org/10.1016/j.laa.2013.12.023)

<a id="ref-hardy1915"></a>
28. Godfrey Harold Hardy. On the expression of a number as the sum of two squares. *Quart. J. Pure Appl. Math.*, 46:263–283, 1915.

<a id="ref-hochman2026"></a>
29. Michael Hochman. Dense times-*b* orbits from times-*a* invariant sets and measures, in zero entropy. Preprint, arXiv:2609.21481, September 2026. [https://arxiv.org/abs/2609.21481](https://arxiv.org/abs/2609.21481).

<a id="ref-huxley2003"></a>
30. Martin Neil Huxley. Exponential sums and lattice points III. *Proc. Lond. Math. Soc. (3)*, 87(3):591–609, 2003. [doi:10.1112/S0024611503014485](https://doi.org/10.1112/S0024611503014485)

<a id="ref-iwaniec-kowalski2004"></a>
31. Henryk Iwaniec and Emmanuel Kowalski. *Analytic Number Theory*. Volume 53 of *American Mathematical Society Colloquium Publications*. American Mathematical Society, Providence, RI, 2004. [doi:10.1090/coll/053](https://doi.org/10.1090/coll/053)

<a id="ref-kempner1916"></a>
32. Aubrey J. Kempner. On transcendental numbers. *Trans. Amer. Math. Soc.*, 17(4):476–482, 1916. [doi:10.1090/S0002-9947-1916-1501054-4](https://doi.org/10.1090/S0002-9947-1916-1501054-4)

<a id="ref-kuipers-niederreiter1974"></a>
33. Lauwerens Kuipers and Harald Niederreiter. *Uniform Distribution of Sequences*. *Pure and Applied Mathematics*. Wiley-Interscience, New York, 1974.

<a id="ref-liu-jiang-zhang2026"></a>
34. Jingwen Liu, Kai Jiang, and Pingwen Zhang. Irrationality exponents of logarithms of positive rational numbers. Preprint, arXiv:2610.10192, October 2026. Revised November 2026; [https://arxiv.org/abs/2610.10192](https://arxiv.org/abs/2610.10192).

<a id="ref-mahler1932"></a>
35. Kurt Mahler. Zur Approximation der Exponentialfunktion und des Logarithmus. Teil I. *J. Reine Angew. Math.*, 166:118–136, 1932. [doi:10.1515/crll.1932.166.118](https://doi.org/10.1515/crll.1932.166.118)

<a id="ref-mahler1953"></a>
36. Kurt Mahler. On the approximation of $\pi$. *Nederl. Akad. Wetensch. Proc. Ser. A*, 56:30–42, 1953. Also published as Indag. Math. 15 (1953), 30–42.

<a id="ref-nishioka1996"></a>
37. Kumiko Nishioka. *Mahler Functions and Transcendence*. Volume 1631 of *Lecture Notes in Mathematics*. Springer, Berlin–Heidelberg, 1996. [doi:10.1007/BFb0093672](https://doi.org/10.1007/BFb0093672)

<a id="ref-olsen2004"></a>
38. Lars Olsen. Extremely non-normal numbers. *Math. Proc. Cambridge Philos. Soc.*, 137(1):43–53, 2004. [doi:10.1017/S0305004104007601](https://doi.org/10.1017/S0305004104007601)

<a id="ref-openai2026"></a>
39. OpenAI. The irrationality exponent of $\pi$ is $2$. Preprint, September 24, GitHub commit `3344da59991ed94f9ba711217b29c1d760badfa6`, 2026. [https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf).

<a id="ref-rabinowitz-wagon1995"></a>
40. Stanley Rabinowitz and Stan Wagon. A spigot algorithm for the digits of $\pi$. *Amer. Math. Monthly*, 102(3):195–203, 1995. [doi:10.1080/00029890.1995.11990560](https://doi.org/10.1080/00029890.1995.11990560)

<a id="ref-ridout1957"></a>
41. D. Ridout. Rational approximations to algebraic numbers. *Mathematika*, 4(2):125–131, 1957. [doi:10.1112/S0025579300001182](https://doi.org/10.1112/S0025579300001182)

<a id="ref-ridout1958"></a>
42. D. Ridout. The $p$-adic generalization of the Thue–Siegel–Roth theorem. *Mathematika*, 5(1):40–48, 1958. [doi:10.1112/S0025579300001339](https://doi.org/10.1112/S0025579300001339)

<a id="ref-roth1955"></a>
43. Klaus Friedrich Roth. Rational approximations to algebraic numbers. *Mathematika*, 2(1):1–20, 1955. Corrigendum, ibid. 2 (1955), 168. [doi:10.1112/S0025579300000644](https://doi.org/10.1112/S0025579300000644)

<a id="ref-schmidt1966"></a>
44. Wolfgang M. Schmidt. On badly approximable numbers and certain games. *Trans. Amer. Math. Soc.*, 123(1):178–199, 1966. [doi:10.1090/S0002-9947-1966-0195595-4](https://doi.org/10.1090/S0002-9947-1966-0195595-4)

<a id="ref-sierpinski1906"></a>
45. Wacław Sierpiński. O pewnem zagadnieniu z rachunku funkcyj asymptotycznych. *Prace Mat.-Fiz.*, 17:77–118, 1906.

<a id="ref-tsang1992"></a>
46. Kai-Man Tsang. Higher-power moments of $\Delta(x)$, $E(t)$ and $P(x)$. *Proc. Lond. Math. Soc. (3)*, 65(1):65–84, 1992. [doi:10.1112/plms/s3-65.1.65](https://doi.org/10.1112/plms/s3-65.1.65)

<a id="ref-vaaler1985"></a>
47. Jeffrey D. Vaaler. Some extremal functions in Fourier analysis. *Bull. Amer. Math. Soc. (N.S.)*, 12(2):183–216, 1985. [doi:10.1090/S0273-0979-1985-15349-2](https://doi.org/10.1090/S0273-0979-1985-15349-2)

<a id="ref-vanderpoorten-shallit1992"></a>
48. Alfred J. van der Poorten and Jeffrey Shallit. Folded continued fractions. *J. Number Theory*, 40(2):237–250, 1992. [doi:10.1016/0022-314X(92)90042-N](https://doi.org/10.1016/0022-314X(92)90042-N)

<a id="ref-weil1948"></a>
49. André Weil. On some exponential sums. *Proc. Natl. Acad. Sci. U.S.A.*, 34(5):204–207, 1948. [doi:10.1073/pnas.34.5.204](https://doi.org/10.1073/pnas.34.5.204)

<a id="ref-weyl1916"></a>
50. Hermann Weyl. Über die Gleichverteilung von Zahlen mod. Eins. *Math. Ann.*, 77(3):313–352, 1916. [doi:10.1007/BF01475864](https://doi.org/10.1007/BF01475864)

<a id="ref-yu2026-baseb"></a>
51. Yin-Kai Yu. The base-*b* irrationality exponent of $\pi$ is one. arXiv:2612.06532 [math.NT], version 1.2.1, December 2026. [https://arxiv.org/abs/2612.06532](https://arxiv.org/abs/2612.06532). [doi:10.5281/zenodo.24798489](https://doi.org/10.5281/zenodo.24798489)

<a id="ref-yu2026-ridout"></a>
52. Yin-Kai Yu. Ridout's theorem for $\pi$. Preprint, version 1.1.0, December 2026. [https://www.yykspace.com/pi-ridout-theorem/](https://www.yykspace.com/pi-ridout-theorem/).

<a id="ref-zeilberger-zudilin2020"></a>
53. Doron Zeilberger and Wadim Zudilin. The irrationality measure of $\pi$ is at most $7.103205334137\dots$. *Mosc. J. Comb. Number Theory*, 9(4):407–419, 2020. arXiv:1912.06345. [doi:10.2140/moscow.2020.9.407](https://doi.org/10.2140/moscow.2020.9.407)
