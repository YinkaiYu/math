# Ergodic optimization and radian Gauss sums on missing-digit Cantor sets

**Yin-Kai Yu**  
*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026

[PDF Edition](main.pdf) · [Online HTML Reader](https://www.yykspace.com/math/papers/06-ergodic-optimization-cantor-gauss/) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)

---

## Abstract

What minimal trigonometric degree can detect whether an orbit of the expanding circle map $T_b(x) = bx \bmod 1$ omits a single base $b$ digit, and which invariant orbit minimizes the radian Gauss kernel $f_q(x) = 2\sum_{k=1}^{\infty} q^{k^2}\cos(2\pi k^2 x)$ on the middle-thirds Cantor set? We develop a quantitative ergodic optimization theory on missing-digit Cantor subshifts $\mathcal{C}_b(a) = \{x \in \mathbb{T} : \{b^n x\} \notin (a/b, (a+1)/b) \text{ for all } n \ge 0\}$ across all integer bases $b \ge 3$. First, for every base $b \ge 3$ and every digit $0 \le a < b$, the exact strict coboundary bandwidth separating $\mathcal{C}_b(a)$ from zero equals $H = b - 1$: below degree $b - 1$, a $T_b$-invariant shifted $(b-1)$-point grid $\Gamma_a$ bracketing $(a/b, (a+1)/b)$ annihilates every mean-zero observable, whereas at degree $b - 1$ an explicit Fejér–cosine minorant folded by a degree $1$ coboundary achieves margin $\kappa_b > 0$. For the two edge digits $a \in \{0, b - 1\}$, an explicit degree $b - 2$ polynomial vanishes only on $\frac{1}{b-1}\mathbb{Z}$ and certifies weak superlogarithmic drift under $b$-adic Ridout escape, while for every digit $0 \le a < b$ an Ahlfors-regular nonatomic invariant measure of dimension $\log_b 2$ obeys all two-sided Ridout inequalities almost surely and blocks degree $b - 3$.

Second, on $\mathcal{C}_3(1)$, we determine exact ergodic optima for both two-saddle combinations $F_w(x) = (1-w)\cos(2\pi x) + w\cos(8\pi x)$ and the complete Gaussian series $f_q$ across the certified window $q \in [0.718, 0.724]$ (covering all $\lambda \in [0.03273, 0.03356]$ via $q = e^{-\pi^2\lambda}$, including $\lambda = 1/30$). The period $2$ and period $4$ orbits $\mathcal{O}_{02}$ and $\mathcal{O}_{0022}$ balance sharply for $F_w$ at threshold $1/6$ ($2/5$ raw, $7/5$ uncentered), certified by a degree $6$ coboundary factoring through $u^2(4u^2-2u-1)^2 A_{12}(u)$ with $A_{12}(u) \ge 593/320 > 0$ on $[-1/2, 1]$. For every fixed $q \in [0.718, 0.724]$, an explicit Hermite-cubic coboundary certifies $f_q(x) - B(q) + \Delta_3 H_q(x) \ge \frac{14}{100}(4u^2-2u-1)^2$, proving that $\mathcal{O}_{0022}$ uniquely minimizes $f_q$ on $\mathcal{C}_3(1)$ with value $B(q)$.

Third, we classify square-frequency kernels on $\mathcal{C}_3(1)$ across Wiener, $L^2(\mathbb{T})$, and $L^1(\mathbb{R})$ normalizations: under the same Wiener normalization as $F_{1/6}$, a certified three-saddle $\{1, 2, 5\}$ kernel reaches $179/1000 > 1/6$; the pure middle-thirds Cantor–Lebesgue measure yields the Fourier ceiling $|\widehat{\mu_{\mathrm{Cantor}}}(1)| \in (0.3713, 0.3717)$; $3^{2j}$-stacking drives the $L^2(\mathbb{T})$ signal-to-noise ratio to $\sqrt{J/13} \to \infty$ (crossing the unsigned $L^2$ threshold at $J \ge 14$); and squeezed compact tent kernels drive the $L^1(\mathbb{R})$ ratio to $2/(17\delta) \to \infty$. Across all bases $b \ge 3$, prime-grid negativity and an elementary Bertrand primorial cube bound prove that $(b, a) = (3, 1)$ is the unique pair admitting a positive single-frequency radian Gaussian threshold; we also prove an edge obstruction at bandwidth $b - 2$ when $b - 1$ is prime, a certified base $4$ bandwidth $2$ full-Gaussian lift ($\ge \frac{1}{5}\cdot 10^{-9}$ at $q = 1/10$) for interior digits $a \in \{1, 2\}$, and the universal all-base $1/(b-1)$ Wiener ceiling. Finally, we prove companion archimedean obstructions for $\pi$-free-summand radian Gauss sums via one-step $\Gamma_\theta$ horocycle collapse, self-contained smooth-chirp and phase-continuity counterexamples, and Breuer–Simon natural boundaries.

**2020 Mathematics Subject Classification.** Primary 37A30, 11K16; Secondary 11L05, 11J82, 42A05, 37D35.  
**Keywords.** Ergodic optimization, missing-digit Cantor sets, trigonometric coboundaries, radian Gauss sums, Chebyshev polynomials, Bernstein certificates, theta renormalization.

---

<a id="sec-1"></a>
## 1. Introduction

By Borel's normal number theorem [[3](#ref-borel1909)], Lebesgue-almost every real number visits every base $b$ digit with frequency $1/b$, and Weyl's equidistribution criterion [[37](#ref-weyl1916)] translates digit distribution into exponential sums along the expanding circle map $T_b(x) = bx \bmod 1$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. Yet deciding whether a single prescribed digit $a \in \{0, \dots, b-1\}$ recurs infinitely often in the base $b$ expansion of a constant such as $\pi$, or whether any irrational algebraic number lies in the middle-thirds Cantor set (Mahler [[28](#ref-mahler1984)]), lies beyond purely Diophantine bounds. Cassels [[12](#ref-cassels1959)] and Schmidt [[33](#ref-schmidt1960)] showed, in particular, that almost every point with respect to the standard middle-thirds Cantor measure is normal in base $2$, even though every point of its support has a ternary expansion using only $0$ and $2$ (see also Furstenberg [[20](#ref-furstenberg1967)] and Bugeaud [[11](#ref-bugeaud2012)]). Even the full two-sided Ridout inequalities for $\pi$ [[39](#ref-yu2026-ridout)] (building on $\mu(\pi) = 2$ [[30](#ref-openai2026)] and $\mu_b(\pi) = 1$ [[38](#ref-yu2026-baseb)]) remain compatible with extreme non-normality along changing-base Cantor barriers [[39](#ref-yu2026-ridout), Theorem 1.6]; moreover, Lemma [2.3](#lemma-2-3) below shows directly that every compactly supported Ahlfors-regular measure on $\mathbb{R}$ obeys all two-sided Ridout inequalities almost surely, supplying uncountably many transcendental two-sided Ridout witnesses inside every fixed-base missing-digit Cantor set.

This paper develops ergodic optimization on missing-digit Cantor subshifts around two concrete questions:

(i) *What minimal trigonometric degree detects an omitted base $b$ digit?*

(ii) *Which invariant orbit minimizes the square-frequency radian Gauss kernel on the middle-thirds Cantor set $\mathcal{C}_3(1)$, and how far can kernel optimization push across bases and norms?*

For an integer base $b \ge 3$ and digit $a \in \{0, \dots, b-1\}$, write $I_a := (a/b, (a+1)/b)$ for the open digit cylinder and

$$
\mathcal{C}_b(a) := \bigl\{x \in \mathbb{T} : \{b^n x\} \notin I_a \text{ for all } n \ge 0\bigr\}
$$

for the closed $T_b$-invariant missing-digit Cantor set. Writing $\Delta_b g(x) := g(bx) - g(x)$ for the coboundary of a bounded $1$-periodic transfer function $g : \mathbb{R} \to \mathbb{R}$, ergodic optimization seeks the minimizing invariant average

$$
C_b(F; a) := \inf_{\mu \in \mathcal{M}(T_b, \mathcal{C}_b(a))} \int_{\mathbb{T}} F(x)\, d\mu(x)
$$

of a mean-zero observable $F : \mathbb{T} \to \mathbb{R}$ over all $T_b$-invariant Borel probability measures supported on $\mathcal{C}_b(a)$. Whenever a coboundary certificate $F(x) + \Delta_b g(x) \ge \kappa - C_0 \mathbf{1}_{I_a}(x)$ holds with bounded $g$, $\kappa > 0$, and $C_0 > 0$, telescoping along $T_b^n x$ gives $\frac{1}{N}\sum_{n<N} F(T_b^n x) \ge \kappa - \frac{C_0}{N}\#\{n < N : T_b^n x \in I_a\} - O(N^{-1})$. Consequently, if $\limsup_{N\to\infty}\frac{1}{N}\sum_{n<N} F(T_b^n x) < \kappa$, then $I_a$ has strictly positive lower visit density at least $(\kappa - \limsup)/C_0 > 0$; likewise, $\liminf_{N\to\infty}\frac{1}{N}\sum_{n<N} F(T_b^n x) < \kappa$ forces positive upper visit density and hence infinitely many occurrences of digit $a$.

The first question has an immediate geometric obstruction. Put $m := b - 1$ and $L_a := \frac{a(b-2)}{m^2}$. The shifted $m$-point uniform grid $\Gamma_a := \{\{L_a + j/m\} : 0 \le j < m\}$ is preserved bijectively by $T_b$, brackets $I_a$ at left gap $\frac{a}{b m^2}$ and right gap $\frac{b-1-a}{b m^2}$ without entering $I_a$, and annihilates every harmonic $1 \le h \le b - 2$ by root-of-unity cancellation. No mean-zero polynomial of degree at most $b - 2$ can therefore achieve a positive strict threshold on $\mathcal{C}_b(a)$. Conversely, at degree $b - 1$, folding a degree $b$ Fejér–cosine minorant of $\mathbf{1}_{I_a}$ by a degree $1$ coboundary yields an explicit margin $\kappa_b > 0$.

<a id="theorem-1-1"></a>
> **Theorem 1.1 (Exact strict and weak coboundary bandwidths).** Fix an integer base $b \ge 3$ and a digit $a \in \{0, \dots, b-1\}$.
>
> 1. **Strict bandwidth $b - 1$ (all digits).** For every degree $H \le b - 2$, every mean-zero trigonometric polynomial $P$ of degree at most $H$, and every $1$-periodic function $g : \mathbb{R} \to \mathbb{R}$, there exists $x \in [0, 1) \setminus I_a$ such that
>   $$
>   P(x) + \Delta_b g(x) \le 0.
>   $$
>   Conversely, at degree $H = b - 1$ there exist an explicit mean-zero trigonometric polynomial $P$ of degree $b - 1$ and a degree $1$ transfer function $g$ whose coboundary $\Delta_b g$ satisfies
>   $$
>   P(x) + \Delta_b g(x) \ge \kappa_b - \mathbf{1}_{I_a}(x) \qquad \text{for all } x \in [0, 1),
>   $$
>   where
>   <a id="eq-1-1"></a>
>   $$
>   \kappa_b := \frac{\bigl(\cos\frac{\pi}{b+1} - \cos\frac{\pi}{b}\bigr)\sum_{j=1}^{b}\sin^2\frac{j\pi}{b+1}}{\bigl(1 - \cos\frac{\pi}{b}\bigr)\bigl(\sum_{j=1}^{b}\sin\frac{j\pi}{b+1}\bigr)^2} > 0. \tag{1.1}
>   $$
>
> 2. **Weak superlogarithmic bandwidth $b - 2$ (edge digits) and degree $b - 3$ obstruction (all digits).** For each edge digit $a \in \{0, b - 1\}$, writing $m := b - 1$, the explicit degree $b - 2$ mean-zero polynomial
>   $$
>   Q_b(x) := \left(\cos\frac{\pi}{m} - \cos 2\pi\!\left(x - 1 + \frac{1}{2m}\right)\right)\prod_{j=1}^{m-2}\left(1 - \cos 2\pi\!\left(x - \frac{j}{m}\right)\right)
>   $$
>   is nonnegative on $[0, (b-2)/(b-1)]$ and vanishes precisely on $\frac{1}{b-1}\mathbb{Z}$, certifying $\sum_{n < N} Q_b(T_b^n x) / \log N \to +\infty$ for every orbit eventually omitting digit $b - 1$ that obeys the $b$-adic Ridout escape bound [(2.3)](#eq-2-3) (and symmetrically for $a = 0$). Conversely, for every digit $0 \le a < b$, an explicit Ahlfors-regular $T_b$-invariant probability measure on $\mathcal{C}_b(a)$ of dimension $\log_b 2$ satisfies all two-sided Ridout inequalities almost surely and annihilates all harmonics $1 \le h \le b - 3$, blocking any degree $b - 3$ superlogarithmic certificate.

Our second question arises from $\pi$-free-summand radian Gauss sums

<a id="eq-1-2"></a>
$$
\Theta(M; \lambda) := \frac{e^{\mathrm{i}\pi/4}}{\sqrt{\pi M}} \sum_{m \in \mathbb{Z}} \exp\!\left(-\frac{\mathrm{i} m^2}{M} - \frac{\lambda m^2}{M^2}\right) \tag{1.2}
$$

at $M = 2 h b^n$ ($\lambda > 0$, $h \in \mathbb{Z}_{\ge 1}$). Poisson summation converts $\Theta(2h b^n; \lambda) - 1$, up to $O_{\lambda, h}(b^{-n})$, into the square-frequency theta series at $h b^n \pi$. Setting $q = q(\lambda) := e^{-\pi^2\lambda} \in (0, 1)$, its real part is

<a id="eq-1-3"></a>
$$
f_q(x) := 2\sum_{k=1}^{\infty} q^{k^2} \cos(2\pi k^2 x). \tag{1.3}
$$

More generally, for bandwidth $H \ge 1$ and complex weights $\mathbf{c} = (c_1, \dots, c_H) \in \mathbb{C}^H$, we write $e(t) := e^{2\pi\mathrm{i} t}$,

<a id="eq-1-4"></a>
$$
P_{\mathbf{c}}(x) := \sum_{h=1}^{H} \operatorname{Re}\bigl(c_h e(hx)\bigr), \qquad F_{q,\mathbf{c}}(x) := 2\sum_{k=1}^{\infty} q^{k^2} P_{\mathbf{c}}(k^2 x). \tag{1.4}
$$

On the middle-thirds Cantor set $\mathcal{C}_3(1)$, one-step avoidance of the open middle third $I_1 = (1/3, 2/3)$ is equivalent to $u := \cos(2\pi x) \in [-1/2, 1]$ (whereas full membership $x \in \mathcal{C}_3(1)$ requires $\cos(2\pi 3^n x) \ge -1/2$ for all $n \ge 0$; for instance, $x = 1/6$ obeys one-step avoidance $\cos(\pi/3) = 1/2 \ge -1/2$, while $3x = 1/2 \in I_1$). Two short periodic orbits in $\mathcal{C}_3(1)$ immediately control the square-frequency landscape: the period $2$ cycle $\mathcal{O}_{02} := \{1/4, 3/4\}$ (where $u = 0$) and the period $4$ cycle $\mathcal{O}_{0022} := \{1/10, 3/10, 9/10, 7/10\}$ (where $u$ takes the two roots $u_\pm = (1 \pm \sqrt{5})/4$ of $D(u) := 4u^2 - 2u - 1$). Already for the two-saddle family $F_w(x) := (1-w)\cos(2\pi x) + w\cos(8\pi x)$, direct evaluation gives $\operatorname{Avg}_{\mathcal{O}_{02}} F_w = w$ and $\operatorname{Avg}_{\mathcal{O}_{0022}} F_w = (1 - 2w)/4$, which intersect cleanly at $(w, \kappa) = (1/6, 1/6)$—explaining the sharp two-saddle optimum before any coboundary polynomial is introduced. For the full series $f_q$, averaging $\cos(2\pi k^2 x)$ along $\mathcal{O}_{0022}$ produces the Ramanujan-type function

<a id="eq-1-5"></a>
$$
c_k := \begin{cases} (-1)^k, & 5 \mid k, \\ -(-1)^k/4, & 5 \nmid k, \end{cases}
\qquad B(q) := 2\sum_{k=1}^{\infty} c_k q^{k^2} \qquad (q \in [0, 1)). \tag{1.5}
$$

Our second main theorem certifies global optimality on $\mathcal{C}_3(1)$ both for $F_{1/6}$ (across three equivalent normalizations) and for $f_q$ at every fixed $q \in [0.718, 0.724]$.

<a id="theorem-1-2"></a>
> **Theorem 1.2 (Sharp two-saddle and fixed-*q* Gaussian optima on $\mathcal{C}_3(1)$).** Set $u = \cos(2\pi x)$ and $D(u) = 4u^2 - 2u - 1$.
>
> 1. **Two-saddle optimum.** For every $w \in \mathbb{R}$,
>   $$
>   \min\!\left(\operatorname{Avg}_{\mathcal{O}_{02}} F_w,\; \operatorname{Avg}_{\mathcal{O}_{0022}} F_w\right) = \min\!\left(w,\; \frac{1-2w}{4}\right) \le \frac{1}{6},
>   $$
>   with equality at $w = 1/6$. With the explicit degree $6$ transfer function
>   $$
>   h(u) := \frac{5}{4}u + \frac{21}{4}u^2 + \frac{61}{20}u^3 - \frac{57}{5}u^4 - 14 u^5 + 21 u^6,
>   $$
>   every $x \in \mathbb{R}$ with $\cos(2\pi x) \ge -1/2$ satisfies
>   $$
>   F_{1/6}(x) + \frac{1}{6}\bigl(h(\cos 6\pi x) - h(\cos 2\pi x)\bigr) \ge \frac{1}{6},
>   $$
>   via the exact factorization $5u + T_4(u) - 1 + h(T_3(u)) - h(u) = u^2 D(u)^2 A_{12}(u)$ with $A_{12}(u) \ge 593/320 > 0$ on $[-1/2, 1]$. Equivalently, the centered raw kernel $f_{\mathrm{raw}} := \frac{12}{5} F_{1/6}$ attains sharp threshold $2/5$, and the uncentered sum $\Theta_\phi := 1 + f_{\mathrm{raw}}$ attains sharp threshold $7/5$.
>
> 2. **Fixed-*q* Gaussian optimum on $[0.718, 0.724]$.** For every fixed $q \in [0.718, 0.724]$—in particular for every $\lambda \in [0.03273, 0.03356]$ via $q = e^{-\pi^2\lambda}$, including the rational parameter $\lambda = 1/30$ where $B(e^{-\pi^2/30}) = 0.2484755294\ldots$—there exists an explicit convergent transfer function $H_q(u) = D(u)^2 P_0(u) + 2\sum_{k=1}^{\infty} q^{k^2} J_k(u)$ such that
>   <a id="eq-1-6"></a>
>   $$
>   f_q(x) - B(q) + H_q(\cos 6\pi x) - H_q(\cos 2\pi x) \ge \frac{14}{100}\, D(\cos 2\pi x)^2 \tag{1.6}
>   $$
>   for every $x \in \mathbb{R}$ with $\cos(2\pi x) \ge -1/2$. Consequently, for each such $q$, the uniform measure on $\mathcal{O}_{0022}$ is the unique minimizing $T_3$-invariant probability measure of $f_q$ on $\mathcal{C}_3(1)$ with exact minimum $B(q)$, and every length $N$ ternary orbit segment avoiding digit $1$ obeys
>   $$
>   \sum_{n=0}^{N-1} f_q(3^n x) + H_q(\cos 2\pi 3^N x) - H_q(\cos 2\pi x) \ge N B(q) + \frac{14}{100}\sum_{n=0}^{N-1} D(\cos 2\pi 3^n x)^2.
>   $$

Notice that Theorem [1.2](#theorem-1-2)(2) solves the fixed-*q* ergodic optimization problem across the certified window $[0.718, 0.724]$, which numerically encloses the stationary value $q_* \approx 0.72112989$ ($B(q_*) \approx 0.24847701$) of $B(q)$; maximizing $C_3(f_q; 1)$ globally over all $q \in (0, 1)$ is a separate parameter-optimization question and is recorded here only as a numerical observation (see Section [3.3](#sec-3-3)).

To test how far more general even square-frequency observables $2\sum_{k \in S} a_k \cos(2\pi k^2 x)$ can beat $1/6$, we compare three natural normalizations on $\mathcal{C}_3(1)$: the Wiener-algebra ($\ell^1$) norm $2\sum_{k \in S}|a_k|$ (shared by $F_{1/6}$, the three-saddle family, and $f_q$), the $L^2(\mathbb{T})$ norm, and the compact spatial kernel $L^1(\mathbb{R})$ norm. Let $\mu_{\mathrm{Cantor}}$ denote the symmetric Bernoulli Cantor–Lebesgue measure on $\mathcal{C}_3(1)$, whose Fourier–Stieltjes modulus is $|\widehat{\mu_{\mathrm{Cantor}}}(N)| = \prod_{j=1}^{\infty} |\cos(2\pi N / 3^j)|$ [[26](#ref-kershner1936), [32](#ref-salem1943)].

<a id="theorem-1-3"></a>
> **Theorem 1.3 (Kernel optimization across Wiener, $L^2(\mathbb{T})$, and $L^1(\mathbb{R})$ normalizations on $\mathcal{C}_3(1)$).** 1. **Middle-thirds Cantor–Lebesgue Wiener bound.** The Fourier–Stieltjes modulus of $\mu_{\mathrm{Cantor}}$ obeys
>   $$
>   0.3713 < |\widehat{\mu_{\mathrm{Cantor}}}(1)| < 0.3717 \quad \text{and} \quad \sup_{k \ge 1} |\widehat{\mu_{\mathrm{Cantor}}}(k^2)| = |\widehat{\mu_{\mathrm{Cantor}}}(1)|.
>   $$
>   For every finite set $S \subset \mathbb{Z}_{\ge 1}$, weights $a_k \in \mathbb{R}$, $1$-periodic function $h$, and constant $C \in \mathbb{R}$, if $2\sum_{k \in S} a_k \cos(2\pi k^2 x) + \Delta_3 h(x) \ge C$ whenever $\cos(2\pi x) \ge -1/2$, then
>   $$
>   C \le |\widehat{\mu_{\mathrm{Cantor}}}(1)| \cdot \left(2\sum_{k \in S} |a_k|\right),
>   $$
>   and if $\sum_{k \in S} |a_k| > 0$, then strictly $C < 0.3717 \cdot (2\sum_{k \in S} |a_k|)$.
>
> 2. **Three-saddle improvement over $1/6$ under Wiener normalization.** The Wiener-normalized three-saddle observable
>   $$
>   F_{\{1,2,5\}}(x) := \frac{77}{100}\cos(2\pi x) + \frac{19}{100}\cos(8\pi x) - \frac{4}{100}\cos(50\pi x)
>   $$
>   admits an explicit degree $10$ Chebyshev transfer function $h_3(u) = \frac{1}{1000}\sum_{j=1}^{10} c_j T_j(u)$ certifying
>   $$
>   F_{\{1,2,5\}}(x) + h_3(\cos 6\pi x) - h_3(\cos 2\pi x) \ge \frac{179}{1000} > \frac{178}{1000} > \frac{1}{6}
>   $$
>   for every $x \in \mathbb{R}$ with $\cos(2\pi x) \ge -1/2$.
>
> 3. **Unbounded $L^2(\mathbb{T})$ signal-to-noise ratio.** Stacking $J \ge 1$ disjoint dilates via $f_J(x) := \sum_{j=0}^{J-1} f_{\mathrm{raw}}(3^{2j} x)$ yields $f_J(x) + \Delta_3 H_J(x) \ge \frac{2}{5} J$ on $\mathcal{C}_3(1)$ while $\|f_J\|_{L^2(\mathbb{T})}^2 = \frac{52}{25} J$, giving exact signal-to-noise ratio
>   $$
>   \frac{\frac{2}{5} J}{\|f_J\|_{L^2(\mathbb{T})}} = \sqrt{\frac{J}{13}} \longrightarrow +\infty \qquad (J \to \infty).
>   $$
>   In particular, $\|f_J\|_{L^2(\mathbb{T})}^2 < (\frac{2}{5} J)^2$ for every $J \ge 14$, giving an unsigned $L^2$ criterion for ternary digit $1$ recurrence.
>
> 4. **Unbounded $L^1(\mathbb{R})$ ratio.** For every $0 < \delta < 1$, the compactly supported even tent kernel $\phi_\delta(t) := \Lambda(t/\delta) + \Lambda((t-\pi)/\delta) + \Lambda((t+\pi)/\delta) + \frac{1}{5}\Lambda((t-2\pi)/\delta) + \frac{1}{5}\Lambda((t+2\pi)/\delta)$ ($\Lambda(s) = \max(0, 1 - |s|)$) preserves the exact saddle values $\phi_\delta(0) = \phi_\delta(\pi) = 1$, $\phi_\delta(2\pi) = 1/5$, and $\phi_\delta(k\pi) = 0$ ($k \ge 3$) while $\|\phi_\delta\|_{L^1(\mathbb{R})} = \frac{17}{5}\delta$, so $(2/5)/\|\phi_\delta\|_{L^1(\mathbb{R})} = 2/(17\delta) \to +\infty$ as $\delta \downarrow 0$.

Extending radian-Gaussian optimization from base $3$ to arbitrary bases $b \ge 4$ reveals a sharp rigidity law: the single-frequency radian Gaussian $f_q$ achieves a positive Cantor threshold exclusively at $(b, a) = (3, 1)$. For multi-frequency observables $F_{q,\mathbf{c}}$ of bandwidth $H = b - 2$, edge digits with $b - 1$ prime remain obstructed at $\le 0$, whereas for base $4$ interior digits $a \in \{1, 2\}$ the quadratic harmonic $k = 3$ lifts the weak zero grid $\Gamma_a$ strictly above zero.

<a id="theorem-1-4"></a>
> **Theorem 1.4 (All-base uniqueness, edge obstructions, base $4$ lift, and universal ceiling).** Let $b \ge 3$ be an integer base and $0 \le a < b$.
>
> 1. **All-base uniqueness of $(3, 1)$ for $h = 1$ radian Gaussians.** Whenever $(b, a) \ne (3, 1)$, for every $q \in (0, 1)$, every $1$-periodic $g$, and every $C \in \mathbb{R}$, if $f_q(x) + \Delta_b g(x) \ge C$ on $\mathcal{C}_b(a)$, then $C < 0$.
>
> 2. **Edge-digit obstruction for prime $b - 1$.** Whenever $p := b - 1$ is prime, every $\mathbf{c} \in \mathbb{C}^{b-2}$ and $q \in (0, 1)$ satisfy
>   $$
>   \min\!\left(F_{q,\mathbf{c}}(0),\; \frac{1}{p-1}\sum_{j=1}^{p-1} F_{q,\mathbf{c}}\!\left(\frac{j}{p}\right)\right) \le 0.
>   $$
>   Consequently, no bandwidth $b - 2$ radian Gaussian achieves a positive threshold on $\mathcal{C}_b(0)$ or $\mathcal{C}_b(b - 1)$ when $b - 1$ is prime.
>
> 3. **Certified base $4$ bandwidth $2$ full-Gaussian lift.** For each interior base $4$ digit $a \in \{1, 2\}$, at bandwidth $H = 2 = b - 2$ and $q = 1/10$, there exist explicit weights $\mathbf{w}_a \in \mathbb{C}^2$ and an explicit $1$-periodic transfer function $G_{4,a}$ such that
>   $$
>   F_{1/10,\mathbf{w}_a}(x) + G_{4,a}(4x) - G_{4,a}(x) \ge \frac{1}{5}\cdot 10^{-9} > 0 \qquad \text{for all } x \in \mathcal{C}_4(a).
>   $$
>
> 4. **Universal all-base Wiener ceiling.** For every finite set $S \subset \mathbb{Z}_{\ge 1}$, complex weights $c_h \in \mathbb{C}$, $1$-periodic $g$, and $C \in \mathbb{R}$, if $\sum_{h \in S}\operatorname{Re}(c_h e(hx)) + \Delta_b g(x) \ge C$ on $\mathcal{C}_b(a)$, then
>   $$
>   C \le \frac{1}{b-1}\sum_{h \in S} |c_h|.
>   $$

Finally, to delineate the scope of archimedean exponential-sum methods applied directly to $\Theta(2\cdot 3^n; \lambda)$ without arithmetic input specific to $\pi$, we establish three companion analytic obstructions. All three are proved completely on paper in Section [6](#sec-6), with part (2) deduced directly from Lemma [2.3](#lemma-2-3) on affine copies of $\mu_{\mathrm{Cantor}}$.

<a id="theorem-1-5"></a>
> **Theorem 1.5 (Archimedean theta-renormalization and natural-boundary obstructions).** Let $\Theta(M; \lambda)$ be the radian Gauss sum [(1.2)](#eq-1-2), set $M_n := 2\cdot 3^n$, and write $\tau_n(\lambda) := -\frac{1}{2\pi\cdot 3^n} + \frac{\mathrm{i}\lambda}{4\pi\cdot 9^n} \in \mathbb{H}$.
>
> 1. **One-step $\Gamma_\theta$ horocycle collapse.** With $k_n := \lfloor 3^n\pi + \frac{1}{2}\rfloor$ and $\gamma_n := T^{-2k_n} S \in \Gamma_\theta = \langle S, T^2\rangle$, the modular image $\tilde{\tau}_n(\lambda) = \gamma_n \cdot \tau_n(\lambda)$ lands on the fixed-height horocycle $H_{\pi\lambda} = \{2x + \mathrm{i}\pi\lambda\}$ up to $O_\lambda(3^{-n})$, with exact identity $\Theta(2\cdot 3^n; \lambda) = (1 - \frac{\mathrm{i}\lambda}{2\cdot 3^n})^{-1/2}\theta_3(0; \tilde{\tau}_n(\lambda))$. Reducing any centered point $u + \mathrm{i} y$ ($|u| \le 1$, $y > 0$) into the standard fundamental domain $\mathcal{F}_\theta$ via $\Gamma_\theta$-steps $T^{-2m}S$ requires at most $\lfloor 1/(2y)\rfloor + 1$ steps; at $\lambda = 1/30$, after centering the post-collapse image modulo $2$ into $|\operatorname{Re}\tau| \le 1$, at most $5$ subsequent steps ever occur for all $n \ge 1$.
>
> 2. **Smooth-chirp transport and real phase-continuity obstruction.** For any $x \in \mathbb{R}$, complexifying $\lambda \mapsto \lambda - \mathrm{i}\delta_n(x)$ with $|\delta_n(x)| \le 1/\pi$ transports $\Theta(2\cdot 3^n; \lambda - \mathrm{i}\delta_n(x))$ onto $\sum_{k \in \mathbb{Z}} e^{-\pi^2\lambda k^2} e(k^2\cdot 3^n x) + O_\lambda(3^{-n})$ at fixed integers $M_n$. Even with a constant kernel and real phase scaling $\alpha > 0$, every open neighborhood $(1-\varepsilon, 1+\varepsilon)$ of $\alpha = 1$ contains uncountably many parameters $\alpha = \pi/x$ ($x$ transcendental, satisfying all two-sided Ridout inequalities and eventually omitting ternary digit $1$) whose Cesàro averages satisfy $\liminf_{N\to\infty}\operatorname{Re}(\frac{1}{N}\sum_{n<N}\Theta^{(\alpha)}(2\cdot 3^n; \lambda) - 1) \ge B(e^{-\pi^2\lambda})$ for all $\lambda \in [0.03273, 0.03356]$. Hence no $\alpha$-uniform archimedean bound (including Weyl differencing, van der Corput, exponent pairs, and Bourgain–Demeter $\ell^2$-decoupling [[4](#ref-bourgain-demeter2015)]) can cross $B(e^{-\pi^2\lambda})$.
>
> 3. **Strong natural boundary.** At $\lambda = 1/10$, for every integer base $b \ge 2$ and every integer $h \in \mathbb{Z}_{\ge 1}$ (more generally every real $h > 0$ with $h\pi \notin \mathbb{Q}$), both generating series $\sum_{n \ge 0}(\Theta(2h b^n; 1/10) - 1) z^n$ and $\sum_{n \ge 0}\operatorname{Re}(\Theta(2h b^n; 1/10) - 1) z^n$ have the unit circle $|z| = 1$ as a strong natural boundary.

To keep the exposition clear for a broad mathematical audience, the main text presents the conceptual proofs and exact factorizations, while Appendix [A](#sec-A) collects the complete reproducible integer polynomial coefficients and Bernstein panel tables.

<a id="sec-1-1"></a>
### 1.1. Background and related work

Ergodic optimization of smooth and trigonometric potentials under expanding circle maps was founded by Yuan and Hunt [[40](#ref-yuan-hunt1999)] and Bousch [[5](#ref-bousch2000), [6](#ref-bousch2001), [7](#ref-bousch2008)], who introduced the sub-action (coboundary) method to prove Sturmian and periodic-orbit optimality. Bousch and Jenkinson [[8](#ref-bousch-jenkinson2002)] characterized cohomology classes of dynamically nonnegative $C^k$ functions; Garibaldi, Lopes, and Thieullen [[21](#ref-garibaldi-lopes-thieullen2009)] developed calibrated and separating sub-actions on subshifts of finite type; Contreras [[14](#ref-contreras2016)] proved generic periodic-orbit optimality for Lipschitz potentials; and comprehensive syntheses appear in Jenkinson [[24](#ref-jenkinson2006), [25](#ref-jenkinson2019)] and Bochi [[2](#ref-bochi2019)], alongside equilibrium-state counting in [[10](#ref-broise-alamichel-parkkonen-paulin2019)]. The present paper adapts the sub-action method from the full circle to missing-digit Cantor subshifts $\mathcal{C}_b(a)$, where explicit polynomial and Hermite-cubic coboundaries yield sharp rational thresholds and unique minimizing cycles.

On the Fourier-analytic side, our strict bandwidth minorants build on Fejér's nonnegative trigonometric polynomials [[17](#ref-fejer1904), [18](#ref-fejer1916)] and stand alongside the Beurling–Selberg extremal theory surveyed by Vaaler [[36](#ref-vaaler1985)], while polynomial positivity on $[-1/2, 1]$ is certified through the classical Bernstein basis [[1](#ref-bernstein1912), [15](#ref-farouki2012)] and Stone–Weierstrass density [[34](#ref-stone1948-I), [35](#ref-stone1948-II)]. Fourier–Stieltjes transforms of missing-digit Cantor–Lebesgue measures go back to Kershner [[26](#ref-kershner1936)] and Salem [[32](#ref-salem1943)] (surveyed as non-Rajchman measures by Lyons [[27](#ref-lyons1995)]), and Fourier $L^1$/$L^\infty$ methods on restricted-digit integers were revolutionized by Maynard [[29](#ref-maynard2019)] in an averaged-over-integers regime. Our all-base uniqueness theorem relies on elementary prime distribution [[31](#ref-rosser-schoenfeld1962)] via Bertrand's postulate.

Finally, quadratic Weyl sums and theta renormalization trace back to Hardy and Littlewood [[22](#ref-hardy-littlewood1914-I), [23](#ref-hardy-littlewood1914-II)], Fiedler, Jurkat, and Körner [[19](#ref-fiedler-jurkat-korner1977)], Fedotov and Klopp [[16](#ref-fedotov-klopp2012)], and the automorphic limit theory of Cellarosi and Marklof [[13](#ref-cellarosi-marklof2016)], complemented by parabolic $\ell^2$-decoupling [[4](#ref-bourgain-demeter2015)] and Breuer–Simon right-limit natural-boundary theory [[9](#ref-breuer-simon2011)]. Theorem [1.5](#theorem-1-5) clarifies why the fixed-height horocycle $H_{\pi\lambda}$ separates radian Gauss sums at $M_n = 2\cdot 3^n$ from vanishing-height theta renormalization.

<a id="tab-1"></a>

**Table 1.** Summary of main thresholds, bandwidths, and obstructions proved in this paper.

| Result | Setting | Exact Threshold / Law | Section |
| --- | --- | --- | --- |
| Theorem [1.1](#theorem-1-1)(1) | All $b \ge 3$, all $a$ | Strict coboundary bandwidth $H = b - 1$ ($\kappa_b > 0$) | Section [2](#sec-2) |
| Theorem [1.1](#theorem-1-1)(2) | All $b \ge 3$ | Weak $H = b - 2$ (edges); $H \le b - 3$ blocked (all $a$) | Section [2](#sec-2) |
| Theorem [1.2](#theorem-1-2)(1) | $\mathcal{C}_3(1)$, $\{1, 2\}$ | Sharp $1/6$ norm., $2/5$ raw, $7/5$ uncentered | Section [3](#sec-3) |
| Theorem [1.2](#theorem-1-2)(2) | $\mathcal{C}_3(1)$, $q \in [0.718, 0.724]$ | Fixed-*q* unique minimum $B(q)$ on $\mathcal{O}_{0022}$ ($\ge 0.14 D^2$) | Section [3](#sec-3) |
| Theorem [1.3](#theorem-1-3) | $\mathcal{C}_3(1)$, Wiener/$L^2$/$L^1$ | Cantor $< 0.3717$; $\{1,2,5\} \ge 0.179$; $L^2 = \sqrt{J/13}$; $L^1 = \frac{2}{17\delta}$ | Section [4](#sec-4) |
| Theorem [1.4](#theorem-1-4)(1)–(3) | All $b \ge 3$ Gauss | Unique $(3,1)$ at $h=1$; prime $b-1$ edge $\le 0$; $b=4$ lift $\ge 2\cdot 10^{-10}$ | Section [5](#sec-5) |
| Theorem [1.4](#theorem-1-4)(4) | All $b \ge 3$, all $a$ | Universal Wiener-algebra ceiling $1/(b-1)$ | Section [5](#sec-5) |
| Theorem [1.5](#theorem-1-5) | $\Theta(2\cdot 3^n; \lambda)$ | $\Gamma_\theta$ collapse ($\le 5$ steps at $\frac{1}{30}$); chirp barrier; natural boundary | Section [6](#sec-6) |

<a id="sec-1-2"></a>
### 1.2. AI Disclosure

The author discloses that artificial intelligence systems assisted in developing the companion formalization and preparing this manuscript. Specifically, Google Gemini (Neon) and OpenAI's GPT-6.2 Astra assisted in deriving the coboundary and Bernstein certificates, checking the prime-grid and archimedean obstruction arguments, drafting the Lean 4.36.0 proofs, and preparing and cross-checking the LaTeX exposition and bibliography. Yin-Kai Yu formulated the research problem, directed the automated verification workflow, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work; the formal verification boundary across the $72$ Lean 4.36.0 endpoints is detailed in the Verification Alignment remark at the end of Section [6](#sec-6).

<a id="sec-2"></a>
## 2. Exact Strict and Weak Coboundary Bandwidths

This section proves Theorem [1.1](#theorem-1-1). Throughout, fix an integer base $b \ge 3$, a digit $a \in \{0, \dots, b-1\}$, and the open digit cylinder $I_a = (a/b, (a+1)/b) \subset [0, 1)$. A real mean-zero trigonometric polynomial of degree $H \ge 1$ has the form

$$
P(x) = \sum_{h=1}^{H} \bigl(c_h \cos(2\pi h x) + s_h \sin(2\pi h x)\bigr) \qquad (c_h, s_h \in \mathbb{R}).
$$

<a id="sec-2-1"></a>
### 2.1. Telescoping, digit-count dichotomy, and degree reduction

We start with two elementary identities that translate pointwise coboundary bounds on $[0, 1) \setminus I_a$ into Birkhoff digit-count inequalities and drop the top harmonic $h = b$ to $h = 1$.

<a id="lemma-2-1"></a>
> **Lemma 2.1 (Telescoping and digit-count dichotomy).** Let $P, g : \mathbb{R} \to \mathbb{R}$ and $b \in \mathbb{N}$. For every $x \in \mathbb{R}$ and $N \in \mathbb{N}$,
>
> $$
> \sum_{n=0}^{N-1}\bigl(P(b^n x) + g(b^{n+1} x) - g(b^n x)\bigr) = \sum_{n=0}^{N-1} P(b^n x) + g(b^N x) - g(x).
> $$
>
> Consequently, if $|g(t)| \le M$ for all $t \in \mathbb{R}$ and there exist $\kappa, C_0 \in \mathbb{R}$ and a predicate $\mathrm{bad}(n)$ such that $P(b^n x) + g(b^{n+1} x) - g(b^n x) \ge \kappa - C_0 \mathbf{1}_{\mathrm{bad}(n)}$ for all $0 \le n < N$, then
>
> $$
> \sum_{n=0}^{N-1} P(b^n x) \ge \kappa N - C_0 \cdot \#\{0 \le n < N : \mathrm{bad}(n)\} - 2M.
> $$

*Proof.* The first identity follows by induction on $N$, canceling adjacent terms $g(b^{n+1} x)$. Summing the pointwise hypothesis over $0 \le n < N$ and substituting $|g(b^N x) - g(x)| \le 2M$ yields the second inequality immediately. $\square$

<a id="lemma-2-2"></a>
> **Lemma 2.2 (Degree-reduction coboundary).** Let $b \ge 2$ and let $P(x) = \sum_{h=1}^{b}(c_h \cos(2\pi hx) + s_h \sin(2\pi hx))$ be a mean-zero trigonometric polynomial of degree $b$. Define the degree $1$ transfer function $g(x) := c_b \cos(2\pi x) + s_b \sin(2\pi x)$ and the degree $b - 1$ polynomial $P'(x) := P(x) - g(bx) + g(x)$. Then $P'$ has mean zero, degree at most $b - 1$, and satisfies $P'(x) + \Delta_b g(x) = P(x)$ identically.

*Proof.* By definition $g(bx) = c_b \cos(2\pi bx) + s_b \sin(2\pi bx)$, which cancels the $h = b$ harmonic of $P$ and adds $(c_b, s_b)$ into the $h = 1$ harmonic. Thus $P'$ has harmonics only in $\{1, \dots, b-1\}$ and obeys $P' + \Delta_b g = P$. $\square$

<a id="sec-2-2"></a>
### 2.2. Strict coboundary bandwidth $b - 1$

Why can no degree $H \le b - 2$ polynomial admit a strictly positive coboundary on $[0, 1) \setminus I_a$? The obstruction is a rigid geometric configuration: a shifted uniform $(b-1)$-point grid $\Gamma_a$ that is simultaneously $T_b$-invariant and disjoint from $I_a$.

<a id="fig-1"></a>

<p align="center">
  <img src="figures/cantor-coboundary-threshold.svg" alt="Figure 1: Shifted grid Gamma_1 and strict versus edge weak coboundary bandwidths" width="760">
</p>

**Figure 1.** Left: in base $b = 4$ with forbidden digit $a = 1$, the shifted $T_4$-invariant grid $\Gamma_1 = \{2/9, 5/9, 8/9\}$ brackets $I_1 = (1/4, 1/2)$ with gaps $1/36$ and $1/18$, blocking every degree $H \le 2$ strict coboundary. Right: exact strict bandwidth $H = b - 1$ (all digits), edge-digit weak superlogarithmic construction at $H = b - 2$, the Ahlfors-regular $\log_b 2$ obstruction for $H \le b - 3$ (all digits), and the base $4$ interior-digit bandwidth $2$ radian-Gaussian lift at $k = 3$.

*Proof of Theorem [1.1](#theorem-1-1)(1).* **Lower bound ($H \le b - 2$).** Put $m := b - 1 \ge 2$ and $L_a := \frac{a(b-2)}{m^2} \in [0, 1)$, and consider the $m$-point shifted grid

$$
\Gamma_a := \left\{x_j := \left\{L_a + \frac{j}{m}\right\} : 0 \le j < m\right\} \subset [0, 1).
$$

First, $\Gamma_a$ is $T_b$-invariant: since $b = m + 1$ and $m^2 L_a = a(b-2) \in \mathbb{Z}$,

$$
b\left(L_a + \frac{j}{m}\right) = L_a + \frac{m^2 L_a + b j}{m} = L_a + \frac{a(b-2) + j}{m} + j,
$$

so $T_b$ shifts the residue class of $j \pmod m$ by $a(b-2)$ and permutes $\Gamma_a$ bijectively. Second, $\Gamma_a \cap I_a = \emptyset$: rewriting $L_a = \frac{a}{b} - \frac{a}{b m^2}$, we find for $j = 0$ that $L_a \le \frac{a}{b}$ (at exact gap $\frac{a}{b(b-1)^2}$ to the left of $I_a$) while for $j = 1$ we have

$$
L_a + \frac{1}{m} = \frac{a+1}{b} + \frac{b - 1 - a}{b m^2} \ge \frac{a+1}{b}
$$

(at exact gap $\frac{b - 1 - a}{b(b-1)^2}$ to the right of $I_a$). Because successive points of $\Gamma_a$ are spaced by $1/m > 1/b$ and $0 \le L_a < L_a + 1/m \le 1$, no point of $\Gamma_a$ lies in the open interval $I_a = (a/b, (a+1)/b)$. Third, averaging $P(x) + \Delta_b g(x)$ over $\Gamma_a$ gives

$$
\frac{1}{m}\sum_{j=0}^{m-1} \bigl(P(x_j) + g(b x_j) - g(x_j)\bigr) = \frac{1}{m}\sum_{j=0}^{m-1} P(x_j) = 0,
$$

because $T_b$ permutes $\Gamma_a$ (canceling $\Delta_b g$) and for every $1 \le h \le H \le m - 1$ the geometric sum $\sum_{j=0}^{m-1} e(h j / m) = 0$. Therefore at least one point $x \in \Gamma_a \subset [0, 1) \setminus I_a$ satisfies $P(x) + \Delta_b g(x) \le 0$.

**Upper bound ($H = b - 1$).** Set $c_a := (a + 1/2)/b$ and $s_j := \sin\bigl(\frac{j\pi}{b+1}\bigr) > 0$ for $1 \le j \le b$, and define the degree $b$ Fejér–cosine polynomial [[17](#ref-fejer1904), [18](#ref-fejer1916)]

<a id="eq-2-1"></a>
$$
A_{b,a}(x) := \frac{\bigl(\cos 2\pi(x - c_a) - \cos(\pi/b)\bigr)\,\left|\sum_{j=1}^{b} s_j e\bigl((j-1)(x - c_a)\bigr)\right|^2}{\bigl(1 - \cos(\pi/b)\bigr)\left(\sum_{j=1}^{b} s_j\right)^2}. \tag{2.1}
$$

On $[0, 1) \setminus I_a$, the shifted angle $2\pi(x - c_a)$ stays at distance at least $\pi/b$ from $2\pi\mathbb{Z}$, so $\cos 2\pi(x - c_a) \le \cos(\pi/b)$ and therefore $A_{b,a}(x) \le 0$. On $I_a$, $\cos 2\pi(x - c_a) - \cos(\pi/b) \le 1 - \cos(\pi/b)$ and by the triangle inequality $|\sum_{j=1}^{b} s_j e((j-1)(x-c_a))|^2 \le (\sum_{j=1}^{b} s_j)^2$, so $A_{b,a}(x) \le 1$. Thus $A_{b,a}(x) \le \mathbf{1}_{I_a}(x)$ for all $x \in [0, 1)$.

To evaluate the mean $\int_0^1 A_{b,a}(x)\,dx$, expand the squared modulus into harmonics $e(r(x-c_a))$ ($|r| \le b-1$). Only the constant term ($r = 0$, contributing $-\cos(\pi/b)\sum_{j=1}^{b} s_j^2$) and the $r = \pm 1$ terms (contributing $\frac{1}{2}\cdot 2\sum_{j=1}^{b-1} s_j s_{j+1}$) survive integration against $\cos 2\pi(x-c_a) - \cos(\pi/b)$. Because $(s_1, \dots, s_b)$ is the Perron eigenvector of the $b \times b$ path adjacency matrix with eigenvalue $2\cos\frac{\pi}{b+1}$, we have the exact trigonometric identity

$$
\sum_{j=1}^{b-1} s_j s_{j+1} = \cos\!\left(\frac{\pi}{b+1}\right)\sum_{j=1}^{b} s_j^2.
$$

Hence $\int_0^1 A_{b,a}(x)\,dx = \kappa_b$, where $\kappa_b > 0$ is given by [(1.1)](#eq-1-1) because $\frac{\pi}{b+1} < \frac{\pi}{b} \le \frac{\pi}{3}$ implies $\cos\frac{\pi}{b+1} > \cos\frac{\pi}{b}$. Setting $V(x) := \kappa_b - A_{b,a}(x)$ gives a mean-zero degree $b$ trigonometric polynomial with $V(x) \ge \kappa_b - \mathbf{1}_{I_a}(x)$ on $[0, 1)$. Applying Lemma [2.2](#lemma-2-2) to $V$ yields a mean-zero degree $b - 1$ polynomial $P$ and degree $1$ transfer function $g$ satisfying $P(x) + \Delta_b g(x) \ge \kappa_b - \mathbf{1}_{I_a}(x)$ on $[0, 1)$. $\square$

Numerically, $\kappa_3 = 0.14213562\ldots$, $\kappa_4 = 0.09183336\ldots$, $\kappa_5 = 0.06429399\ldots$, $\kappa_{10} = 0.01959813\ldots$, and $\kappa_{16} = 0.00831027\ldots$, with asymptotic behavior $\kappa_b = \frac{\pi^2}{4b^2}(1 + O(b^{-1}))$. In Section [5](#sec-5), we also use the exact root-of-unity cancellation for a single omitted digit: for every $b \ge 3$, $0 \le a < b$, and $m \in \mathbb{N}$ with $b \nmid m$, $\sum_{d=0}^{b-1} e(md/b) = 0$ immediately gives

<a id="eq-2-2"></a>
$$
\left|\frac{1}{b-1}\sum_{\substack{0 \le d < b \\ d \ne a}} e\!\left(\frac{md}{b}\right)\right| = \left|\frac{-e(ma/b)}{b-1}\right| = \frac{1}{b-1}. \tag{2.2}
$$

<a id="sec-2-3"></a>
### 2.3. Edge weak bandwidth $b - 2$ and Ahlfors-regular two-sided Ridout obstruction

Lowering the goal from linear drift ($\kappa N$) to superlogarithmic drift ($\omega(\log N)$) along orbits obeying the $b$-adic Ridout escape bound

<a id="eq-2-3"></a>
$$
\forall d \in \mathbb{Z}_{\ge 1},\;\forall \varepsilon > 0,\qquad \|d b^n x\| > b^{-\varepsilon n} \quad \text{for all sufficiently large } n \tag{2.3}
$$

(where $\|t\| := \operatorname{dist}(t, \mathbb{Z})$, valid for all real algebraic irrationals by Ridout and for $\pi$ under [[38](#ref-yu2026-baseb), [39](#ref-yu2026-ridout)]) allows zeros on the periodic grid $\Gamma_a$ without losing positive divergence. For any finite set of primes $P$ and positive integer $n$, let $s_P(n) := \prod_{p \in P} p^{v_p(n)}$ denote the $P$-smooth part of $n$. We say that $x \in \mathbb{R}$ obeys *all two-sided Ridout inequalities* if for every pair of finite prime sets $P, D$ and every $\varepsilon > 0$, there exists $Q(x, P, D, \varepsilon) \ge 1$ such that

<a id="eq-2-4"></a>
$$
\left|x - \frac{u}{v}\right| > \frac{s_P(|u|)\, s_D(v)}{v^{2 + \varepsilon}} \tag{2.4}
$$

for all integers $v \ge Q(x, P, D, \varepsilon)$ and all nonzero integers $u \in \mathbb{Z} \setminus \{0\}$.

Before proving Theorem [1.1](#theorem-1-1)(2), we establish a general metric lemma that powers both our degree $b - 3$ obstruction and the phase-continuity obstruction of Theorem [1.5](#theorem-1-5)(2).

<a id="lemma-2-3"></a>
> **Lemma 2.3 (Ahlfors-regular measures obey two-sided Ridout almost surely).** Let $\nu$ be a compactly supported Borel probability measure on $\mathbb{R}$ that is Ahlfors $\alpha$-regular for some $\alpha > 0$: there exist constants $0 < c_\nu \le C_\nu < \infty$ such that $c_\nu \rho^\alpha \le \nu(B(x, \rho)) \le C_\nu \rho^\alpha$ for every $x \in \operatorname{supp}(\nu)$ and every $0 < \rho \le 1$. Then $\nu$-almost every $x \in \mathbb{R}$ is transcendental and satisfies all two-sided Ridout inequalities [(2.4)](#eq-2-4).

*Proof.* Since $\nu(\{x\}) = \lim_{\rho \downarrow 0} \nu(B(x, \rho)) = 0$ for every $x \in \mathbb{R}$ and the set of algebraic real numbers is countable, $\nu$-almost every $x$ is transcendental. By taking a countable intersection over all finite prime sets $P, D$ and all $\varepsilon = 1/k$ ($k \in \mathbb{Z}_{\ge 1}$), it suffices to fix $P, D$ and $\varepsilon > 0$ and prove that [(2.4)](#eq-2-4) holds for all sufficiently large $v$ for $\nu$-almost every $x$.

Choose $R \ge 1$ with $\operatorname{supp}(\nu) \subset [-R, R]$. For each dyadic scale $Q = 2^j$ ($j \ge 1$), consider all integer pairs $(u, v)$ (not restricted to reduced fractions) with $Q \le v < 2Q$, $u \in \mathbb{Z} \setminus \{0\}$, and $B(u/v, r) \cap \operatorname{supp}(\nu) \ne \emptyset$, where $r := s_P(|u|)\, s_D(v)\, Q^{-2-\varepsilon}$ bounds the bad radius $s_P(|u|)\, s_D(v)\, v^{-2-\varepsilon}$. Since $s_P(|u|) \le |u| = v|u/v| < 2Q|u/v|$ and $s_D(v) \le v < 2Q$, every pair satisfies $r < 4 Q^{-\varepsilon}|u/v|$. Take $j_0 \ge 1$ large enough that $4 Q^{-\varepsilon} < 1/4$ and $8 R Q^{-\varepsilon} \le 1/2$ for all $j \ge j_0$. Then for every active pair at scale $Q = 2^j$ ($j \ge j_0$), picking $x_{u/v} \in B(u/v, r) \cap \operatorname{supp}(\nu) \subset [-R, R]$ gives $|u/v| - R \le |u/v - x_{u/v}| < r < \frac{1}{4}|u/v|$, forcing $|u/v| < \frac{4}{3}R < 2R$, hence $|u| < 4RQ$ and uniformly $r < 8 R Q^{-\varepsilon} \le 1/2$ (so $2r \le 1$).

Partition the active pairs at scale $Q = 2^j$ ($j \ge j_0$) into groups having fixed smooth parts $s = s_P(|u|) < 4RQ$ and $t = s_D(v) < 2Q$. Within a fixed $(Q, s, t)$-group, the radius $r = s t Q^{-2-\varepsilon}$ is constant, so we count each distinct rational center $u/v$ once. For any two distinct centers $u_1/v_1 \ne u_2/v_2$ in the same $(Q, s, t)$-group, write $u_i = s u_i'$ and $v_i = t v_i'$; then $u_1 v_2 - u_2 v_1 \ne 0$ forces $u_1' v_2' - u_2' v_1' \in \mathbb{Z} \setminus \{0\}$ regardless of common factors, giving separation

$$
\left|\frac{u_1}{v_1} - \frac{u_2}{v_2}\right| = \frac{s t\, |u_1' v_2' - u_2' v_1'|}{v_1 v_2} \ge \frac{s t}{4 Q^2} =: \Delta,
$$

while $r = 4 \Delta Q^{-\varepsilon} < \Delta/4$. For each distinct active center $u/v$ in the group, $B(u/v, r) \subseteq B(x_{u/v}, 2r)$ with $2r \le 1$, so upper regularity gives

$$
\nu\bigl(B(u/v, r)\bigr) \le C_\nu (2r)^\alpha = C_\nu (8 Q^{-\varepsilon})^\alpha \Delta^\alpha.
$$

Distinct active centers satisfy $|x_{u_1/v_1} - x_{u_2/v_2}| \ge \Delta - 2r > \Delta/2$, so the balls $B(x_{u/v}, \Delta/4)$ are pairwise disjoint. If $\Delta/4 \le 1$, lower regularity gives $c_\nu (\Delta/4)^\alpha$ per ball, so the number $N_{Q,s,t}$ of distinct active centers obeys $N_{Q,s,t}\, c_\nu (\Delta/4)^\alpha \le \nu(\mathbb{R}) = 1$, and summing yields

$$
\nu\!\left(\bigcup_{\text{group }(Q,s,t)} B(u/v, r)\right) \le \frac{C_\nu}{c_\nu}\, 32^\alpha\, Q^{-\alpha\varepsilon}.
$$

If instead $\Delta/4 > 1$, then all distinct active centers lie in $[-2R, 2R]$ at mutual distance $> 4$, giving $N_{Q,s,t} \le R + 1$, while $2r < 16 R Q^{-\varepsilon}$ yields group measure at most $(R + 1) C_\nu (16 R)^\alpha Q^{-\alpha\varepsilon} = O_{\nu,R}(Q^{-\alpha\varepsilon})$.

Finally, since $s < 4RQ$ is $P$-smooth and $t < 2Q$ is $D$-smooth, the number of $(s, t)$ pairs at scale $Q = 2^j$ is $O_{P,D,R}(j^{|P| + |D|})$. Summing over all groups at scale $Q = 2^j$ gives bad measure $O_{P,D,R,\nu}(j^{|P|+|D|} 2^{-\alpha\varepsilon j})$, which converges over $j \ge j_0$. The Borel–Cantelli lemma completes the proof. $\square$

*Proof of Theorem [1.1](#theorem-1-1)(2).* **Edge-digit polynomial at degree $b - 2$.** Set $m := b - 1 \ge 2$ and $c := 1 - \frac{1}{2m}$, and consider the degree $m - 1 = b - 2$ polynomial

$$
Q_b(x) = \bigl(\cos(\pi/m) - \cos 2\pi(x - c)\bigr)\prod_{j=1}^{m-2}\bigl(1 - \cos 2\pi(x - j/m)\bigr).
$$

For every $x \in [0, (m-1)/m] = [0, (b-2)/(b-1)]$ (the invariant hull of $\mathcal{C}_b(b-1)$ after the last occurrence of digit $b - 1$), we have $x - c \in [-1 + \frac{1}{2m}, -\frac{1}{2m}]$, so the distance of $2\pi(x - c)$ to $2\pi\mathbb{Z}$ is at least $\pi/m$, whence $\cos 2\pi(x - c) \le \cos(\pi/m)$. Every product factor satisfies $1 - \cos(\cdot) \ge 0$, proving $Q_b(x) \ge 0$ on $[0, (b-2)/(b-1)]$. Moreover, for each $0 \le k < m$: when $k = 0$ or $k = m - 1$, $\cos 2\pi(k/m - c) = \cos(\pi/m)$ makes the leading factor vanish; when $1 \le k \le m - 2$, the $j = k$ factor $1 - \cos 0 = 0$ vanishes. Thus $Q_b(k/m) = 0$ for all $0 \le k < m$. Since $\deg Q_b = m - 1 < m$, exact $m$-point quadrature on $\{k/m : 0 \le k < m\}$ shows $\int_0^1 Q_b(x)\,dx = \frac{1}{m}\sum_{k=0}^{m-1} Q_b(k/m) = 0$.

Now fix $\rho := 1/(2b + 2)$. Along any run of $r$ consecutive indices $n, \dots, n+r-1$ with $\|m b^j x\| < \rho$, multiplication by $b$ magnifies the signed residue modulo $1$ without wraparound, giving $\|m b^n x\| < \rho b^{1-r}$. By [(2.3)](#eq-2-3) (with $d = m \in \mathbb{Z}_{\ge 1}$), $r = o(n)$ as $n \to \infty$, so consecutive escape times $n_i$ with $\|m b^{n_i} x\| \ge \rho$ obey $n_{i+1}/n_i \to 1$, implying $\#\{n < N : \|m b^n x\| \ge \rho\} / \log N \to +\infty$. Whenever $x \in [0, (m-1)/m]$ and $\|mx\| \ge \rho$, each factor of $Q_b(x)$ is bounded below by $2\sin^2(\pi\rho/m)$ (and likewise the leading cosine difference upon factoring into sines), giving $Q_b(x) \ge 2^{m-1}\sin^{2m-2}(\pi\rho/m) > 0$. Summing over $n < N$ proves $\sum_{n < N} Q_b(T_b^n x) / \log N \to +\infty$. Reflection $x \mapsto 1 - x$ treats digit $a = 0$.

**Nonatomic obstruction at degree $b - 3$ (all digits).** Put $r := b - 2 \ge 1$. Multiplication by $r$ maps the open cylinder $I_a$ onto an open arc of length $r/b$ in $\mathbb{T}$, whose complement in $\mathbb{T}$ is a closed arc formed by two cyclically adjacent base $b$ digit cylinders (of total length $2/b$). Let $Y = \sum_{j=1}^{\infty} y_j b^{-j}$ have i.i.d. uniform digits $y_j$ drawn from that adjacent pair, let $J$ be independent and uniform on $\{0, \dots, r - 1\}$, and set $X := (J + Y)/r \bmod 1$. Let $\mu$ be the law of $X$.

- *Support and Fourier annihilation:* Because $r X \equiv Y \pmod 1$ avoids the image $r I_a$ almost surely, $X \notin I_a$ almost surely. For every $1 \le h \le r - 1 = b - 3$, independence of $J$ and $Y$ gives $\widehat{\mu}(h) = \mathbb{E}[e(h J / r)]\,\mathbb{E}[e(h Y / r)] = 0$.

- *$T_b$-invariance:* Writing $bY = d + Y'$ where $d$ is the first digit of $Y$ and $Y'$ is an independent copy of $Y$, we have $bX \equiv \frac{(bJ + d \bmod r) + Y'}{r} \pmod 1$. If $\gcd(b, r) = 1$, $bJ + d \bmod r$ is uniform for each $d$; if $\gcd(b, r) = 2$, $bJ \bmod r$ covers the even residues uniformly while the two adjacent digits $d$ have opposite parity, so averaging over $d$ again yields the uniform distribution on $\{0, \dots, r-1\}$ independent of $Y'$. Hence $\mu$ is $T_b$-invariant and supported on $\mathcal{C}_b(a)$.

- *Ahlfors regularity and two-sided Ridout:* Counting base $b$ cylinders of $Y$ and taking $r$ affine copies shows that $\mu$ is Ahlfors regular of dimension $\alpha = \log_b 2$. By Lemma [2.3](#lemma-2-3), $\mu$-almost every $x$ is transcendental and obeys all two-sided Ridout inequalities [(2.4)](#eq-2-4).

- *Blocking divergence:* Let $P$ be any bounded observable with $\int P\,d\mu = 0$, and write $S_N P(x) := \sum_{n=0}^{N-1} P(T_b^n x)$. Suppose for contradiction that $S_N P(x) \to +\infty$ for $\mu$-almost every $x$. By Birkhoff's ergodic theorem on the (possibly nonergodic) probability-preserving system $(\mathcal{C}_b(a), T_b, \mu)$, $S_N P / N$ converges $\mu$-a.s. to the conditional expectation $\mathbb{E}_\mu[P \mid \mathcal{I}]$ onto the $T_b$-invariant $\sigma$-algebra $\mathcal{I}$. Since $S_N P \to +\infty$ a.s., $\mathbb{E}_\mu[P \mid \mathcal{I}] \ge 0$ a.s., while $\int \mathbb{E}_\mu[P \mid \mathcal{I}]\,d\mu = \int P\,d\mu = 0$; therefore $\mathbb{E}_\mu[P \mid \mathcal{I}] = 0$ a.s., giving $S_N P / N \to 0$ $\mu$-a.s. Now $m(x) := \inf_{N \ge 0} S_N P(x) \in (-\infty, 0]$ is finite a.s., and $D := P + m\circ T_b - m \ge 0$ satisfies $\frac{1}{N}\sum_{n=0}^{N-1} D(T_b^n x) = \frac{S_N P(x)}{N} + \frac{m(T_b^N x) - m(x)}{N} \to 0$ in $\mu$-probability (because $m\circ T_b^N$ has the same distribution as $m$). On the other hand, Birkhoff's theorem gives $\frac{1}{N}\sum_{n=0}^{N-1} D(T_b^n x) \to \mathbb{E}_\mu[D \mid \mathcal{I}]$ a.s., so $\mathbb{E}_\mu[D \mid \mathcal{I}] = 0$ a.s., hence $\int D\,d\mu = 0$ and $D = 0$ $\mu$-a.s. Thus $S_N P = m - m\circ T_b^N$ is tight in distribution, contradicting $S_N P \to +\infty$ $\mu$-a.s. Applying this to any mean-zero polynomial $P$ of degree at most $b - 3$ completes the proof. $\square$

<a id="sec-3"></a>
## 3. Sharp Two-Saddle and Fixed-*q* Gaussian Optima on $\mathcal{C}_3(1)$

We now specialize to the middle-thirds Cantor set $\mathcal{C}_3(1)$. A point $x \in \mathbb{T}$ satisfies one-step avoidance $\{x\} \notin I_1 = (1/3, 2/3)$ if and only if $u := \cos(2\pi x) \in [-1/2, 1]$, and $x \in \mathcal{C}_3(1)$ if and only if $\cos(2\pi 3^n x) \ge -1/2$ for every $n \ge 0$. Under $T_3(x) = 3x \bmod 1$, the cosine coordinate evolves by the cubic Chebyshev polynomial $T_3(u) = 4u^3 - 3u$, and $\cos(2\pi k^2 x) = T_{k^2}(u)$. Even coboundary inequalities on the one-step avoidance domain therefore reduce to polynomial inequalities on $[-1/2, 1]$.

<a id="sec-3-1"></a>
### 3.1. Integer Bernstein certification and Gaussian parameter brackets

To certify nonnegativity and sup-norm bounds for high-degree polynomials on $[-1/2, 1]$ with zero floating-point rounding, we use the Bernstein basis [[1](#ref-bernstein1912), [15](#ref-farouki2012)]. Given an integer polynomial $P(u) = \sum_{j=0}^{d} a_j u^j \in \mathbb{Z}[u]$ and a rational subinterval $[p_0/q_0, (p_0 + h_0)/q_0]$ ($q_0 > 0, h_0 > 0$), substitute $u = (p_0 + h_0 t)/q_0$ ($t \in [0, 1]$) and expand in the Bernstein basis:

$$
q_0^d P\!\left(\frac{p_0 + h_0 t}{q_0}\right) = \sum_{i=0}^{d} B_i \, t^i (1 - t)^{d - i}, \qquad B_i \in \mathbb{Z}.
$$

Since $t^i (1-t)^{d-i} \ge 0$ and $\sum_{i=0}^{d} \binom{d}{i} t^i (1-t)^{d-i} = 1$ on $[0, 1]$, we obtain two exact rational certification criteria.

<a id="lemma-3-1"></a>
> **Lemma 3.1 (Integer Bernstein lower and sup-norm certificates).** Let $P \in \mathbb{Z}[u]$ have degree at most $d$, $M > 0$, $q_0, h_0 > 0$, $L_{\mathrm{num}} \in \mathbb{Z}$, and $L_{\mathrm{den}} \in \mathbb{Z}_{>0}$.
>
> 1. If $L_{\mathrm{num}} M q_0^d \binom{d}{i} \le L_{\mathrm{den}} B_i$ for every $0 \le i \le d$, then $P(u)/M \ge L_{\mathrm{num}}/L_{\mathrm{den}}$ for all $u \in [p_0/q_0, (p_0 + h_0)/q_0]$.
>
> 2. If $|L_{\mathrm{den}} B_i| \le L_{\mathrm{num}} M q_0^d \binom{d}{i}$ for every $0 \le i \le d$, then $|P(u)/M| \le L_{\mathrm{num}}/L_{\mathrm{den}}$ for all $u \in [p_0/q_0, (p_0 + h_0)/q_0]$.
>
> In particular, partitioning $[-1/2, 1]$ into eight uniform panels $[(-8 + 3j)/16, (-5 + 3j)/16]$ ($0 \le j \le 7$) certifies $P(u)/M \ge L_{\mathrm{num}}/L_{\mathrm{den}}$ globally on $[-1/2, 1]$ whenever (1) holds on each panel.

*Proof.* Multiplying $L_{\mathrm{num}} M q_0^d \binom{d}{i} \le L_{\mathrm{den}} B_i$ by $t^i (1-t)^{d-i} \ge 0$ and summing over $0 \le i \le d$ yields $L_{\mathrm{num}} M q_0^d \le L_{\mathrm{den}} q_0^d P((p_0 + h_0 t)/q_0)$, proving (1) after dividing by $L_{\mathrm{den}} M q_0^d > 0$. The triangle inequality on the same sum proves (2), and the eight panels cover $[-1/2, 1]$ exactly since $-8/16 = -1/2$ and $(-5 + 21)/16 = 1$. $\square$

Next, we record the exact correspondence between $\lambda > 0$ and $q = q(\lambda) = e^{-\pi^2\lambda} \in (0, 1)$, with inverse $\lambda(q) = -\frac{\log q}{\pi^2}$ (satisfying $q(\lambda(q)) = q$ for $q > 0$ and $\lambda(q(\lambda)) = \lambda$ for $\lambda \in \mathbb{R}$).

<a id="lemma-3-2"></a>
> **Lemma 3.2 (Certified Gaussian parameter brackets).** 1. Every $\lambda \in [0.03273, 0.03356]$ satisfies $q(\lambda) = e^{-\pi^2\lambda} \in [0.718, 0.724]$. In particular, $q(1/30) = e^{-\pi^2/30} \in [0.718, 0.724]$.
>
> 2. Conversely, every $\lambda \in \mathbb{R}$ with $q(\lambda) \in [0.718, 0.724]$ obeys $\lambda \in [0.03272, 0.03357]$.

*Proof.* Using $3.1415 < \pi < 3.1416$, we have $9.86902225 < \pi^2 < 9.86965056$. For $x > 0$, the alternating Taylor series $e^{-x} = \sum_{m=0}^{\infty} (-x)^m/m!$ is bracketed between its fifth and sixth partial sums. At $\lambda = 0.03273$, $\pi^2 \lambda > 0.323013$, giving $e^{-\pi^2\lambda} < 0.72397 < 0.724$; at $\lambda = 0.03356$, $\pi^2\lambda < 0.331226$, giving $e^{-\pi^2\lambda} > 0.71804 > 0.718$. Monotonicity of $e^{-t}$ proves (1), and $0.03273 \le 1/30 \le 0.03356$ covers $\lambda = 1/30$. For (2), at $\lambda = 0.03272$ we have $\pi^2\lambda < 0.322935$, so the fifth partial sum gives $q(0.03272) > 0.72401 > 0.724$; at $\lambda = 0.03357$ we have $\pi^2\lambda > 0.331303$, so the sixth partial sum gives $q(0.03357) < 0.71799 < 0.718$. Monotonicity proves (2) by contraposition. $\square$

<a id="sec-3-2"></a>
### 3.2. Exact two-saddle $\{1, 2\}$ optimization across three normalizations

Consider the two-saddle family $F_w(x) = (1 - w)\cos(2\pi x) + w\cos(8\pi x)$ ($w \in \mathbb{R}$). On the period $2$ Cantor orbit $\mathcal{O}_{02} = \{1/4, 3/4\}$, $\cos(2\pi x) = 0$ and $\cos(8\pi x) = 1$, so

<a id="eq-3-1"></a>
$$
\operatorname{Avg}_{\mathcal{O}_{02}} F_w = w. \tag{3.1}
$$

For the period $4$ Cantor orbit $\mathcal{O}_{0022} = \{1/10, 3/10, 9/10, 7/10\}$, we first evaluate the general square-frequency average.

<a id="lemma-3-3"></a>
> **Lemma 3.3 (Period $4$ Ramanujan cosine average).** For every $k \in \mathbb{N}$,
>
> $$
> \frac{1}{4}\sum_{x \in \mathcal{O}_{0022}} \cos(2\pi k^2 x) = c_k := \begin{cases} (-1)^k, & 5 \mid k, \\ -(-1)^k/4, & 5 \nmid k. \end{cases}
> $$
>
> Consequently, for all $q \in [0, 1)$, $\operatorname{Avg}_{\mathcal{O}_{0022}} f_q = B(q) = 2\sum_{k=1}^{\infty} c_k q^{k^2}$.

*Proof.* By cosine evenness, $\cos(2\pi k^2 \cdot \frac{9}{10}) = \cos(2\pi k^2 \cdot \frac{1}{10})$ and $\cos(2\pi k^2 \cdot \frac{7}{10}) = \cos(2\pi k^2 \cdot \frac{3}{10})$, so the average equals $\frac{1}{2}\bigl(\cos(\pi k^2/5) + \cos(3\pi k^2/5)\bigr)$. If $5 \mid k$, then $k^2 \equiv k \pmod 2$ gives $\cos(\pi k^2/5) = \cos(3\pi k^2/5) = (-1)^k$. If $5 \nmid k$, then $k^2 \bmod 10$ lies in $\{1, 9\}$ (when $k$ is odd, giving $\frac{1}{2}(\cos\frac{\pi}{5} + \cos\frac{3\pi}{5}) = \frac{1}{4}$) or $\{4, 6\}$ (when $k$ is even, giving $\frac{1}{2}(\cos\frac{4\pi}{5} + \cos\frac{2\pi}{5}) = -\frac{1}{4}$), matching $-(-1)^k/4$ in every case. Absolute convergence $\sum_{k \ge 1} q^{k^2} < \infty$ justifies term-by-term summation for $f_q$. $\square$

Specializing Lemma [3.3](#lemma-3-3) to $k = 1$ ($c_1 = 1/4$) and $k = 2$ ($c_2 = -1/4$) yields

<a id="eq-3-2"></a>
$$
\operatorname{Avg}_{\mathcal{O}_{0022}} F_w = \frac{1 - w}{4} - \frac{w}{4} = \frac{1 - 2w}{4}. \tag{3.2}
$$

<a id="fig-2"></a>

<p align="center">
  <img src="figures/two-saddle-gaussian.svg" alt="Figure 2: Wiener-normalized threshold balance and certified nonnegativity factorization" width="760">
</p>

**Figure 2.** Left: Wiener-normalized thresholds on $\mathcal{C}_3(1)$. The two-saddle averages on $\mathcal{O}_{02}$ and $\mathcal{O}_{0022}$ intersect at $(1/6, 1/6)$, surpassed by the Wiener-normalized three-saddle $\{1,2,5\}$ kernel ($\ge 0.179$); for comparison on the same Wiener scale, the Gaussian $f_{q_*}$ sits at $0.1183$ (raw unnormalized value $B(q_*) \approx 0.2485$). Right: exact nonnegative coboundary defect $\frac{1}{6} u^2 D(u)^2 A_{12}(u)$ on $[-1/2, 1]$ (truncated above $y = 1.05$, with interior maximum $\approx 4.009$ near $u \approx 0.4991$), showing its three double zeros and eight Bernstein panels certifying $A_{12}(u) \ge 593/320 > 0$.

*Proof of Theorem [1.2](#theorem-1-2)(1).* **Upper bound.** By [(3.1)](#eq-3-1) and [(3.2)](#eq-3-2), for any $w \in \mathbb{R}$, if $w \le 1/6$ then $\operatorname{Avg}_{\mathcal{O}_{02}} F_w = w \le 1/6$, while if $w > 1/6$ then $\operatorname{Avg}_{\mathcal{O}_{0022}} F_w = (1 - 2w)/4 < 1/6$. Equality holds at $w = 1/6$.

**Lower bound.** At $w = 1/6$, $6(F_{1/6}(x) - 1/6) = 5u + T_4(u) - 1$ where $u = \cos(2\pi x)$ and $T_4(u) = 8u^4 - 8u^2 + 1$. Substituting $h(u) = \frac{5}{4}u + \frac{21}{4}u^2 + \frac{61}{20}u^3 - \frac{57}{5}u^4 - 14 u^5 + 21 u^6$ and $T_3(u) = 4u^3 - 3u$ into the degree $18$ polynomial $5u + T_4(u) - 1 + h(T_3(u)) - h(u)$ produces the exact factorization

<a id="eq-3-3"></a>
$$
5u + T_4(u) - 1 + h(T_3(u)) - h(u) = u^2 D(u)^2 A_{12}(u), \tag{3.3}
$$

where $5 A_{12}(u) \in \mathbb{Z}[u]$ is the explicit degree $12$ integer polynomial recorded in Appendix [A](#sec-A). Direct polynomial expansion verifies [(3.3)](#eq-3-3) identically in $\mathbb{Q}[u]$. Applying Lemma [3.1](#lemma-3-1)(1) across the eight uniform panels covering $[-1/2, 1]$ (Table [4](#tab-4) in Appendix [A](#sec-A)) shows that the smallest normalized Bernstein coefficient of $A_{12}$ across all eight panels is exactly $593/320 = 1.853125 > 0$, certifying $A_{12}(u) \ge 593/320 > 0$ throughout $[-1/2, 1]$. Dividing [(3.3)](#eq-3-3) by $6$ gives $F_{1/6}(x) + \frac{1}{6}(h(\cos 6\pi x) - h(\cos 2\pi x)) \ge 1/6$ whenever $\cos(2\pi x) \ge -1/2$.

Finally, $f_{\mathrm{raw}}(x) = 2\cos(2\pi x) + \frac{2}{5}\cos(8\pi x) = \frac{12}{5} F_{1/6}(x)$ and $\Theta_\phi(x) = 1 + f_{\mathrm{raw}}(x)$, so multiplying the inequality and orbit averages by $12/5$ (and adding $1$) gives the exact thresholds $2/5$ and $7/5$ respectively. $\square$

<a id="sec-3-3"></a>
### 3.3. Certified fixed-*q* Gaussian optimum on $q \in [0.718, 0.724]$

To extend certification from the two-saddle polynomial to the full infinite Gaussian series $f_q(x) = 2\sum_{k=1}^{\infty} q^{k^2} T_{k^2}(u)$ across the entire parameter interval $q \in [0.718, 0.724]$, we construct a closed-form cubic transfer function $J_k(u)$ for every harmonic $k \ge 1$ that kills both the value and the first derivative of $T_{k^2}(u) - c_k + J_k(T_3(u)) - J_k(u)$ at both roots $u_\pm = (1 \pm \sqrt{5})/4$ of $D(u) = 4u^2 - 2u - 1$.

For $k \ge 1$, set $s_k := (-1)^k$ and define the period $10$ sign

$$
\eta_k := \begin{cases}
0, & 5 \mid k, \\
s_k, & k \equiv 1, 4 \pmod 5, \\
-s_k, & k \equiv 2, 3 \pmod 5,
\end{cases}
$$

together with the explicit Hermite cubic

<a id="eq-3-4"></a>
$$
J_k(u) := \begin{cases}
0, & 5 \mid k, \\
s_k A(u) + \eta_k k^2 B(u), & 5 \nmid k,
\end{cases}
\qquad
A(u) := \frac{-3u - 3u^2 + 4u^3}{5}, \quad B(u) := \frac{u - 2u^3}{5}. \tag{3.4}
$$

Define the mode defect $m_k(u) := T_{k^2}(u) - c_k + J_k(T_3(u)) - J_k(u)$ and the full transfer function

<a id="eq-3-5"></a>
$$
H_q(u) := D(u)^2 P_0(u) + 2\sum_{k=1}^{\infty} q^{k^2} J_k(u), \qquad P_0(u) := \frac{2 + 14 u + 55 u^2}{100}. \tag{3.5}
$$

<a id="lemma-3-4"></a>
> **Lemma 3.4 (Hermite double-zero cancellation and analytic tail bound).** For every $k \ge 1$, $m_k(u)$ vanishes to second order at both roots $u_\pm = (1 \pm \sqrt{5})/4$ of $D(u) = 4u^2 - 2u - 1$. Moreover:
>
> 1. Writing $m_k(u) = D(u)^2 R_k(u)$, we have $R_3(u) = R_1(u)$, and $20 R_1, 20 R_2, 20 R_4 \in \mathbb{Z}[u]$ are the explicit polynomials in Appendix [A](#sec-A).
>
> 2. For $k = 5$, $c_5 = -1$ and $J_5 \equiv 0$, so $m_5(\cos\theta) = 1 + \cos(25\theta) \ge 0$ for all $\theta \in \mathbb{R}$.
>
> 3. For every $k \ge 6$ and $\theta \in \mathbb{R}$ with $\cos\theta \ge -1/2$,
>   <a id="eq-3-6"></a>
>   $$
>   |m_k(\cos\theta)| \le \frac{5}{9}\bigl(k^4 + 9k^2 + 30\bigr)\, D(\cos\theta)^2. \tag{3.6}
>   $$

*Proof.* At the two roots $u_\pm = \cos(\pi/5), \cos(3\pi/5)$ of $D(u) = 4u^2 - 2u - 1$, we have $4 u_\pm^2 = 2 u_\pm + 1$, $4 u_\pm^3 = u_\pm(2u_\pm + 1) = 2 u_\pm + \frac{1}{2}$, $u_+ + u_- = 1/2$, and $u_+ u_- = -1/4$. Consequently $T_3(u_\pm) = 4 u_\pm^3 - 3 u_\pm = \frac{1}{2} - u_\pm = u_\mp$ and $T_3'(u_\pm) = 12 u_\pm^2 - 3 = 6 u_\pm$. Substituting $4u_\pm^2$ and $4u_\pm^3$ into $A$ and $B$ gives

$$
\begin{aligned}
A(u_\pm) &= -\frac{1}{2} u_\pm - \frac{1}{20}, & A'(u_\pm) &= \frac{-3 - 6u_\pm + 12 u_\pm^2}{5} = 0, \\
B(u_\pm) &= -\frac{1}{20}, & B'(u_\pm) &= \frac{1 - 6 u_\pm^2}{5} = \frac{-1 - 6 u_\pm}{10}.
\end{aligned}
$$

Therefore $A(u_\mp) - A(u_\pm) = \frac{1}{2}(u_\pm - u_\mp) = \pm\frac{\sqrt{5}}{4}$ with $(A\circ T_3 - A)'(u_\pm) = 0$, whereas $B(u_\mp) - B(u_\pm) = 0$ with

$$
\begin{aligned}
(B\circ T_3 - B)'(u_\pm)
&= B'(u_\mp) T_3'(u_\pm) - B'(u_\pm) \\
&= \frac{(-1 - 6u_\mp)(6u_\pm) + 1 + 6u_\pm}{10} = \frac{1 - 36 u_+ u_-}{10} = 1.
\end{aligned}
$$

If $5 \mid k$, then $T_{k^2}(u_\pm) = (-1)^k = c_k$ and $T_{k^2}'(u_\pm) = 0$ because $\sin(k^2 \theta_\pm) = 0$ at $\theta_+ = \pi/5$, $\theta_- = 3\pi/5$. If $5 \nmid k$, then reducing $k^2 \bmod 10$ shows that $T_{k^2}(u_\pm) = -s_k u_\pm$, so $T_{k^2}(u_\pm) - c_k = -s_k(u_\pm - \frac{1}{4}) = \mp s_k\frac{\sqrt{5}}{4} = -s_k(A(u_\mp) - A(u_\pm))$; meanwhile $T_{k^2}'(\cos\theta) = k^2 \sin(k^2\theta)/\sin\theta$ yields $\sin(k^2\theta_\pm) = -\eta_k \sin\theta_\pm$ in every residue class $k \bmod 10$ with $5 \nmid k$ (namely $k^2 \equiv 1, 4 \pmod{10}$ has $\eta_k = -1$ and $+1$ ratio; $k^2 \equiv 6, 9 \pmod{10}$ has $\eta_k = +1$ and $-1$ ratio), so $T_{k^2}'(u_\pm) = -\eta_k k^2 = -\eta_k k^2(B\circ T_3 - B)'(u_\pm)$. Hence $m_k(u_\pm) = m_k'(u_\pm) = 0$ for every $k \ge 1$, proving divisibility by $D(u)^2$.

For (1), exact algebraic division of $20 m_k(u)$ by $D(u)^2$ yields the integer polynomials $20 R_1, 20 R_2, 20 R_4$ in Appendix [A](#sec-A) and verifies $R_3 = R_1$ identically in $\mathbb{Q}[u]$. Statement (2) is immediate since $c_5 = -1$ and $J_5 = 0$.

For (3), by evenness and $2\pi$-periodicity of $\psi_k(\theta) := m_k(\cos\theta)$, we may take $\theta \in [0, 2\pi/3]$ (since $\cos\theta \ge -1/2$). We first verify that $\min_{\theta_0 \in \{\pi/5, 3\pi/5\}} (\theta - \theta_0)^2 \le \frac{10}{9} D(\cos\theta)^2$ on $[0, 2\pi/3]$, using $D(u) = 4(u - u_+)(u - u_-)$ with $u_+ - u_- = \sqrt{5}/2$:

- If $\theta \in [0, \pi/10]$, then $\cos\theta \ge 1 - \theta^2/2 \ge 17/18$, so $D(\cos\theta) \ge 2/3$ and $D(\cos\theta)^2 \ge 4/9 > \frac{9}{10}(\pi/5)^2 \ge \frac{9}{10}(\theta - \pi/5)^2$.

- If $\theta > \pi/10$ and $\cos\theta \ge 1/4$, then $\theta \in (\pi/10, \pi/2]$ and $\cos\theta - u_- \ge \sqrt{5}/4$, giving $D(\cos\theta)^2 \ge 5(\cos\theta - u_+)^2$. Writing $\cos\theta - u_+ = -2\sin\frac{\theta + \pi/5}{2}\sin\frac{\theta - \pi/5}{2}$, we have $\frac{\theta + \pi/5}{2} \in [\frac{3\pi}{20}, \frac{7\pi}{20}]$ (so $\sin\frac{\theta+\pi/5}{2} \ge \sin\frac{3\pi}{20} > \frac{9}{20}$) and $|\frac{\theta-\pi/5}{2}| \le \frac{3\pi}{20} < \frac{1}{2}$ (so $|\sin\frac{\theta-\pi/5}{2}| \ge \frac{19}{20}|\frac{\theta-\pi/5}{2}|$ via $\sin y \ge y - y^3/6$), whence $D(\cos\theta)^2 \ge 5(\frac{171}{400})^2(\theta - \pi/5)^2 > \frac{9}{10}(\theta - \pi/5)^2$.

- If $\cos\theta < 1/4$, then $\theta \in (2\pi/5, 2\pi/3]$ and $u_+ - \cos\theta \ge \sqrt{5}/4$, giving $D(\cos\theta)^2 \ge 5(\cos\theta - u_-)^2$. Here $\frac{\theta + 3\pi/5}{2} \in [\frac{\pi}{2}, \frac{19\pi}{30}]$ (so $\sin\frac{\theta+3\pi/5}{2} \ge \sin\frac{\pi}{3} > \frac{4}{5}$) and $|\frac{\theta - 3\pi/5}{2}| \le \frac{\pi}{10}$ (so $|\sin\frac{\theta-3\pi/5}{2}| \ge \frac{9}{10}|\frac{\theta-3\pi/5}{2}|$), whence $D(\cos\theta)^2 \ge 5(\frac{18}{25})^2(\theta - 3\pi/5)^2 > \frac{9}{10}(\theta - 3\pi/5)^2$.

Next, expanding $J_k(\cos 3\theta) - J_k(\cos\theta)$ into cosines gives

$$
J_k(\cos 3\theta) - J_k(\cos\theta) = s_k\,\frac{2\cos 9\theta - 3\cos 6\theta - 2\cos 3\theta + 3\cos 2\theta}{10} + \eta_k k^2\,\frac{\cos\theta - \cos 9\theta}{10}
$$

for $5 \nmid k$ (and $0$ for $5 \mid k$). Differentiating $\psi_k(\theta) = \cos(k^2\theta) - c_k + J_k(\cos 3\theta) - J_k(\cos\theta)$ twice yields $\|\psi_k''\|_\infty \le k^4 + \frac{162+108+18+12}{10} + \frac{81+1}{10} k^2 \le k^4 + 9k^2 + 30$. Since $\psi_k(\theta_0) = \psi_k'(\theta_0) = 0$, Taylor's theorem gives $|\psi_k(\theta)| \le \frac{1}{2}\|\psi_k''\|_\infty(\theta - \theta_0)^2 \le \frac{5}{9}(k^4 + 9k^2 + 30)\, D(\cos\theta)^2$. $\square$

*Proof of Theorem [1.2](#theorem-1-2)(2).* For any $q \in [0.718, 0.724]$ and $u = \cos(2\pi x) \in [-1/2, 1]$, absolute convergence of $\sum_{k \ge 1} k^2 q^{k^2}$ ensures that $H_q$ is smooth and bounded. Expanding $f_q(x) - B(q) + H_q(T_3 u) - H_q(u)$ mode-by-mode yields

$$
\begin{aligned}
f_q(x) - B(q) + H_q(T_3 u) - H_q(u)
&= D(u)^2 Q_0(u) + 2\sum_{k=1}^{4} q^{k^2} D(u)^2 R_k(u) \\
&\quad + 2 q^{25} m_5(u) + 2\sum_{k=6}^{\infty} q^{k^2} m_k(u),
\end{aligned}
$$

where $D(u)^2 Q_0(u) = D(T_3 u)^2 P_0(T_3 u) - D(u)^2 P_0(u)$ is divisible by $D(u)^2$ via the exact polynomial identity

$$
D(T_3 u) = D(u)\bigl(16u^4 + 8u^3 - 16u^2 - 8u + 1\bigr).
$$

Choose the fixed rational reference weights

$$
(w_1, w_2, w_3, w_4) := \left(\frac{721}{500},\; \frac{27}{50},\; \frac{21}{200},\; \frac{107}{10000}\right),
$$

approximating $(2q, 2q^4, 2q^9, 2q^{16})$ near the midpoint of $[0.718, 0.724]$. Using $R_3 = R_1$, the reference coefficient of $D(u)^2$ from $P_0$ and modes $k \le 4$ is the exact degree $14$ rational polynomial

$$
V_{\mathrm{ref}}(u) := Q_0(u) + (w_1 + w_3) R_1(u) + w_2 R_2(u) + w_4 R_4(u),
$$

whose scaled integer polynomial $200000 V_{\mathrm{ref}}(u) \in \mathbb{Z}[u]$ is printed verbatim in Appendix [A](#sec-A). Applying Lemma [3.1](#lemma-3-1)(1) on the eight uniform panels of $[-1/2, 1]$ (Table [4](#tab-4) in Appendix [A](#sec-A)) certifies $V_{\mathrm{ref}}(u) \ge 27/100$ globally on $[-1/2, 1]$ (the smallest normalized Bernstein coefficient across all eight panels exceeds $0.2751$). Next, applying Lemma [3.1](#lemma-3-1)(2) to $20 R_1$ on the single panel $[-1/2, 1]$ and to $20 R_2, 20 R_4$ on the two-panel split $[-1/2, 1/4] \cup [1/4, 1]$ (Table [5](#tab-5) in Appendix [A](#sec-A)) certifies

$$
|R_1(u)| \le \frac{11}{5}, \qquad |R_2(u)| \le \frac{9}{2}, \qquad |R_4(u)| \le 54 \qquad (u \in [-1/2, 1]).
$$

Across $q \in [0.718, 0.724]$, monotonicity of $q \mapsto q^{k^2}$ gives the exact rational endpoint bounds $|2q - \frac{721}{500}| \le \frac{6}{1000}$, $|2q^4 - \frac{27}{50}| \le \frac{96}{10000}$, $|2q^9 - \frac{21}{200}| \le \frac{44}{10000}$, and $|2q^{16} - \frac{107}{10000}| \le \frac{73}{100000}$. Multiplying by the certified suprema bounds the combined weight perturbation by

$$
\frac{6}{1000}\cdot\frac{11}{5} + \frac{96}{10000}\cdot\frac{9}{2} + \frac{44}{10000}\cdot\frac{11}{5} + \frac{73}{100000}\cdot 54 = \frac{211}{2000} = 0.1055.
$$

Mode $k = 5$ contributes $2 q^{25} m_5(u) \ge 0$ by Lemma [3.4](#lemma-3-4)(2). For the infinite tail $k \ge 6$, $q \le 0.724$ gives $(q^{(k+1)^2}/q^{k^2}) \cdot \frac{(k+1)^4 + 9(k+1)^2 + 30}{k^4 + 9k^2 + 30} \le 0.724^{13} \cdot 2 < \frac{1}{30}$ for every $k \ge 6$ (since $2(k^4 + 9k^2 + 30) - ((k+1)^4 + 9(k+1)^2 + 30) = (k-6)^4 + 20(k-6)^3 + 147(k-6)^2 + 446(k-6) + 428 > 0$). Summing the geometric series via Lemma [3.4](#lemma-3-4)(3) bounds the entire tail by

$$
2\sum_{k=6}^{\infty} q^{k^2} \frac{5}{9}(k^4 + 9k^2 + 30) \le \frac{10}{9}\cdot 1650 \cdot 0.724^{36} \cdot \frac{30}{29} < \frac{17}{1000}.
$$

Combining all terms gives $V_{\mathrm{ref}}(u) - 0.1055 - 0.017 \ge 0.270 - 0.1225 = 0.1475 > \frac{14}{100}$, proving [(1.6)](#eq-1-6).

Integrating [(1.6)](#eq-1-6) against any $T_3$-invariant measure $\mu$ on $\mathcal{C}_3(1)$ annihilates $\Delta_3 H_q$ and yields $\int f_q\,d\mu \ge B(q) + \frac{14}{100}\int D(\cos 2\pi x)^2\,d\mu$, with equality if and only if $\operatorname{supp}(\mu)$ lies in $\{x \in \mathcal{C}_3(1) : D(\cos 2\pi x) = 0\} = \mathcal{O}_{0022}$. Because $\mathcal{O}_{0022}$ is a single periodic orbit, its uniform measure is the unique minimizer for each fixed $q \in [0.718, 0.724]$. Finally, summing [(1.6)](#eq-1-6) along $3^n x$ ($0 \le n < N$) and applying Lemma [2.1](#lemma-2-1) gives the Birkhoff lower bound, and Lemma [3.2](#lemma-3-2) transfers the theorem to $\lambda \in [0.03273, 0.03356]$ and $\lambda = 1/30$. $\square$

**Remark (Numerical parameter-peak observations).** Theorem [1.2](#theorem-1-2)(2) proves fixed-*q* optimality of $\mathcal{O}_{0022}$ throughout $[0.718, 0.724]$. Numerically, the unnormalized orbit average $B(q)$ achieves a stationary maximum at $q_* \approx 0.72112989054$ ($\lambda_* \approx 0.03312554$, inside the certified interval), where $B(q_*) \approx 0.24847700768$ and the Wiener-normalized ratio $B(q_*)/(2\sum_{k \ge 1} q_*^{k^2})$ equals $0.118330\ldots$. Likewise, maximizing the Wiener-normalized lower envelope of $\mathcal{O}_{02}$ and $\mathcal{O}_{0022}$ over $q \in (0, 1)$ gives a numerical peak near $q_{\mathrm{tr}} \approx 0.587216$ (outside $[0.718, 0.724]$), where the normalized ratio reaches $0.166665\ldots$, just below $1/6$. Proving global parameter optimality over all $q \in (0, 1)$ requires dominating competing periodic orbits outside $[0.718, 0.724]$ and is left outside Theorem [1.2](#theorem-1-2).

<a id="sec-4"></a>
## 4. Kernel Optimization across Wiener, $L^2(\mathbb{T})$, and $L^1(\mathbb{R})$ Normalizations on $\mathcal{C}_3(1)$

Theorem [1.2](#theorem-1-2) fixed the observable to a two-saddle polynomial or the Gaussian series $f_q$. We now optimize over general even square-frequency observables $f_a(x) = 2\sum_{k \in S} a_k \cos(2\pi k^2 x)$ on $\mathcal{C}_3(1)$ and prove Theorem [1.3](#theorem-1-3). Table [2](#tab-2) compares all families under their explicit normalizations: notice that the two-saddle, three-saddle, Gaussian, and Cantor–Lebesgue entries all share the same Wiener ($\ell^1$) norm, whereas $L^2(\mathbb{T})$ stacking and $L^1(\mathbb{R})$ squeezing escape to $+\infty$.

<a id="tab-2"></a>

**Table 2.** Comparison of square-frequency kernels on $\mathcal{C}_3(1)$ across Wiener ($\ell^1$), $L^2(\mathbb{T})$, and $L^1(\mathbb{R})$ normalizations.

| Observable / Kernel Family | Cantor Bound | Normalized Ratio | Behavior / Status |
| --- | --- | --- | --- |
| Two-saddle $\{1, 2\}$ ($w = 1/6$) | $1/6$ (norm.) | $1/6 = 0.1666\ldots$ (Wiener) | Proved exact optimum for $\{1, 2\}$ |
| Three-saddle $\{1, 2, 5\}$ | $179/1000$ | $\ge 0.179 > 1/6$ (Wiener) | Proved; beats $\{1, 2\}$ via $k = 5$ |
| Gaussian $q_* \approx 0.721130$ | $0.248477$ | $0.118330$ (Wiener) | Certified fixed-*q*; peak num. obs. |
| Gaussian $q_{\mathrm{tr}} \approx 0.587216$ | $0.238204$ | $0.166665$ (Wiener) | Numerical obs. ($\mathcal{O}_{02}/\mathcal{O}_{0022}$) |
| Pure $\mu_{\mathrm{Cantor}}$ ceiling | $C$ | $\le \lvert \widehat{\mu_{\mathrm{Cantor}}}(1)\rvert < 0.3717$ | Proved ($\mu_{\mathrm{mix}}$ gives $< 0.368$) |
| $3^{2j}$-stacked $f_J$ ($J \ge 1$) | $\frac{2}{5} J$ | $\sqrt{J/13}$ ($L^2(\mathbb{T})$ SNR) | Proved unbounded; $L^2$ test $J \ge 14$ |
| Squeezed tent $\phi_\delta$ ($\delta \in (0,1)$) | $2/5$ | $2/(17\delta)$ ($L^1(\mathbb{R})$) | Proved unbounded as $\delta \downarrow 0$ |

<a id="sec-4-1"></a>
### 4.1. Three-saddle improvement over $1/6$

On the two balancing orbits $\mathcal{O}_{02}$ and $\mathcal{O}_{0022}$ of Theorem [1.2](#theorem-1-2)(1), the $k = 5$ harmonic $\cos(50\pi x)$ vanishes on $\mathcal{O}_{02}$ and equals $-1$ on $\mathcal{O}_{0022}$ (by Lemma [3.3](#lemma-3-3), $c_5 = -1$). Introducing a small negative $k = 5$ weight therefore leaves $\mathcal{O}_{02}$ unchanged while lifting $\mathcal{O}_{0022}$ strictly upward under the same Wiener normalization.

*Proof of Theorem [1.3](#theorem-1-3)(2).* Set $F_{\{1,2,5\}}(x) = \frac{77}{100}\cos(2\pi x) + \frac{19}{100}\cos(8\pi x) - \frac{4}{100}\cos(50\pi x)$, whose Wiener weight sum is $\frac{77+19+4}{100} = 1$, and define the degree $10$ Chebyshev transfer function

$$
h_3(u) := \frac{1}{1000}\sum_{j=1}^{10} c_j T_j(u), \qquad (c_1, \dots, c_{10}) = (127, 219, 63, -19, 65, 33, -12, 47, -43, 1).
$$

Using $\cos(2\pi k^2 x) = T_{k^2}(u)$ and $T_j(T_3(u)) = T_{3j}(u)$, the scaled defect

$$
\Psi(u) := 1000\Bigl(F_{\{1,2,5\}}(x) + h_3(T_3(u)) - h_3(u) - \frac{179}{1000}\Bigr)
$$

is an explicit degree $30$ polynomial in $\mathbb{Z}[u]$:

$$
\Psi(u) = 770 T_1(u) + 190 T_4(u) - 40 T_{25}(u) + \sum_{j=1}^{10} c_j\bigl(T_{3j}(u) - T_j(u)\bigr) - 179.
$$

Under the affine map $u = (3t - 1)/2$ ($t \in [0, 1]$), $2^{30}\Psi((3t-1)/2)$ expands in the integer degree $30$ Bernstein basis on $[0, 1]$. Recursive de Casteljau subdivision [[15](#ref-farouki2012)] partitions $[0, 1]$ into $32$ equal dyadic subintervals (depth $5$) on each of which all $31$ integer Bernstein coefficients are strictly positive, certifying $\Psi(u) > 0$ throughout $[-1/2, 1]$. Hence $F_{\{1,2,5\}}(x) + h_3(\cos 6\pi x) - h_3(\cos 2\pi x) \ge 179/1000 > 178/1000 > 1/6$ whenever $\cos(2\pi x) \ge -1/2$. $\square$

<a id="sec-4-2"></a>
### 4.2. Cantor–Lebesgue Fourier modulus and Wiener-algebra bounds

Let $X = \sum_{j=1}^{\infty} 2\varepsilon_j / 3^j$ ($\varepsilon_j \in \{0, 1\}$ i.i.d. uniform) denote a random point drawn from the symmetric Bernoulli Cantor–Lebesgue measure $\mu_{\mathrm{Cantor}}$ on $\mathcal{C}_3(1)$. For every integer $N \ge 1$, independence yields the classical infinite cosine product [[26](#ref-kershner1936), [32](#ref-salem1943), [27](#ref-lyons1995)]

$$
|\widehat{\mu_{\mathrm{Cantor}}}(N)| = \left|\prod_{j=1}^{\infty} \frac{1 + e(2N/3^j)}{2}\right| = \prod_{j=1}^{\infty} \left|\cos\!\left(\frac{2\pi N}{3^j}\right)\right|.
$$

In particular, multiplying $N$ by $3$ shifts the index $j$ by $1$ and prepends $|\cos(2\pi N)| = 1$, giving exact $T_3$-invariance $|\widehat{\mu_{\mathrm{Cantor}}}(3N)| = |\widehat{\mu_{\mathrm{Cantor}}}(N)|$.

<a id="proposition-4-1"></a>
> **Proposition 4.1 (Square-frequency supremum of $|\widehat{\mu_{\mathrm{Cantor}}}|$).** The Fourier–Stieltjes modulus of $\mu_{\mathrm{Cantor}}$ satisfies
>
> $$
> 0.3713 < |\widehat{\mu_{\mathrm{Cantor}}}(1)| < 0.3717
> $$
>
> and $|\widehat{\mu_{\mathrm{Cantor}}}(k^2)| \le |\widehat{\mu_{\mathrm{Cantor}}}(1)|$ for every integer $k \ge 1$.

*Proof.* At $N = 1$, $|\cos(2\pi/3)| = 1/2$ and $\cos(2\pi/3^j) > 0$ for all $j \ge 2$. Since each factor lies in $(0, 1]$, the partial products are antitone in the truncation depth $K$; evaluating the first $K = 6$ factors with rigorous rational cosine enclosures yields $|\widehat{\mu_{\mathrm{Cantor}}}(1)| < 0.3717$. For the lower bound, $\cos\theta \ge 1 - \theta^2/2$ and $\prod_{j > K} (1 - \alpha_j) \ge 1 - \sum_{j > K} \alpha_j$ bound the tail $\prod_{j > K} \cos(2\pi/3^j) \ge 1 - \frac{2\pi^2}{9^K}\cdot \frac{1}{8}$, which together with rational lower enclosures of the first $K = 6$ factors certifies $|\widehat{\mu_{\mathrm{Cantor}}}(1)| > 0.3713$ (its true value is $0.3714373567\ldots$).

Now take any $k \ge 1$ and write $k = 3^r m$ with $3 \nmid m$. By $T_3$-invariance, $|\widehat{\mu_{\mathrm{Cantor}}}(k^2)| = |\widehat{\mu_{\mathrm{Cantor}}}(m^2)|$. Let $L \ge 0$ be the unique integer with $3^L \le m^2 < 3^{L+1}$.

- If $L = 0$, then $m^2 = 1$ and equality holds trivially.

- If $L = 1$, then $m^2 \in [3, 9)$ with $3 \nmid m$ forces $m^2 = 4$. Evaluating the first three factors gives $|\cos(8\pi/3)| \cdot |\cos(8\pi/9)| \cdot |\cos(8\pi/27)| = 0.2805727\ldots < 0.281 < 0.3713 < |\widehat{\mu_{\mathrm{Cantor}}}(1)|$.

- If $L \ge 2$, the three indices $j = 1$, $j = 2$, and $j = L + 2 \ge 4$ are pairwise distinct. At $j = 1$, $3 \nmid m^2$ gives $|\cos(2\pi m^2/3)| = 1/2$. At $j = 2$, $m^2 \equiv 1 \pmod 3$ forces $m^2 \bmod 9 \in \{1, 4, 7\}$, so the distance of $2\pi m^2/9$ to $\pi\mathbb{Z}$ is at least $\pi/9$ and $|\cos(2\pi m^2/9)| \le \cos(\pi/9)$. At $j = L + 2$, $3^L \le m^2 < 3^{L+1}$ gives $2\pi m^2/3^{L+2} \in [2\pi/9, 2\pi/3)$, whence $|\cos(2\pi m^2/3^{L+2})| \le \cos(2\pi/9)$. Multiplying just these three factors gives
  $$
  |\widehat{\mu_{\mathrm{Cantor}}}(m^2)| \le \frac{1}{2}\cos\!\left(\frac{\pi}{9}\right)\cos\!\left(\frac{2\pi}{9}\right) = \frac{1}{4}\left(\frac{1}{2} + \cos\frac{\pi}{9}\right) < 0.360 < 0.3713 < |\widehat{\mu_{\mathrm{Cantor}}}(1)|.
  $$ $\square$

*Proof of Theorem [1.3](#theorem-1-3)(1).* For each $M \ge 1$, let $\mu_M$ be the uniform probability measure on the $2^M$ ternary periodic points $x(\omega) = \frac{1}{3^M - 1}\sum_{j=0}^{M-1} 2\omega_j 3^{M-1-j}$ ($\omega \in \{0, 1\}^M$). Cyclic shift of $\omega$ corresponds identically to $T_3$, so $\mu_M$ is $T_3$-invariant and supported in $\mathcal{C}_3(1)$ (every point satisfies $\cos(2\pi x(\omega)) \ge -1/2$). Averaging the assumed coboundary inequality $2\sum_{k \in S} a_k \cos(2\pi k^2 x) + \Delta_3 h(x) \ge C$ against $\mu_M$ cancels $\Delta_3 h$ identically and leaves

$$
C \le 2\sum_{k \in S} |a_k| \left|\int_{\mathbb{T}} \cos(2\pi k^2 x)\,d\mu_M(x)\right|.
$$

Replacing $1/(3^M - 1)$ by $1/3^M$ introduces a uniform phase error $O_{k}(3^{-M})$, after which the average over $\omega \in \{0, 1\}^M$ factorizes into the truncated product $\prod_{j=1}^{M} \frac{1 + e(2k^2/3^j)}{2}$, whose modulus is $\prod_{j=1}^{M} |\cos(2\pi k^2/3^j)| \to |\widehat{\mu_{\mathrm{Cantor}}}(k^2)|$ as $M \to \infty$. Passing to the limit $M \to \infty$ and applying Proposition [4.1](#proposition-4-1) yields $C \le |\widehat{\mu_{\mathrm{Cantor}}}(1)| \cdot (2\sum_{k \in S} |a_k|)$. Whenever $\sum_{k \in S} |a_k| > 0$, $|\widehat{\mu_{\mathrm{Cantor}}}(1)| < 0.3717$ immediately yields the strict inequality $C < 0.3717 \cdot (2\sum_{k \in S} |a_k|)$. $\square$

**Remark (Improving the Wiener ceiling via mixed invariant measures).** Proposition [4.1](#proposition-4-1) determines the exact supremum of $|\widehat{\mu_{\mathrm{Cantor}}}(k^2)|$ for the pure middle-thirds Cantor–Lebesgue measure, yet $|\widehat{\mu_{\mathrm{Cantor}}}(1)|$ is not the sharp Wiener-normalized ceiling over all $T_3$-invariant measures on $\mathcal{C}_3(1)$. Indeed, consider the convex combination $\mu_{\mathrm{mix}} := 0.99\,\mu_{\mathrm{Cantor}} + 0.01\,\mu_{\mathcal{O}_{02}}$ (approximated by $0.99\,\mu_M + 0.01\,\mu_{\mathcal{O}_{02}}$ to annihilate arbitrary periodic $h$). Whenever $k = 3^r$ ($r \ge 0$), $k^2$ is odd so $\int \cos(2\pi k^2 x)\,d\mu_{\mathcal{O}_{02}} = 0$, giving $|\int \cos(2\pi k^2 x)\,d\mu_{\mathrm{mix}}| \le 0.99 \cdot 0.3717 < 0.368$. For every $k$ not a power of $3$, the proof of Proposition [4.1](#proposition-4-1) bounds $|\widehat{\mu_{\mathrm{Cantor}}}(k^2)| < 0.360$, giving $|\int \cos(2\pi k^2 x)\,d\mu_{\mathrm{mix}}| \le 0.99(0.360) + 0.01 = 0.3664 < 0.368$. Hence $C \le 0.368 \cdot (2\sum_{k \in S} |a_k|)$ already strictly improves the pure Cantor–Lebesgue constant.

<a id="sec-4-3"></a>
### 4.3. Unbounded $L^2(\mathbb{T})$ stacking SNR and $L^1(\mathbb{R})$ squeezing

By contrast with the rigid Wiener ceiling, both the $L^2(\mathbb{T})$ signal-to-noise ratio and the $L^1(\mathbb{R})$ kernel ratio are unbounded on $\mathcal{C}_3(1)$.

*Proof of Theorem [1.3](#theorem-1-3)(3)–(4).* **Part (3): $L^2(\mathbb{T})$ stacking.** Fix $J \ge 1$ and define $f_J(x) := \sum_{j=0}^{J-1} f_{\mathrm{raw}}(3^{2j} x)$ together with $H_J(x) := \frac{2}{5}\sum_{j=0}^{J-1} h(\cos 2\pi 3^{2j} x)$, where $f_{\mathrm{raw}}(x) = 2\cos(2\pi x) + \frac{2}{5}\cos(8\pi x)$ and $h$ is the degree $6$ transfer function of Theorem [1.2](#theorem-1-2)(1). If $x \in \mathcal{C}_3(1)$, then every iterate $3^{2j} x$ also lies in $\mathcal{C}_3(1)$ and satisfies $\cos(2\pi 3^{2j} x) \ge -1/2$. Summing Theorem [1.2](#theorem-1-2)(1) over $0 \le j < J$ yields

$$
f_J(x) + H_J(3x) - H_J(x) \ge \frac{2}{5} J \qquad (x \in \mathcal{C}_3(1)).
$$

Meanwhile, $f_J(x) = \sum_{j=0}^{J-1} \bigl(2\cos(2\pi \cdot 9^j x) + \frac{2}{5}\cos(2\pi \cdot 4\cdot 9^j x)\bigr)$. The $2J$ positive integer frequencies $\{9^j, 4\cdot 9^j : 0 \le j < J\}$ are pairwise distinct: comparing $3$-adic valuations $v_3(9^j) = v_3(4\cdot 9^j) = 2j$ separates distinct $j$, and $9^j \ne 4\cdot 9^j$ separates the two terms at the same $j$. By $L^2(\mathbb{T})$-orthogonality of distinct cosines ($\int_0^1 \cos^2(2\pi m x)\,dx = 1/2$),

$$
\|f_J\|_{L^2(\mathbb{T})}^2 = \sum_{j=0}^{J-1} \left(4\cdot\frac{1}{2} + \frac{4}{25}\cdot\frac{1}{2}\right) = \frac{52}{25} J.
$$

Therefore $\frac{\frac{2}{5} J}{\|f_J\|_{L^2(\mathbb{T})}} = \frac{2J/5}{\sqrt{52J}/5} = \sqrt{\frac{J}{13}} \to +\infty$. In particular, for every $J \ge 14$, $\|f_J\|_{L^2(\mathbb{T})}^2 = \frac{52}{25} J < \frac{4}{25} J^2 = (\frac{2}{5} J)^2$. Consequently, any orbit obeying $\liminf_{N\to\infty}\frac{1}{N}\sum_{n<N} f_J(3^n x)^2 < (\frac{2}{5} J)^2$ must visit digit $1$ infinitely often: indeed, if $3^n x \in \mathcal{C}_3(1)$ held for all $n \ge n_0$, telescoping $f_J(3^n x) + H_J(3^{n+1} x) - H_J(3^n x) \ge \frac{2}{5} J$ over $n_0 \le n < N$ (with bounded $f_J$ and $H_J$) would give $\frac{1}{N}\sum_{n<N} f_J(3^n x) \ge \frac{2}{5} J - O_{J,n_0}(N^{-1})$, whence Cauchy–Schwarz yields $\liminf_{N\to\infty}\frac{1}{N}\sum_{n<N} f_J(3^n x)^2 \ge (\frac{2}{5} J)^2$, a contradiction. This furnishes an unsigned $L^2$ recurrence criterion for ternary digit $1$.

**Part (4): $L^1(\mathbb{R})$ squeezing.** Fix $0 < \delta < 1$ and define the tent function $\Lambda(s) := \max(0, 1 - |s|)$ together with

$$
\phi_\delta(t) := \Lambda\!\left(\frac{t}{\delta}\right) + \Lambda\!\left(\frac{t-\pi}{\delta}\right) + \Lambda\!\left(\frac{t+\pi}{\delta}\right) + \frac{1}{5}\Lambda\!\left(\frac{t-2\pi}{\delta}\right) + \frac{1}{5}\Lambda\!\left(\frac{t+2\pi}{\delta}\right).
$$

Because $\delta < 1 < \pi/2$, the five open bump supports centered at $0, \pm\pi, \pm 2\pi$ are pairwise disjoint and avoid $\pi k$ for every integer $k \ge 3$. Thus $\phi_\delta(0) = \phi_\delta(\pi) = 1$, $\phi_\delta(2\pi) = 1/5$, and $\phi_\delta(k\pi) = 0$ for all $k \ge 3$, preserving the exact two-saddle observable $f_{\mathrm{raw}}$ and its Cantor threshold $2/5$. Since $\phi_\delta \ge 0$, $\operatorname{supp}(\phi_\delta) \subseteq [-(2\pi+\delta), 2\pi+\delta]$, and $\int_{\mathbb{R}} \Lambda((t-c)/\delta)\,dt = \delta$, linearity gives

$$
\|\phi_\delta\|_{L^1(\mathbb{R})} = \left(1 + 1 + 1 + \frac{1}{5} + \frac{1}{5}\right)\delta = \frac{17}{5}\delta,
$$

so $(2/5)/\|\phi_\delta\|_{L^1(\mathbb{R})} = 2/(17\delta) \to +\infty$ as $\delta \downarrow 0$. $\square$

<a id="sec-5"></a>
## 5. All-Base Uniqueness, Edge Obstructions, the Base $4$ Lift, and Universal Ceilings

We now move from base $3$ to all integer bases $b \ge 3$ and prove Theorem [1.4](#theorem-1-4). Table [3](#tab-3) summarizes the base-by-base landscape.

<a id="tab-3"></a>

**Table 3.** All-base classification of radian Gaussian thresholds and Wiener ceilings.

| Base $b$ | $h = 1$ Radian Gaussian $f_q$ | Bandwidth $H = b - 2$ ($F_{q,\mathbf{c}}$) | Wiener Ceiling |
| --- | --- | --- | --- |
| $b = 3$, $a = 1$ | Positive ($B(e^{-\pi^2/30}) \approx 0.2485$) | $H = 1$: positive via $k = 2$ | $\lvert \widehat{\mu_{\mathrm{Cantor}}}(1)\rvert < 0.3717$ |
| $b = 3$, $a \in \{0, 2\}$ | Negative ($\delta_{1/2}$) | $H = 1$: blocked ($b-1 = 2$ prime) | $1/2$ |
| $b = 4$, $a \in \{1, 2\}$ | Negative ($\delta_{1/3}, \delta_{2/3}$) | $H = 2$: lift ($\ge 2\cdot 10^{-10}$, $q = \frac{1}{10}$) | $1/3$ |
| $b = 4$, $a \in \{0, 3\}$ | Negative ($\delta_{1/3}, \delta_{2/3}$) | $H = 2$: blocked ($b-1 = 3$ prime) | $1/3$ |
| Odd $b \ge 5$ | Negative ($\delta_{1/2}$ or $\nu_p$, $p \mid b-2$) | Edge blocked if $b - 1$ prime | $1/(b-1)$ |
| $b = 6$ | Negative ($\delta_{2/5}, \delta_{3/5}$) | Edge blocked ($b - 1 = 5$ prime) | $1/5$ |
| Even $b \ge 8$ | Negative ($\nu_p$, Bertrand/primorial) | Edge blocked if $b - 1$ prime | $1/(b-1)$ |

<a id="sec-5-1"></a>
### 5.1. Prime-grid negativity and all-base uniqueness of $(3, 1)$

The engine behind Theorem [1.4](#theorem-1-4)(1) is a uniform sign law: for every prime $p$ and every $q \in (0, 1)$, the average of $f_q$ over the punctured $p$-grid $S_p := \{j/p : 1 \le j \le p - 1\}$ is strictly negative.

<a id="lemma-5-1"></a>
> **Lemma 5.1 (Prime Grid Lemma and base $6$ fixed points).** Fix any $q \in (0, 1)$.
>
> 1. For every prime $p$, the uniform average over $S_p = \{j/p : 1 \le j < p\}$ satisfies
>   <a id="eq-5-1"></a>
>   $$
>   \frac{1}{p - 1}\sum_{j=1}^{p-1} f_q\!\left(\frac{j}{p}\right) < 0. \tag{5.1}
>   $$
>
> 2. At the base $6$ fixed points $2/5$ and $3/5$, $f_q(2/5) = f_q(3/5) < 0$.

*Proof.* For (1), since $p$ is prime, $p \mid k^2$ if and only if $p \mid k$. Consequently, $\frac{1}{p-1}\sum_{j=1}^{p-1}\cos(2\pi k^2 j/p)$ equals $+1$ when $p \mid k$ and $-\frac{1}{p-1}$ when $p \nmid k$. Grouping the absolutely convergent series $f_q$ into consecutive blocks of length $p$ yields

$$
\frac{1}{p-1}\sum_{j=1}^{p-1} f_q\!\left(\frac{j}{p}\right) = \frac{2}{p-1}\sum_{r=0}^{\infty}\left((p-1) q^{(p(r+1))^2} - \sum_{s=1}^{p-1} q^{(pr+s)^2}\right) < 0,
$$

because $0 < q < 1$ and $(pr + s)^2 < (p(r+1))^2$ make every block strictly negative.

For (2), symmetry $f_q(1 - x) = f_q(x)$ gives $f_q(3/5) = f_q(2/5)$. At $x = 2/5$, group $k = 5r + s$ ($s \in \{1, 2, 3, 4, 5\}$). For $s = 5$, $\cos(4\pi(5r+5)^2/5) = 1$. For every $s \in \{1, 2, 3, 4\}$, we have $2s^2 \equiv 2$ or $3 \pmod 5$, so

$$
\cos\!\left(\frac{4\pi(5r+s)^2}{5}\right) = \cos\!\left(\frac{4\pi}{5}\right) = -\frac{1 + \sqrt{5}}{4} < -\frac{1}{2}.
$$

Because $0 < q < 1$ implies $q^{(5r+s)^2} > q^{(5r+5)^2}$ for all $s \in \{1, 2, 3, 4\}$, each five-term block satisfies

$$
\sum_{s=1}^{5} q^{(5r+s)^2}\cos\!\left(\frac{4\pi(5r+s)^2}{5}\right) < \left(1 - 4\cdot\frac{1+\sqrt{5}}{4}\right) q^{(5r+5)^2} = -\sqrt{5}\, q^{(5r+5)^2} < 0.
$$

Summing over $r \ge 0$ proves $f_q(2/5) < 0$. $\square$

To supply a prime $p \nmid b$ whose grid $S_p$ avoids any prescribed digit $a$ in every base $b \ge 5$, we establish four elementary arithmetic lemmas (requiring only Bertrand's postulate rather than asymptotic prime-number estimates [[31](#ref-rosser-schoenfeld1962)]). Denote the primorial $P(n) := \prod_{p \le n,\, p \text{ prime}} p$ and the base $b$ digit set $D_p(b) := \{\lfloor j b / p \rfloor : 1 \le j < p\}$.

<a id="lemma-5-2"></a>
> **Lemma 5.2 (Primorial cube bound and prime digit separation).** 1. For every integer $n \ge 11$, $P(n) > (n + 1)^3$.
>
> 2. For every odd $b \ge 5$, there exists an odd prime $p < b$ with $p \nmid b$, and for every such $p$, $(b - 1)/2 \notin D_p(b)$.
>
> 3. If distinct primes $p_1, p_2$ satisfy $p_1 p_2 < b$, then $D_{p_1}(b) \cap D_{p_2}(b) = \emptyset$.
>
> 4. For every even $b \ge 8$ and every digit $0 \le a < b$, there exists a prime $p \nmid b$ with $a \notin D_p(b)$.

*Proof.* **(1)** We induct strongly on $n \ge 11$. For $n = 11$ and $n = 12$, $P(11) = P(12) = 2310 > 2197 = 13^3$, and for $13 \le n \le 22$, $P(n) \ge P(13) = 30030 > 12167 = 23^3$. For $n \ge 23$, put $m := \lfloor n/2 \rfloor \ge 11$. By Bertrand's postulate there exists a prime $p \in (m, 2m] \subseteq (m, n]$, so $P(n) \ge p \cdot P(m) > m (m+1)^3$. Since $m \ge 11$ and $n \le 2m + 1$, we have $m (m+1)^3 \ge 11(m+1)^3 > 8(m+1)^3 = (2m+2)^3 \ge (n+1)^3$.

**(2)** For odd $b \ge 5$, the integer $b - 2 \ge 3$ is odd, so it possesses an odd prime divisor $p \mid (b - 2)$. Then $p \le b - 2 < b$, and $\gcd(p, b) = \gcd(p, (b - 2) + 2) = \gcd(p, 2) = 1$, so $p \nmid b$. For any odd prime $p < b$ and $1 \le j < p$, oddness of $p$ forces $|2j - p| \ge 1$, so $|\frac{j b}{p} - \frac{b}{2}| = \frac{b |2j - p|}{2p} \ge \frac{b}{2p} > \frac{1}{2}$, which excludes $\lfloor j b/p \rfloor = (b-1)/2$.

**(3)** Suppose $\lfloor j_1 b / p_1 \rfloor = \lfloor j_2 b / p_2 \rfloor = a$ with $1 \le j_i < p_i$. Then both $j_1/p_1$ and $j_2/p_2$ lie in $[a/b, (a+1)/b)$, so $|j_1/p_1 - j_2/p_2| < 1/b < 1/(p_1 p_2)$, forcing $|j_1 p_2 - j_2 p_1| < 1$ and hence $j_1 p_2 = j_2 p_1$. Because $p_1$ and $p_2$ are distinct primes, $p_1 \mid j_1$, contradicting $1 \le j_1 < p_1$.

**(4)** Fix even $b \ge 8$. For the $35$ even bases $b \in [8, 76]$, direct finite inspection gives two odd primes $p_1, p_2 \nmid b$ with $D_{p_1}(b) \cap D_{p_2}(b) = \emptyset$: specifically, $\{3, 5\}$ for $b \in \{8, 14, 16, 22, 26, 28, 32, 34, 38, 44, 46, 52, 56, 58, 62, 64, 68, 74, 76\}$, $\{3, 7\}$ for $b \in \{10, 20, 40, 50\}$, $\{3, 11\}$ for $b = 70$, $\{5, 7\}$ for $b \in \{12, 24, 36, 48, 54, 66, 72\}$, $\{5, 11\}$ for $b = 42$, $\{5, 13\}$ for $b = 18$, $\{7, 11\}$ for $b = 60$, and $\{7, 23\}$ for $b = 30$. Now assume $b \ge 78$, and let $p_1 < p_2$ be the two smallest odd primes not dividing $b$. If $p_2 \le 11$, then $p_1 \le 7$, so $p_1 p_2 \le 77 < b$. If $p_2 \ge 13$, then every prime $q' \le p_2 - 1$ divides $b p_1$ ($q' = 2 \mid b$, $q' = p_1 \mid p_1$, and all remaining primes below $p_2$ divide $b$ by minimality), so $P(p_2 - 1) \mid b p_1$. Applying (1) at $n = p_2 - 1 \ge 12$ yields $p_1^2 p_2 < p_2^3 < P(p_2 - 1) \le b p_1$, whence $p_1 p_2 < b$. In both cases (3) gives $D_{p_1}(b) \cap D_{p_2}(b) = \emptyset$, so at least one of $p_1, p_2$ avoids $a$. $\square$

*Proof of Theorem [1.4](#theorem-1-4)(1).* Suppose $(b, a) \ne (3, 1)$, $q \in (0, 1)$, $g$ is $1$-periodic, and $f_q(x) + \Delta_b g(x) \ge C$ on $\mathcal{C}_b(a)$. Whenever a prime $p \nmid b$ satisfies $a \notin D_p(b)$, the punctured grid $S_p = \{j/p : 1 \le j < p\}$ is $T_b$-invariant and contained in $\mathcal{C}_b(a)$, so averaging over $S_p$ annihilates $\Delta_b g$ and gives $C \le \frac{1}{p-1}\sum_{j=1}^{p-1} f_q(j/p) < 0$ by Lemma [5.1](#lemma-5-1)(1). We exhibit an invariant avoiding witness in every case:

- $(b, a) \in \{(3, 0), (3, 2)\}$ or odd $b \ge 5$ with $a \ne (b-1)/2$: $p = 2$ gives the fixed point $1/2 \in \mathcal{C}_b(a)$ (whose sole base $b$ digit is $(b-1)/2$).

- Odd $b \ge 5$ with $a = (b-1)/2$: Lemma [5.2](#lemma-5-2)(2) supplies an odd prime $p < b$ with $p \nmid b$ and $a \notin D_p(b)$.

- $b = 4$: the fixed points $1/3$ (base $4$ digit $1$) and $2/3$ (base $4$ digit $2$) satisfy $f_q(1/3) = f_q(2/3) = \frac{1}{2}(f_q(1/3) + f_q(2/3)) < 0$ by Lemma [5.1](#lemma-5-1)(1) for $p = 3$; at least one avoids $a$.

- $b = 6$: the fixed points $2/5$ (base $6$ digit $2$) and $3/5$ (base $6$ digit $3$) satisfy $f_q(2/5) = f_q(3/5) < 0$ by Lemma [5.1](#lemma-5-1)(2); at least one avoids $a$.

- Even $b \ge 8$: Lemma [5.2](#lemma-5-2)(4) supplies a prime $p \nmid b$ with $a \notin D_p(b)$.

In every case $C < 0$, completing the proof. $\square$

<a id="sec-5-2"></a>
### 5.2. Edge obstruction for prime $b - 1$ and certified base $4$ bandwidth $2$ lift

For multi-frequency radian Gaussians $F_{q,\mathbf{c}}$ of bandwidth $H = b - 2$ (strictly below the trigonometric strict bandwidth $b - 1$ of Theorem [1.1](#theorem-1-1)(1)), edge digits and interior digits diverge sharply.

*Proof of Theorem [1.4](#theorem-1-4)(2).* Let $p := b - 1$ be prime, $\mathbf{c} \in \mathbb{C}^{p-1}$, and $q \in (0, 1)$. Because $P_{\mathbf{c}}$ has mean zero and degree at most $p - 1$, exact $p$-point quadrature gives $\sum_{j=0}^{p-1} P_{\mathbf{c}}(j/p) = 0$. Write $A_p := 2\sum_{k \ge 1,\, p \nmid k} q^{k^2} > 0$ and $B_p := 2\sum_{k \ge 1,\, p \mid k} q^{k^2} > 0$. For $p \mid k$, $k^2 j / p \in \mathbb{Z}$ gives $P_{\mathbf{c}}(k^2 j / p) = P_{\mathbf{c}}(0)$; for $p \nmid k$, multiplication by $k^2$ permutes $\{1, \dots, p-1\} \pmod p$, so $\sum_{j=1}^{p-1} P_{\mathbf{c}}(k^2 j / p) = \sum_{j=1}^{p-1} P_{\mathbf{c}}(j/p) = -P_{\mathbf{c}}(0)$. Summing over $k \ge 1$ yields

$$
F_{q,\mathbf{c}}(0) = (A_p + B_p)\, P_{\mathbf{c}}(0), \qquad \frac{1}{p-1}\sum_{j=1}^{p-1} F_{q,\mathbf{c}}\!\left(\frac{j}{p}\right) = \left(B_p - \frac{A_p}{p-1}\right) P_{\mathbf{c}}(0).
$$

By Lemma [5.1](#lemma-5-1)(1), $B_p - \frac{A_p}{p-1} = \frac{1}{p-1}\sum_{j=1}^{p-1} f_q(j/p) < 0$, whereas $A_p + B_p > 0$. Hence the two quantities have opposite signs (or both vanish), forcing their minimum to be at most $0$. Because every point of $\{0, 1/p, \dots, (p-1)/p\}$ is fixed by $T_b$ and has base $b$ digit strictly below $b - 1$ (and by reflection above $0$ for $a = 0$), this blocks positive bandwidth $b - 2$ thresholds for both edge digits. $\square$

By contrast, for interior base $4$ digits $a \in \{1, 2\}$, the shifted $T_4$-invariant grid $\Gamma_1 = \{2/9, 5/9, 8/9\}$ does not contain $0$. Under the quadratic harmonics $k^2$ of $F_{q,\mathbf{c}}$: $k = 1$ and $k = 2$ ($4\Gamma_1 = \Gamma_1$) preserve $\Gamma_1$, whereas $k = 3$ satisfies $9\Gamma_1 \equiv 0 \pmod 1$, lifting the weak-zero grid onto $x = 0$ where $P_{4,1}(0) > 0$.

*Proof of Theorem [1.4](#theorem-1-4)(3).* Consider $a = 1$ ($I_1 = (1/4, 1/2)$) and the shifted coordinate $t := x - 2/9$ ($z := e(t)$). Set $c_1 := -\frac{49}{10} + 3\mathrm{i}$ and $c_2 := -\frac{7}{10} + \frac{43}{10}\mathrm{i}$, and define the degree $2$ trigonometric polynomial $P_{4,1}(x) := \operatorname{Re}(w_1 e(x) + w_2 e(2x))$ with weights

$$
w_1 := \alpha_1 e^{-4\pi\mathrm{i}/9}, \qquad w_2 := \alpha_2 e^{-8\pi\mathrm{i}/9},
$$

where $\alpha_1 := -\frac{1}{4}c_1 e^{-4\pi\mathrm{i}/3} + \frac{1}{2}c_1 - \frac{1}{4}\overline{c_2}$ and $\alpha_2 := -\frac{1}{8}c_2 e^{-8\pi\mathrm{i}/3} - \frac{1}{4}\overline{c_1} + \frac{3}{8}c_2$, together with the weak transfer function

$$
g_{4,1}(x) := \sin^2(3\pi t) - \frac{1}{4}\operatorname{Re}\bigl(c_1 e^{-4\pi\mathrm{i}/3} z\bigr) - \frac{1}{8}\operatorname{Re}\bigl(c_2 e^{-8\pi\mathrm{i}/3} z^2\bigr).
$$

Expanding $z(4x) = e(4t + 2/3) = e^{4\pi\mathrm{i}/3} z^4$ produces the exact algebraic identity

<a id="eq-5-2"></a>
$$
P_{4,1}(x) + g_{4,1}(4x) - g_{4,1}(x) = \sin^2\!\left(3\pi\left(x - \frac{2}{9}\right)\right) U\!\left(x - \frac{2}{9}\right), \tag{5.2}
$$

where $U(t)$ is the degree $9$ real trigonometric polynomial

$$
\begin{aligned}
U(t) &:= 3 + 6\cos(6\pi t) + 4\cos(12\pi t) + 2\cos(18\pi t) \\
&\quad - \frac{49}{10}\cos(2\pi t) - 3\sin(2\pi t) - \frac{7}{10}\cos(4\pi t) - \frac{43}{10}\sin(4\pi t) \\
&\quad - \frac{7}{20}\cos(10\pi t) - \frac{43}{20}\sin(10\pi t).
\end{aligned}
$$

To certify $U(x - 2/9) \ge 1/2$ for all $x$ with $y := \{x\} \notin (1/4, 1/2)$, set $c = \cos(\pi t)$, $s = \sin(\pi t)$ and write $20(U(t) - 1/2)$ as a homogeneous degree $18$ polynomial $\sum_{k=0}^{18} R_k c^{18-k} s^k$ with integer coefficients $R_k$ printed in Appendix [A](#sec-A). Put $R_{\mathrm{int}}(\xi) := \sum_{k=0}^{18} R_k \xi^k$ and $R_{\mathrm{rec}}(\eta) := \sum_{k=0}^{18} R_{18-k} \eta^k$. We partition $[0, 1) \setminus (1/4, 1/2)$ into three intervals:

- $y \in [0, 1/4]$ ($t = y - 2/9 \in [-2/9, 1/36]$) and $y \in (35/36, 1)$ (shifted by $-1$ to $t \in (-1/4, -2/9)$): here $\cos(\pi t) > 0$ and $\tan(\pi t) \in [-1, \tan(\pi/36)] \subseteq [-1, 11/125]$ (since $\sin(\pi/36) \le \pi/36$ and $\cos(\pi/36) \ge 1 - (\pi/36)^2/2$). Recursive de Casteljau Bernstein subdivision of $R_{\mathrm{int}}$ at depth $5$ ($32$ dyadic panels) certifies $R_{\mathrm{int}}(\xi) > 0$ on $[-1, 11/125]$.

- $y \in [1/2, 35/36]$ ($t = y - 2/9 \in [5/18, 3/4]$): here $\sin(\pi t) > 0$ and $\cot(\pi t) \in [-1, \cot(5\pi/18)] \subseteq [-1, 21/25]$ (since $\cot(5\pi/18) = \tan(2\pi/9) \le 0.643/0.766 < 21/25$ via degree $5$/$6$ Taylor bounds). Recursive de Casteljau subdivision of $R_{\mathrm{rec}}$ at depth $6$ ($64$ dyadic panels) certifies $R_{\mathrm{rec}}(\eta) > 0$ on $[-1, 21/25]$.

Hence $U(x - 2/9) \ge 1/2$ for every $x$ with $\{x\} \notin (1/4, 1/2)$. Evaluating [(5.2)](#eq-5-2) at $x = 0$ immediately gives $P_{4,1}(0) = \sin^2(-2\pi/3)\, U(-2/9) \ge \frac{3}{4}\cdot\frac{1}{2} = \frac{3}{8}$ (in fact $P_{4,1}(0) \approx 4.0094$).

Now specialize to $q = 1/10$ and define $G_{4,1}(x) := 2\bigl(q g_{4,1}(x) + q^4 g_{4,1}(4x)\bigr)$. From $|c_1| = \sqrt{33.01} \le 6$ and $|c_2| = \sqrt{18.98} \le 5$, the triangle inequality gives $|w_1| \le \frac{3}{4}|c_1| + \frac{1}{4}|c_2| \le 6$, $|w_2| \le \frac{1}{2}|c_2| + \frac{1}{4}|c_1| \le 4$, and hence $|P_{4,1}(y)| \le |w_1| + |w_2| \le 10$ for all $y \in \mathbb{R}$. For any $x \in \mathcal{C}_4(1)$, both $\{x\}$ and $\{4x\}$ avoid $(1/4, 1/2)$, so [(5.2)](#eq-5-2) and $U \ge 1/2$ give

$$
2q\bigl(P_{4,1}(x) + \Delta_4 g_{4,1}(x)\bigr) + 2q^4\bigl(P_{4,1}(4x) + \Delta_4 g_{4,1}(4x)\bigr) \ge q s^2,
$$

where $s := \sin(3\pi(x - 2/9))$. At $k = 3$ ($q^9 = 10^{-9}$), since $9x = 9(x - 2/9) + 2$, we have $e(9hx) - 1 = e(9h(x-2/9)) - 1$ with $|e(9h(x-2/9)) - 1| = 2|\sin(9\pi h(x-2/9))|$. Using $|\sin(9\pi(x-2/9))| = |3s - 4s^3| \le 3|s|$ and $|\sin(18\pi(x-2/9))| = 2|\sin(9\pi(x-2/9))\cos(9\pi(x-2/9))| \le 6|s|$, we obtain the explicit Lipschitz bound

$$
\bigl|P_{4,1}(9x) - P_{4,1}(0)\bigr| \le |w_1|\cdot 6|s| + |w_2|\cdot 12|s| \le (36 + 48)|s| = 84|s|.
$$

Meanwhile, the tail $k \ge 4$ satisfies $\bigl|2\sum_{k \ge 4} q^{k^2} P_{4,1}(k^2 x)\bigr| \le 20 q^{16}/(1-q) = \frac{200}{9}\cdot 10^{-16}$, and the tail $k \ge 3$ satisfies $\bigl|2\sum_{k \ge 3} q^{k^2} P_{4,1}(k^2 x)\bigr| \le 20 q^9/(1-q) = \frac{200}{9}\cdot 10^{-9}$. Splitting on $|s|$:

- If $|s| \le 1/500$, then $P_{4,1}(9x) \ge \frac{3}{8} - \frac{84}{500} = \frac{207}{1000} > \frac{1}{5}$, so $2 q^9 P_{4,1}(9x) - \frac{200}{9}\cdot 10^{-16} \ge \frac{2}{5}\cdot 10^{-9} - \frac{1}{5}\cdot 10^{-9} = \frac{1}{5}\cdot 10^{-9}$ while the $k = 1, 2$ sum is nonnegative.

- If $|s| > 1/500$, then $q s^2 > \frac{1}{10}\cdot\frac{1}{250000} = 4\cdot 10^{-7}$, overwhelming the entire $k \ge 3$ tail $\frac{200}{9}\cdot 10^{-9} < 2.3\cdot 10^{-8}$ and leaving $> \frac{1}{5}\cdot 10^{-9}$.

In both cases $F_{1/10,\mathbf{w}_1}(x) + G_{4,1}(4x) - G_{4,1}(x) \ge \frac{1}{5}\cdot 10^{-9}$ for all $x \in \mathcal{C}_4(1)$. Finally, the reflection $x \mapsto -x$ maps $\mathcal{C}_4(2)$ onto $\mathcal{C}_4(1)$ and conjugates $\mathbf{w}_1 \mapsto \mathbf{w}_2 = \overline{\mathbf{w}_1}$, transferring the identical lower bound $\frac{1}{5}\cdot 10^{-9}$ with transfer function $G_{4,2}(x) := G_{4,1}(-x)$ to every $x \in \mathcal{C}_4(2)$. $\square$

<a id="sec-5-3"></a>
### 5.3. Universal all-base $1/(b-1)$ Wiener-algebra ceiling

We complete Section [5](#sec-5) by proving Theorem [1.4](#theorem-1-4)(4): regardless of bandwidth or complex phases, no coboundary certificate on $\mathcal{C}_b(a)$ can exceed $1/(b-1)$ times the Wiener-algebra norm of the observable.

*Proof of Theorem [1.4](#theorem-1-4)(4).* Fix $b \ge 3$ and $0 \le a < b$. For each $M \ge 1$, let $\mu_{b,M,a}$ be the uniform probability measure on the $(b - 1)^M$ periodic points

$$
x(\omega) := \frac{1}{b^M - 1}\sum_{j=0}^{M-1} \omega_j b^{M - 1 - j}, \qquad \omega \in \bigl(\{0, \dots, b-1\} \setminus \{a\}\bigr)^M.
$$

Cyclic rotation of $\omega$ corresponds to $T_b$, so $\mu_{b,M,a}$ is $T_b$-invariant and supported in $\mathcal{C}_b(a)$. Fix any frequency $h \ge 1$ and write $h = b^r m$ with $b \nmid m$. For $M > r$, comparing $x(\omega)$ with the $b^M$-denominator point $\tilde{x}(\omega) := \frac{1}{b^M}\sum_{j=0}^{M-1} \omega_j b^{M-1-j}$ gives $|x(\omega) - \tilde{x}(\omega)| \le 1/(b^M - 1)$, so $|e(h x(\omega)) - e(h \tilde{x}(\omega))| \le \frac{2\pi h}{b^M - 1}$. Averaging $e(h\tilde{x}(\omega))$ over all $(b-1)^M$ words factorizes into a product of $M$ independent digit sums:

$$
\frac{1}{(b-1)^M}\sum_{\omega} e(h\tilde{x}(\omega)) = \prod_{j=0}^{M-1} \left(\frac{1}{b-1}\sum_{\substack{0 \le d < b \\ d \ne a}} e\!\left(\frac{m d}{b^{j + 1 - r}}\right)\right).
$$

Every factor has modulus at most $1$ by the triangle inequality, and the single factor at index $j = r$ has exact modulus $\frac{1}{b-1}$ by [(2.2)](#eq-2-2). Hence for every $\varepsilon > 0$ and all sufficiently large $M$,

$$
\left|\int_{\mathbb{T}} e(hx)\,d\mu_{b,M,a}(x)\right| \le \frac{1}{b - 1} + \varepsilon.
$$

Now integrate the assumed coboundary inequality $\sum_{h \in S}\operatorname{Re}(c_h e(hx)) + \Delta_b g(x) \ge C$ against $\mu_{b,M,a}$. The coboundary integral vanishes identically by $T_b$-invariance, yielding

$$
C \le \sum_{h \in S} |c_h| \left|\int_{\mathbb{T}} e(hx)\,d\mu_{b,M,a}(x)\right| \le \left(\frac{1}{b - 1} + \varepsilon\right)\sum_{h \in S} |c_h|
$$

for all sufficiently large $M$. Letting $\varepsilon \downarrow 0$ proves $C \le \frac{1}{b-1}\sum_{h \in S} |c_h|$. $\square$

<a id="sec-6"></a>
## 6. Archimedean Theta-Renormalization and Natural-Boundary Obstructions

Sections [2](#sec-2)–[5](#sec-5) establish that the $\pi$-free-summand radian Gauss sum $\Theta(2\cdot 3^n; \lambda)$ encodes a sharp Cantor recurrence criterion: proving $\liminf_{N\to\infty}\frac{1}{N}\sum_{n<N} \operatorname{Re}(\Theta(2\cdot 3^n; 1/30) - 1) < B(e^{-\pi^2/30}) = 0.2484755\ldots$ would unconditionally force digit $1$ to recur infinitely often in the ternary expansion of $\pi$. Why do standard archimedean exponential-sum tools fall short of crossing $B(e^{-\pi^2\lambda})$? This section proves Theorem [1.5](#theorem-1-5).

<a id="sec-6-1"></a>
### 6.1. One-step $\Gamma_\theta$ horocycle collapse and bounded reduction depth

Let $\theta_3(0; \tau) := \sum_{m \in \mathbb{Z}} e^{\mathrm{i}\pi \tau m^2}$ ($\tau \in \mathbb{H}$) and $\Gamma_\theta := \langle S, T^2 \rangle \subset \mathrm{SL}_2(\mathbb{Z})$ ($S\tau = -1/\tau$, $T^2\tau = \tau + 2$), with fundamental domain $\mathcal{F}_\theta = \{\tau \in \mathbb{H} : |\operatorname{Re}\tau| \le 1,\; |\tau| \ge 1\}$. Rewriting [(1.2)](#eq-1-2) at $M_n = 2\cdot 3^n$ gives

$$
\Theta(2\cdot 3^n; \lambda) = \frac{e^{\mathrm{i}\pi/4}}{\sqrt{2\pi\cdot 3^n}}\,\theta_3\bigl(0;\, \tau_n(\lambda)\bigr), \qquad \tau_n(\lambda) = -\frac{1}{2\pi\cdot 3^n} + \frac{\mathrm{i}\lambda}{4\pi\cdot 9^n}.
$$

*Proof of Theorem [1.5](#theorem-1-5)(1).* Set $k_n := \lfloor 3^n \pi + \frac{1}{2}\rfloor \in \mathbb{Z}$, $\langle t \rangle := t - \lfloor t + \frac{1}{2}\rfloor \in [-1/2, 1/2)$, and $\gamma_n := T^{-2k_n} S \in \Gamma_\theta$. Direct complex inversion gives

$$
\tilde{\tau}_n(\lambda) := \gamma_n \cdot \tau_n(\lambda) = -\frac{1}{\tau_n(\lambda)} - 2k_n = \frac{2\pi\cdot 3^n + \mathrm{i}\pi\lambda}{1 + \lambda^2/(4\cdot 9^n)} - 2k_n = 2\langle 3^n\pi\rangle + \mathrm{i}\pi\lambda + \varepsilon_n,
$$

with $|\varepsilon_n| \le \frac{\pi\lambda^2}{2\cdot 3^n} + \frac{\pi\lambda^3}{4\cdot 9^n} = O_\lambda(3^{-n})$. Applying Jacobi's theta transformation $\theta_3(0; \tau) = (-\mathrm{i}\tau)^{-1/2}\theta_3(0; -1/\tau)$ together with $2$-periodicity $\theta_3(0; \tau + 2) = \theta_3(0; \tau)$ yields the exact identity

$$
\Theta(2\cdot 3^n; \lambda) = \left(1 - \frac{\mathrm{i}\lambda}{2\cdot 3^n}\right)^{-1/2} \theta_3\bigl(0;\, \tilde{\tau}_n(\lambda)\bigr).
$$

Now define one *$\Gamma_\theta$-reduction step* on a point $\tau = u + \mathrm{i} y \in \mathbb{H}$ with $|u| \le 1$ and $|\tau| < 1$ as $\tau \mapsto T^{-2m} S\tau = -1/\tau - 2m$, where $m \in \mathbb{Z}$ is chosen so that $\operatorname{Re}(-1/\tau) - 2m \in [-1, 1]$, breaking odd-integer ties $\operatorname{Re}(-1/\tau) \in 2\mathbb{Z} + 1$ canonically by picking the admissible $m$ of smallest absolute value (so $m = 0$ on $[-1, 1]$, $m = -1$ on $[-3, -1)$, $m = +1$ on $(1, 3]$, and $|m| \ge 2$ precisely when $|\operatorname{Re}(-1/\tau)| > 3$), halting once $|\tau| \ge 1$ (so $\tau \in \mathcal{F}_\theta$). We prove by strong induction on $\lfloor 1/(2y)\rfloor \in \mathbb{N}$ that the total number $K(\tau)$ of reduction steps satisfies $K(\tau) \le \lfloor 1/(2y)\rfloor + 1$:

- *Case $m = 0$:* $|\tau_1| = |-1/\tau| = 1/|\tau| > 1$, so the algorithm halts in $1 \le \lfloor 1/(2y)\rfloor + 1$ step.

- *Case $|m| \ge 2$:* By our tie-breaking rule, $|\operatorname{Re}(-1/\tau)| = \frac{|u|}{u^2+y^2} > 3$ holds strictly, which forces both $3 < \frac{1}{2y}$ (so $y < 1/6$) and $u^2 + y^2 < |u|/3 \le 1/3$. Thus $y_1 = \frac{y}{u^2+y^2} > 3y$, giving $\frac{1}{2y} - \frac{1}{2y_1} > \frac{1}{3y} > 2$, hence $\lfloor \frac{1}{2y_1}\rfloor \le \lfloor \frac{1}{2y}\rfloor - 2$. By induction, $K(\tau) = 1 + K(\tau_1) \le 1 + (\lfloor \frac{1}{2y_1}\rfloor + 1) \le \lfloor \frac{1}{2y}\rfloor$.

- *Case $m = -1$ (and symmetrically $m = +1$ via $\tau \mapsto -\bar{\tau}$):* Consider the maximal consecutive run of $r \ge 1$ steps with $m = -1$, yielding $\tau_k = (T^2 S)^k \tau$ ($0 \le k \le r$). In the cusp-1 coordinate $w(\tau) := -1/(\tau - 1) = a + \mathrm{i} b$, we have $w(T^2 S\tau) = w(\tau) - 1$, so $w(\tau_k) = (a_0 - k) + \mathrm{i} b$ with fixed $b = \frac{y}{(1-u)^2+y^2} > 0$ and $a_0 = \frac{1-u}{(1-u)^2+y^2} \le \frac{1}{2y}$. Since $\tau_k = 1 - 1/w_k$ implies $-\frac{1}{\tau_k} = -1 - \frac{1}{w_k - 1}$, the strict condition $\operatorname{Re}(-1/\tau_k) < -1$ is equivalent to $a_k > 1$. Therefore $a_0 - (r-1) > 1$, forcing $r < a_0 \le \frac{1}{2y}$. At the exit $\tau_r = u_r + \mathrm{i} y_r$ ($a_r = a_0 - r$, $|\tau_r|^2 = 1 + \frac{1-2a_r}{a_r^2+b^2}$, $y_r = \frac{b}{a_r^2+b^2}$):
  (a) If $a_r \le 1/2$, then $|\tau_r| \ge 1$ and the algorithm halts in $r < \frac{1}{2y}$ steps.
  (b) If $a_r \in (1/2, 1]$ and $u_r \ge 0$, then $a_r \le 1$ gives $\operatorname{Re}(-1/\tau_r) \in [-1, 0]$, so $m_r = 0$ (even at the tie $a_r = 1$) and one final step halts in $r + 1 < \frac{1}{2y} + 1$ steps (hence $\le \lfloor \frac{1}{2y}\rfloor + 1$).
  (c) If $a_r \in (1/2, 1]$ and $u_r < 0$, then $u_r = 1 - \frac{a_r}{a_r^2+b^2} < 0$ gives $b^2 < a_r(1-a_r) \le 1/4$ ($b < 1/2$), whence $\frac{1}{2y} - \frac{1}{2y_r} = \frac{a_0^2 - a_r^2}{2b} = \frac{(2a_r+r)r}{2b} > (1+r)r \ge r + 1$.
  (d) If $a_r > 1$, the run exited because $\operatorname{Re}(-1/\tau_r) < -3$ strictly (since $-3$ selects $m = -1$), so $\frac{1}{2b} \ge \frac{a_r - 1}{(a_r-1)^2+b^2} > 2$, whence $\frac{1}{2y} - \frac{1}{2y_r} = \frac{(2a_r+r)r}{2b} > 2(2+r)r > r + 1$.
  In both continuing subcases (c)–(d), $\lfloor \frac{1}{2y_r}\rfloor \le \lfloor \frac{1}{2y}\rfloor - r - 1$, so induction gives $K(\tau) = r + K(\tau_r) \le r + (\lfloor \frac{1}{2y_r}\rfloor + 1) \le \lfloor \frac{1}{2y}\rfloor$.

Unlike classical quadratic Weyl sums at vanishing height $\operatorname{Im}\tau = 1/N^2 \downarrow 0$ (Hardy–Littlewood [[22](#ref-hardy-littlewood1914-I), [23](#ref-hardy-littlewood1914-II)], Fiedler–Jurkat–Körner [[19](#ref-fiedler-jurkat-korner1977)], Fedotov–Klopp [[16](#ref-fedotov-klopp2012)], Cellarosi–Marklof [[13](#ref-cellarosi-marklof2016)]), where $\Gamma_\theta$-reduction climbs across $\Theta(\log N)$ steps, here a single giant partial quotient places the centered post-collapse point $\hat{\tau}_n(\lambda) := T^{-2\tilde{k}_n} S\tau_n(\lambda) = T^{2(k_n - \tilde{k}_n)}\tilde{\tau}_n(\lambda)$ (where $\tilde{k}_n := \lfloor \frac{1}{2}\operatorname{Re}(-1/\tau_n(\lambda)) + \frac{1}{2}\rfloor$, combining the initial inversion and $2\mathbb{Z}$-centering into one initial collapse step that preserves $\theta_3(0;\cdot)$ and $y = \operatorname{Im}\hat{\tau}_n = \operatorname{Im}\tilde{\tau}_n$) inside $|\operatorname{Re}\tau| \le 1$ at height $y = \pi\lambda + O_\lambda(3^{-n})$. At $\lambda = 1/30$, $|\varepsilon_n| \le \frac{\pi}{1800\cdot 3^n} + \frac{\pi}{108000\cdot 9^n} < 0.0006$ for every $n \ge 1$, so $\frac{1}{2y} < \frac{1}{2(\pi/30 - 0.0006)} < 4.81 < 5$, proving that reducing $\hat{\tau}_n(1/30)$ into $\mathcal{F}_\theta$ takes $K(\hat{\tau}_n(1/30)) \le 4 + 1 = 5$ subsequent steps for all $n \ge 1$. Finally, the geodesic flow $g_t = \mathrm{diag}(e^{t/2}, e^{-t/2})$ satisfies $g_{-\log 3}\cdot \tau_n(\lambda) = \tau_{n+1}(3\lambda)$, so stepping $n \mapsto n + 1$ at fixed $\lambda$ composes geodesic flow with a non-conformal height pullback $3\pi\lambda \mapsto \pi\lambda$, reproducing $T_3$ on the fixed horocycle $H_{\pi\lambda}$. $\square$

<a id="sec-6-2"></a>
### 6.2. Smooth-chirp, phase-continuity, and natural-boundary obstructions

*Proof of Theorem [1.5](#theorem-1-5)(2).* Fix any real number $x \in \mathbb{R}$ and set $\delta_n(x) := \frac{2}{\pi}\langle 3^n(x - \pi)\rangle \in [-1/\pi, 1/\pi]$. Writing $\zeta_n := \frac{\mathrm{i}}{M_n} + \frac{\lambda - \mathrm{i}\delta_n(x)}{M_n^2} = \frac{\mathrm{i}}{M_n}\bigl(1 - \frac{\delta_n(x) + \mathrm{i}\lambda}{M_n}\bigr)$, we have $\operatorname{Re}\zeta_n = \lambda/M_n^2 > 0$, so Poisson summation yields

$$
\Theta\bigl(M_n;\, \lambda - \mathrm{i}\delta_n(x)\bigr) = \left(1 - \frac{\delta_n(x) + \mathrm{i}\lambda}{M_n}\right)^{-1/2} \sum_{k \in \mathbb{Z}} \exp\!\left(-\frac{\pi^2 k^2}{\zeta_n}\right).
$$

Expanding $-\pi^2 k^2/\zeta_n = \mathrm{i}\pi^2 M_n k^2 + \mathrm{i}\pi^2 \delta_n(x) k^2 - \pi^2\lambda k^2 + O_\lambda(k^2/M_n)$ and substituting $\pi^2 M_n = 2\pi\cdot 3^n \pi$ and $\pi^2 \delta_n(x) = 2\pi\langle 3^n(x - \pi)\rangle$ gives $\exp(\mathrm{i}\pi^2(M_n + \delta_n(x))k^2) = e(k^2\cdot 3^n x)$, proving the chirp transport identity up to $O_\lambda(3^{-n})$.

Now drop all $n$-dependence in the amplitude and introduce a constant real phase factor $\alpha > 0$:

$$
\begin{aligned}
\Theta^{(\alpha)}(M_n; \lambda)
&:= \frac{e^{\mathrm{i}\pi/4}}{\sqrt{\pi M_n/\alpha}} \sum_{m \in \mathbb{Z}} \exp\!\left(-\frac{\mathrm{i}\alpha m^2}{M_n} - \frac{\lambda\alpha^2 m^2}{M_n^2}\right) \\
&= \sum_{k \in \mathbb{Z}} e^{-\pi^2\lambda k^2} e\!\left(k^2\cdot 3^n\frac{\pi}{\alpha}\right) + O_{\lambda,\alpha}(3^{-n}).
\end{aligned}
$$

Fix any $\varepsilon \in (0, 1)$, and choose $n_0 \in \mathbb{Z}_{\ge 1}$ and $r \in \mathbb{Z}_{\ge 1}$ such that the closed ternary cylinder $J_{n_0, r} := [r/3^{n_0}, (r + 1)/3^{n_0}]$ lies inside $(\pi/(1+\varepsilon), \pi/(1-\varepsilon))$. Push the middle-thirds Cantor–Lebesgue measure $\mu_{\mathrm{Cantor}}$ forward along the affine map $\phi_{n_0, r}(y) := (r + y)/3^{n_0}$ to obtain a compactly supported probability measure $\nu_{n_0, r} := (\phi_{n_0, r})_* \mu_{\mathrm{Cantor}}$ on $J_{n_0, r}$. Because affine scaling multiplies radii by $3^{-n_0}$, $\nu_{n_0, r}$ is Ahlfors $\alpha_0$-regular with $\alpha_0 = \log_3 2 > 0$. By Lemma [2.3](#lemma-2-3), $\nu_{n_0, r}$-almost every $x \in J_{n_0, r}$ is transcendental and satisfies all two-sided Ridout inequalities [(2.4)](#eq-2-4). Since $\nu_{n_0, r}$ is nonatomic, this full-measure subset of $\operatorname{supp}(\nu_{n_0, r})$ is uncountable. Moreover, every point $x = (r + y)/3^{n_0}$ ($y \in \mathcal{C}_3(1)$) satisfies $\{3^n x\} = \{3^{n - n_0} y\} \notin (1/3, 2/3)$ for all $n \ge n_0$, so $x$ eventually omits ternary digit $1$, while $\alpha := \pi/x \in (1 - \varepsilon, 1 + \varepsilon)$. Applying Theorem [1.2](#theorem-1-2)(2) to the tail $n \ge n_0$ of $3^n x$ yields

$$
\liminf_{N\to\infty} \operatorname{Re}\left(\frac{1}{N}\sum_{n=0}^{N-1} \Theta^{(\alpha)}(2\cdot 3^n; \lambda) - 1\right) \ge B(e^{-\pi^2\lambda}) \qquad \text{for all } \lambda \in [0.03273, 0.03356].
$$

Every archimedean method whose hypotheses depend only on derivative sizes or curvature uniformly over $\alpha \in [1-\varepsilon, 1+\varepsilon]$—including Weyl differencing, van der Corput bounds, exponent pairs, and Bourgain–Demeter $\ell^2$-decoupling [[4](#ref-bourgain-demeter2015)]—must respect these counterexamples and therefore cannot cross $B(e^{-\pi^2\lambda})$ without arithmetic input specific to $\alpha = 1$. $\square$

*Proof of Theorem [1.5](#theorem-1-5)(3).* Fix an integer base $b \ge 2$ and any real $h > 0$ with $h\pi \notin \mathbb{Q}$ (in particular, any integer $h \in \mathbb{Z}_{\ge 1}$, since $\pi$ is irrational). Put $p_0 := \pi^2/10$ and $r_\ell := e^{-p_0(\ell^2 - 1)}$, and define $\Phi(z) := \sum_{\ell=1}^{\infty} r_\ell z^{\ell^2}$ and $F(u) := \sum_{\ell=1}^{\infty} r_\ell T_{\ell^2}(u)$. By Poisson summation as in Theorem [1.5](#theorem-1-5)(1), the sequence $A_n := \Theta(2h b^n; 1/10) - 1$ satisfies $A_n = 2e^{-p_0}\Phi(e(hb^n\pi)) + \epsilon_n$ with $\epsilon_n = O_h(b^{-n})$. Since $\|T_k'\|_{[-1,1]} \le k^2$, we have

$$
\|F' - 1\|_{[-1,1]} \le \sum_{\ell=2}^{\infty} \ell^4 r_\ell = 0.858627\ldots < 0.86, \qquad \sum_{\ell=2}^{\infty} \ell^2 r_\ell < 0.22 < 1,
$$

so both $\Phi$ (on the unit circle $\mathbb{S}^1$) and $F$ (on $[-1, 1]$) are strictly injective, separating distinct points and distinct real parts respectively.

Let $\Omega \subset \mathbb{S}^1$ be the $\omega$-limit set of $z_n := e(h b^n \pi)$; because $z_{n+1} = z_n^b$, $\Omega$ is compact and forward-invariant under $z \mapsto z^b$. Because $h\pi$ is irrational, its base $b$ expansion is not eventually periodic; therefore, for each word length $k$, the graph of recurrent length $k$ digit words cannot have every vertex of indegree $1$, so some recurrent $k$-word has two distinct recurrent predecessor digits. Compactness yields a pair of distinct points $u \ne v$ in $\Omega$ satisfying $u^b = v^b$. For the complex series $\sum A_n z^n$, $u \ne v$ already separates $\Phi(u) \ne \Phi(v)$. For the real-part series $\sum (\operatorname{Re} A_n) z^n$, if $\operatorname{Re} u \ne \operatorname{Re} v$ we keep $(u, v)$; otherwise $v = \bar{u}$ with $u \notin \mathbb{R}$ ($\operatorname{Re} u \in (-1, 1)$), forcing $u^b = \overline{u^b} \in \{+1, -1\}$. Forward-invariance of $\Omega$ places $u^b \in \Omega$ and $u^{b^2} \in \Omega$, yielding two points in $\Omega$ with identical $b$-th power and distinct real parts in every subcase:

- if $u^b = +1$, take $u$ and $+1$ (both map to $+1$, with $\operatorname{Re} u < 1 = \operatorname{Re}(+1)$);

- if $u^b = -1$ and $b$ is odd, take $u$ and $-1$ (both map to $-1 = (-1)^b$, with $\operatorname{Re} u > -1 = \operatorname{Re}(-1)$);

- if $u^b = -1$ and $b$ is even, take $-1$ and $+1 = (-1)^b$ (both map to $+1$, with $\operatorname{Re}(-1) = -1 < 1 = \operatorname{Re}(+1)$).

Call the resulting pair $(w_0, \tilde{w}_0) \in \Omega^2$, with $w_0^b = \tilde{w}_0^b$ and $\operatorname{Re} w_0 \ne \operatorname{Re} \tilde{w}_0$. Picking subsequences $n_j, \tilde{n}_j \to \infty$ with $z_{n_j} \to w_0$ and $z_{\tilde{n}_j} \to \tilde{w}_0$ and passing to further subsequences so that $z_{n_j + k}$ and $z_{\tilde{n}_j + k}$ converge for every $k \in \mathbb{Z}$, continuity of $z \mapsto z^b$ ensures $z_{n_j + k} \to w_0^{b^k} = \tilde{w}_0^{b^k} \leftarrow z_{\tilde{n}_j + k}$ for every $k \ge 1$. Because $\epsilon_n \to 0$ vanishes in all right limits while $\Phi$ and $F$ separate the $k = 0$ values, both $(A_n)$ and $(\operatorname{Re} A_n)$ possess two bi-infinite right limits agreeing at every index $k \ge 1$ and differing at $k = 0$. By the Breuer–Simon right-limit theorem [[9](#ref-breuer-simon2011), Theorems 2.3 and 3.1], $|z| = 1$ is a strong natural boundary for both $\sum_{n \ge 0} A_n z^n$ and $\sum_{n \ge 0}(\operatorname{Re} A_n) z^n$. $\square$

**Remark (Verification alignment).** The repository accompanying this manuscript formalizes $72$ public endpoints in `lean/Main.lean` (Lean 4.36.0, zero `sorry`, zero `native_decide`, zero custom axioms; cold-built and kernel-replayed against `propext`, `Classical.choice`, and `Quot.sound`), with the following exact correspondence:

- `CoboundaryBandwidth.lean` ($8$ declarations): Lemmas [2.1](#lemma-2-1)–[2.2](#lemma-2-2), Theorem [1.1](#theorem-1-1)(1), identity [(2.2)](#eq-2-2), and nonnegativity and grid vanishing of $Q_b$ in Theorem [1.1](#theorem-1-1)(2). The superlogarithmic drift under [(2.3)](#eq-2-3), Lemma [2.3](#lemma-2-3), and the degree $b - 3$ Ahlfors-regular obstruction are proved on paper in Section [2.3](#sec-2-3).

- `GaussianOptimum.lean` ($26$ declarations): Lemmas [3.1](#lemma-3-1)–[3.3](#lemma-3-3), Theorem [1.2](#theorem-1-2)(1) (where Lean's eight-panel certificate proves $A_{12}(u) \ge 1$, while the paper's sharp evaluation of the same coefficients in Appendix [A](#sec-A) gives $593/320$), and the fixed-*q* Gaussian coboundary inequality [(1.6)](#eq-1-6) and finite-orbit Birkhoff lower bound of Theorem [1.2](#theorem-1-2)(2) using the exact rational reference polynomial $V_{\mathrm{ref}}$ and panel splits documented in Appendix [A](#sec-A). Uniqueness of the minimizing measure $\mu_{\mathcal{O}_{0022}}$ follows by integration on paper; the parameter-peak values $q_*$ and $q_{\mathrm{tr}}$ are numerical observations.

- `TwoSaddleAndNorms.lean` ($21$ declarations): independent de Casteljau verification of Theorem [1.2](#theorem-1-2)(1), Proposition [4.1](#proposition-4-1), and Theorem [1.3](#theorem-1-3); the audited declaration `l1_cantor_ceiling_finite` proves the unconditional weak inequality in part (1). The mixed-measure remark in Section [4.2](#sec-4-2) is proved on paper.

- `AllBaseUniqueness.lean` ($17$ declarations): Lemmas [5.1](#lemma-5-1)–[5.2](#lemma-5-2) and Theorem [1.4](#theorem-1-4)(1)–(4), including the exact Weierstrass intervals and Lipschitz bound $84|s|$ of Section [5.2](#sec-5-2).

- Section [6](#sec-6) (Theorem [1.5](#theorem-1-5)) is proved completely on paper and has no Lean endpoints.

<a id="sec-A"></a>
## Appendix A. Explicit Polynomial Certificates and Bernstein Panel Data

This appendix records the exact integer polynomial coefficients and panel-by-panel Bernstein certification data used in Sections [3](#sec-3) and [5.2](#sec-5-2), matching the polynomials and panel splits in `GaussianOptimum.lean` and `AllBaseUniqueness.lean` identically (Lean certifies $A_{12}(u) \ge 1$ on these panels, whereas evaluating the same exact coefficients below gives the sharper bound $593/320$). Every entry can be checked independently in exact rational arithmetic.

<a id="sec-A-1"></a>
### A.1. Two-saddle quotient $5 A_{12}(u)$ and Gaussian reference polynomial $200000 V_{\mathrm{ref}}(u)$

In Theorem [1.2](#theorem-1-2)(1), the scaled quotient $5 A_{12}(u) \in \mathbb{Z}[u]$ in [(3.3)](#eq-3-3) has exact coefficients from $u^0$ to $u^{12}$:

$$
\begin{aligned}
5 A_{12}(u) &\longleftrightarrow (170,\; -1082,\; -142,\; 17687,\; 10136,\; -70352,\; -54392,\\
&\qquad\quad 118720,\; 104720,\; -91840,\; -87360,\; 26880,\; 26880).
\end{aligned}
$$

In Lemma [3.4](#lemma-3-4)(1) and Theorem [1.2](#theorem-1-2)(2), the mode quotients $20 R_1(u) = 20 R_3(u)$, $20 R_2(u)$, and $20 R_4(u)$ have exact integer coefficients (from $u^0$ upward):

$$
\begin{aligned}
20 R_1(u) &\longleftrightarrow (-5,\; 8,\; 44,\; 32,\; -32,\; -32), \\
20 R_2(u) &\longleftrightarrow (25,\; 12,\; -204,\; -192,\; 192,\; 192), \\
20 R_4(u) &\longleftrightarrow (25,\; -308,\; -1324,\; 7808,\; 12192,\; -45888,\; -51840, \\
&\qquad\quad 110080,\; 112640,\; -112640,\; -112640,\; 40960,\; 40960).
\end{aligned}
$$

With $P_0(u) = (2 + 14u + 55u^2)/100$ and the rational reference weights $w_1 = 721/500$, $w_2 = 27/50$, $w_3 = 21/200$, and $w_4 = 107/10000$, the scaled degree $14$ reference polynomial $200000 V_{\mathrm{ref}}(u) \in \mathbb{Z}[u]$ has exact integer coefficients from $u^0$ to $u^{14}$:

$$
\begin{aligned}
200000 V_{\mathrm{ref}}(u) &\longleftrightarrow (60325,\; -20396,\; 1789412,\; -17034304,\; 6886304, \\
&\qquad\quad 295247744,\; 141813120,\; -1184765440,\; -875371520, \\
&\qquad\quad 2000107520,\; 1734379520,\; -1543905280,\; -1459937280, \\
&\qquad\quad 450560000,\; 450560000).
\end{aligned}
$$

Table [4](#tab-4) lists the minimum normalized Bernstein coefficient $\min_{0 \le i \le d} B_i / (M q_0^d \binom{d}{i})$ on each of the eight uniform panels $[(-8 + 3j)/16, (-5 + 3j)/16]$ covering $[-1/2, 1]$ (exact rationals where terminating, and values rounded to six decimal places marked with $\approx$ otherwise), certifying $A_{12}(u) \ge 593/320$ and $V_{\mathrm{ref}}(u) \ge 27/100$. Table [5](#tab-5) records the exact panel splits and maximum normalized Bernstein magnitudes (exact rationals, with six-decimal rounded values where non-terminating) certifying $|R_1| \le 11/5$, $|R_2| \le 9/2$, and $|R_4| \le 54$.

<a id="tab-4"></a>

**Table 4.** Eight-panel minimum normalized Bernstein coefficients on $[-1/2, 1]$ for $A_{12}(u)$ and $V_{\mathrm{ref}}(u)$ (exact rationals where terminating; six-decimal rounded values marked $\approx$).

| Panel $j$ | Subinterval $[p_0/16, (p_0+3)/16]$ | $\min$ Bern. of $A_{12}$ ($\ge \frac{593}{320}$) | $\min$ Bern. of $V_{\mathrm{ref}}$ ($\ge \frac{27}{100}$) |
| --- | --- | --- | --- |
| $0$ | $[-8/16, -5/16] = [-0.5000, -0.3125]$ | $253/80 = 3.162500$ | $3791/12500 = 0.303280 > 0.27$ |
| $1$ | $[-5/16, -2/16] = [-0.3125, -0.1250]$ | $\approx 37.384369$ | $\approx 0.589079 > 0.27$ |
| $2$ | $[-2/16, 1/16] = [-0.1250, 0.0625]$ | $\approx 21.244644$ | $\approx 0.296542 > 0.27$ |
| $3$ | $[1/16, 4/16] = [0.0625, 0.2500]$ | $\approx 11.690934$ | $\approx 0.311359 > 0.27$ |
| $4$ | $[4/16, 7/16] = [0.2500, 0.4375]$ | $\approx 26.602811$ | $\approx 0.869604 > 0.27$ |
| $5$ | $[7/16, 10/16] = [0.4375, 0.6250]$ | $\approx 65.979737$ | $\approx 7.627561 > 0.27$ |
| $6$ | $[10/16, 13/16] = [0.6250, 0.8125]$ | $\approx 3.983403$ | $\approx 0.679754 > 0.27$ |
| $7$ | $[13/16, 16/16] = [0.8125, 1.0000]$ | $593/320 = 1.853125$ | $\approx 0.275197 > 0.27$ |

<a id="tab-5"></a>

**Table 5.** Bernstein sup-norm panel splits for $R_1$, $R_2$, and $R_4$ on $[-1/2, 1]$ (exact rational maxima, with six-decimal rounded values for non-terminating decimals).

| Quotient | Panel Subinterval | $\max_i \lvert B_i\rvert/(M q_0^d \binom{d}{i})$ | Certified Bound |
| --- | --- | --- | --- |
| $R_1 = R_3$ | $[-1/2, 1]$ (1 panel) | $219/100 = 2.190000$ | $\lvert R_1(u)\rvert \le 11/5 = 2.2$ |
| $R_2$ | $[-1/2, 1/4]$ (left panel) | $1297/800 = 1.621250$ | $\lvert R_2(u)\rvert \le 9/2 = 4.5$ |
| $R_2$ | $[1/4, 1]$ (right panel) | $221/50 = 4.420000$ | $\lvert R_2(u)\rvert \le 9/2 = 4.5$ |
| $R_4$ | $[-1/2, 1/4]$ (left panel) | $9021/1760 \approx 5.125568$ | $\lvert R_4(u)\rvert \le 54$ |
| $R_4$ | $[1/4, 1]$ (right panel) | $93803/1760 \approx 53.297159$ | $\lvert R_4(u)\rvert \le 54$ |

<a id="sec-A-2"></a>
### A.2. Base $4$ Weierstrass polynomial $R_{\mathrm{int}}(\xi)$

In Theorem [1.4](#theorem-1-4)(3), expanding $20(U(t) - 1/2) = \sum_{k=0}^{18} R_k \cos^{18-k}(\pi t)\sin^k(\pi t)$ yields the exact degree $18$ integer polynomial $R_{\mathrm{int}}(\xi) = \sum_{k=0}^{18} R_k \xi^k$ with coefficients $(R_0, \dots, R_{18})$:

$$
\begin{aligned}
R_{\mathrm{int}}(\xi) &\longleftrightarrow (171,\; -894,\; -12203,\; 416,\; 139068,\; -952,\; -727276,\; -20480, \\
&\qquad\quad 1678842,\; -32996,\; -1799210,\; -10848,\; 796268,\; 8680, \\
&\qquad\quad -86908,\; 4544,\; 2995,\; -206,\; 61),
\end{aligned}
$$

and its reciprocal $R_{\mathrm{rec}}(\eta) := \sum_{k=0}^{18} R_{18-k} \eta^k$. Shifting $R_{\mathrm{int}}$ to $[-1, 11/125]$ and scaling by $9009 \cdot 125^{18}$ produces an integer degree $18$ Bernstein expansion whose $32$ dyadic panels at de Casteljau depth $5$ all have strictly positive coefficients; shifting $R_{\mathrm{rec}}$ to $[-1, 21/25]$ and scaling by $153153 \cdot 25^{18}$ produces an integer Bernstein expansion whose $64$ dyadic panels at depth $6$ all have strictly positive coefficients, certifying $U(x - 2/9) \ge 1/2$ for all $\{x\} \notin (1/4, 1/2)$.

<a id="sec-references"></a>
## References

<a id="ref-bernstein1912"></a>
1. S. Bernstein. Démonstration du théorème de Weierstrass fondée sur le calcul des probabilités. *Comm. Soc. Math. Kharkov (2)*, 13:1–2, 1912.

<a id="ref-bochi2019"></a>
2. Jairo Bochi. Ergodic optimization of Birkhoff averages and Lyapunov exponents. In Boyan Sirakov, Paulo Ney de Souza, and Marcelo Viana, editors, *Proceedings of the International Congress of Mathematicians (ICM 2018)*, volume III, pages 1825–1846. World Scientific, 2019. arXiv:1712.01612. [doi:10.1142/9789813272880_0119](https://doi.org/10.1142/9789813272880_0119)

<a id="ref-borel1909"></a>
3. Émile Borel. Les probabilités dénombrables et leurs applications arithmétiques. *Rend. Circ. Mat. Palermo*, 27(1):247–271, 1909. [doi:10.1007/BF03019651](https://doi.org/10.1007/BF03019651)

<a id="ref-bourgain-demeter2015"></a>
4. Jean Bourgain and Ciprian Demeter. The proof of the $l^2$ decoupling conjecture. *Ann. of Math. (2)*, 182(1):351–389, 2015. [doi:10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9)

<a id="ref-bousch2000"></a>
5. Thierry Bousch. Le poisson n'a pas d'arêtes. *Ann. Inst. H. Poincaré Probab. Statist.*, 36(4):489–508, 2000. [doi:10.1016/S0246-0203(00)00132-1](https://doi.org/10.1016/S0246-0203(00)00132-1)

<a id="ref-bousch2001"></a>
6. Thierry Bousch. La condition de Walters. *Ann. Sci. École Norm. Sup. (4)*, 34(2):287–311, 2001. [doi:10.1016/S0012-9593(00)01062-4](https://doi.org/10.1016/S0012-9593(00)01062-4)

<a id="ref-bousch2008"></a>
7. Thierry Bousch. Nouvelle preuve d'un théorème de Yuan et Hunt. *Bull. Soc. Math. France*, 136(2):227–242, 2008. [doi:10.24033/bsmf.2555](https://doi.org/10.24033/bsmf.2555)

<a id="ref-bousch-jenkinson2002"></a>
8. Thierry Bousch and Oliver Jenkinson. Cohomology classes of dynamically non-negative $C^k$ functions. *Invent. Math.*, 148(1):207–217, 2002. [doi:10.1007/s002220100194](https://doi.org/10.1007/s002220100194)

<a id="ref-breuer-simon2011"></a>
9. Jonathan Breuer and Barry Simon. Natural boundaries and spectral theory. *Adv. Math.*, 226(6):4902–4920, 2011. [doi:10.1016/j.aim.2010.12.019](https://doi.org/10.1016/j.aim.2010.12.019)

<a id="ref-broise-alamichel-parkkonen-paulin2019"></a>
10. Anne Broise-Alamichel, Jouni Parkkonen, and Frédéric Paulin. *Equidistribution and Counting Under Equilibrium States in Negative Curvature and Trees: Applications to Non-Archimedean Diophantine Approximation*. Volume 329 of *Progress in Mathematics*. Birkhäuser, Cham, 2019. [doi:10.1007/978-3-030-18315-8](https://doi.org/10.1007/978-3-030-18315-8)

<a id="ref-bugeaud2012"></a>
11. Yann Bugeaud. *Distribution Modulo One and Diophantine Approximation*. Volume 193 of *Cambridge Tracts in Mathematics*. Cambridge University Press, Cambridge, 2012. [doi:10.1017/CBO9781139017732](https://doi.org/10.1017/CBO9781139017732)

<a id="ref-cassels1959"></a>
12. J. W. S. Cassels. On a problem of Steinhaus about normal numbers. *Colloq. Math.*, 7(1):95–101, 1959. [doi:10.4064/cm-7-1-95-101](https://doi.org/10.4064/cm-7-1-95-101)

<a id="ref-cellarosi-marklof2016"></a>
13. Francesco Cellarosi and Jens Marklof. Quadratic Weyl sums, automorphic functions and invariance principles. *Proc. Lond. Math. Soc. (3)*, 113(6):775–828, 2016. [doi:10.1112/plms/pdw038](https://doi.org/10.1112/plms/pdw038)

<a id="ref-contreras2016"></a>
14. Gonzalo Contreras. Ground states are generically a periodic orbit. *Invent. Math.*, 205(2):383–412, 2016. [doi:10.1007/s00222-015-0638-0](https://doi.org/10.1007/s00222-015-0638-0)

<a id="ref-farouki2012"></a>
15. Rida T. Farouki. The Bernstein polynomial basis: A centennial retrospective. *Comput. Aided Geom. Design*, 29(6):379–419, 2012. [doi:10.1016/j.cagd.2012.03.001](https://doi.org/10.1016/j.cagd.2012.03.001)

<a id="ref-fedotov-klopp2012"></a>
16. Alexander Fedotov and Frédéric Klopp. An exact renormalization formula for Gaussian exponential sums and applications. *Amer. J. Math.*, 134(3):711–748, 2012. [doi:10.1353/ajm.2012.0016](https://doi.org/10.1353/ajm.2012.0016)

<a id="ref-fejer1904"></a>
17. Leopold Fejér. Untersuchungen über Fouriersche Reihen. *Math. Ann.*, 58(1–2):51–69, 1904. [doi:10.1007/BF01447779](https://doi.org/10.1007/BF01447779)

<a id="ref-fejer1916"></a>
18. Leopold Fejér. Über trigonometrische Polynome. *J. Reine Angew. Math.*, 146:53–82, 1916. [doi:10.1515/crll.1916.146.53](https://doi.org/10.1515/crll.1916.146.53)

<a id="ref-fiedler-jurkat-korner1977"></a>
19. H. Fiedler, W. Jurkat, and O. Körner. Asymptotic expansions of finite theta series. *Acta Arith.*, 32(2):129–146, 1977. [doi:10.4064/aa-32-2-129-146](https://doi.org/10.4064/aa-32-2-129-146)

<a id="ref-furstenberg1967"></a>
20. Harry Furstenberg. Disjointness in ergodic theory, minimal sets, and a problem in Diophantine approximation. *Math. Systems Theory*, 1(1):1–49, 1967. [doi:10.1007/BF01692494](https://doi.org/10.1007/BF01692494)

<a id="ref-garibaldi-lopes-thieullen2009"></a>
21. Eduardo Garibaldi, Artur O. Lopes, and Philippe Thieullen. On calibrated and separating sub-actions. *Bull. Braz. Math. Soc. (N.S.)*, 40(4):577–602, 2009. [doi:10.1007/s00574-009-0028-6](https://doi.org/10.1007/s00574-009-0028-6)

<a id="ref-hardy-littlewood1914-I"></a>
22. G. H. Hardy and J. E. Littlewood. Some problems of Diophantine approximation. I. The fractional part of $n^k\theta$. *Acta Math.*, 37:155–191, 1914. [doi:10.1007/BF02401833](https://doi.org/10.1007/BF02401833)

<a id="ref-hardy-littlewood1914-II"></a>
23. G. H. Hardy and J. E. Littlewood. Some problems of Diophantine approximation. II. The trigonometrical series associated with the elliptic $\vartheta$-functions. *Acta Math.*, 37:193–239, 1914. [doi:10.1007/BF02401834](https://doi.org/10.1007/BF02401834)

<a id="ref-jenkinson2006"></a>
24. Oliver Jenkinson. Ergodic optimization. *Discrete Contin. Dyn. Syst.*, 15(1):197–224, 2006. [doi:10.3934/dcds.2006.15.197](https://doi.org/10.3934/dcds.2006.15.197)

<a id="ref-jenkinson2019"></a>
25. Oliver Jenkinson. Ergodic optimization in dynamical systems. *Ergodic Theory Dynam. Systems*, 39(10):2593–2618, 2019. [doi:10.1017/etds.2017.142](https://doi.org/10.1017/etds.2017.142)

<a id="ref-kershner1936"></a>
26. Richard Kershner. On singular Fourier–Stieltjes transforms. *Amer. J. Math.*, 58(2):450–452, 1936. [doi:10.2307/2371053](https://doi.org/10.2307/2371053)

<a id="ref-lyons1995"></a>
27. Russell Lyons. Seventy years of Rajchman measures. In *Proceedings of the Conference in Honor of Jean-Pierre Kahane (Orsay, 1993)*, pages 363–377. CRC Press, 1995. Special issue of J. Fourier Anal. Appl. [doi:10.1201/9780429332838-22](https://doi.org/10.1201/9780429332838-22)

<a id="ref-mahler1984"></a>
28. Kurt Mahler. Some suggestions for further research. *Bull. Austral. Math. Soc.*, 29(1):101–108, 1984. [doi:10.1017/S0004972700021316](https://doi.org/10.1017/S0004972700021316)

<a id="ref-maynard2019"></a>
29. James Maynard. Primes with restricted digits. *Invent. Math.*, 217(1):127–218, 2019. [doi:10.1007/s00222-019-00865-6](https://doi.org/10.1007/s00222-019-00865-6)

<a id="ref-openai2026"></a>
30. OpenAI. The irrationality exponent of $\pi$ is $2$. Preprint, GitHub revision `3344da59991ed94f9ba711217b29c1d760badfa6`, September 24, 2026. [Link](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf)

<a id="ref-rosser-schoenfeld1962"></a>
31. J. Barkley Rosser and Lowell Schoenfeld. Approximate formulas for some functions of prime numbers. *Illinois J. Math.*, 6(1):64–94, 1962. [doi:10.1215/ijm/1255631807](https://doi.org/10.1215/ijm/1255631807)

<a id="ref-salem1943"></a>
32. Raphaël Salem. On some singular monotonic functions which are strictly increasing. *Trans. Amer. Math. Soc.*, 53(3):427–439, 1943. [doi:10.1090/S0002-9947-1943-0007929-6](https://doi.org/10.1090/S0002-9947-1943-0007929-6)

<a id="ref-schmidt1960"></a>
33. Wolfgang M. Schmidt. On normal numbers. *Pacific J. Math.*, 10(2):661–672, 1960. [doi:10.2140/pjm.1960.10.661](https://doi.org/10.2140/pjm.1960.10.661)

<a id="ref-stone1948-I"></a>
34. Marshall H. Stone. The generalized Weierstrass approximation theorem. *Math. Mag.*, 21(4):167–184, 1948. [doi:10.2307/3029750](https://doi.org/10.2307/3029750)

<a id="ref-stone1948-II"></a>
35. Marshall H. Stone. The generalized Weierstrass approximation theorem. *Math. Mag.*, 21(5):237–254, 1948. [doi:10.2307/3029337](https://doi.org/10.2307/3029337)

<a id="ref-vaaler1985"></a>
36. Jeffrey D. Vaaler. Some extremal functions in Fourier analysis. *Bull. Amer. Math. Soc. (N.S.)*, 12(2):183–216, 1985. [doi:10.1090/S0273-0979-1985-15349-2](https://doi.org/10.1090/S0273-0979-1985-15349-2)

<a id="ref-weyl1916"></a>
37. Hermann Weyl. Über die Gleichverteilung von Zahlen mod. Eins. *Math. Ann.*, 77(3):313–352, 1916. [doi:10.1007/BF01475864](https://doi.org/10.1007/BF01475864)

<a id="ref-yu2026-baseb"></a>
38. Yin-Kai Yu. The base-*b* irrationality exponent of $\pi$ is one. arXiv:2612.06532 [math.NT], version 1.2.1, December 2026. [doi:10.5281/zenodo.24798489](https://doi.org/10.5281/zenodo.24798489)

<a id="ref-yu2026-ridout"></a>
39. Yin-Kai Yu. Ridout's theorem for $\pi$. arXiv:2612.11441 [math.NT], version 1.1.0, December 2026. Online reader at [https://www.yykspace.com/pi-ridout-theorem/](https://www.yykspace.com/pi-ridout-theorem/). [Link](https://arxiv.org/abs/2612.11441)

<a id="ref-yuan-hunt1999"></a>
40. Guocheng Yuan and Brian R. Hunt. Optimal orbits of hyperbolic systems. *Nonlinearity*, 12(4):1207–1224, 1999. [doi:10.1088/0951-7715/12/4/325](https://doi.org/10.1088/0951-7715/12/4/325)
