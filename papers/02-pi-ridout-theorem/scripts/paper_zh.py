"""Chinese translation table for bilingual HTML export of paper/main.tex."""

ENV_KINDS_ZH = {
    "Theorem": "定理",
    "Proposition": "命题",
    "Lemma": "引理",
    "Corollary": "推论",
    "Remark": "注记",
    "Proof": "证明",
}

ZH_MAP = {
    # Abstract & Intro
    r"How much structure in the base-$b$ digits of $\pi$ follows from optimal rational approximation, and where do Diophantine methods meet a barrier before normality? Writing $s_S(n) = \prod_{\ell \in S} \ell^{v_\ell(n)}$ for the largest divisor of $n \ge 1$ supported on a finite prime set $S$, we first establish Ridout's theorem for $\pi$: for every pair of finite prime sets $P, D$ and every $\varepsilon > 0$,":
    r"从最优有理逼近出发，究竟能对圆周率 $\pi$ 的 $b$ 进制数字结构推出多少刚性规律，而丢番图方法又会在何处止步于正规性猜想之前？对正整数 $n \ge 1$ 与有限素数集 $S$，记 $s_S(n) = \prod_{\ell \in S} \ell^{v_\ell(n)}$ 为 $n$ 中素因子全属于 $S$ 的最大因子。本文首先建立 $\pi$ 的完整 Ridout 定理：对任意有限素数集 $P, D$ 及任意 $\varepsilon > 0$，",

    r"holds for all sufficiently large integers $q$ and all nonzero integers $p$, including unreduced fractions and overlapping sets $P, D$. Along the simple continued-fraction convergents $p_j/q_j$ to $\pi$, this forces $\log\bigl(s_P(|p_j|) s_D(q_j)\bigr) / \log q_j \to 0$. In every integer base $b \ge 2$, it implies that the first repeated factor position $r_b(k)$ and the subword complexity $p_b(k)$ of $\pi$ satisfy $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$—strictly surpassing what $\mu(\pi) = 2$ alone can force—and that any fifteen consecutive equal-length digit blocks near the start of the expansion take at least three distinct values. Conversely, we construct uncountably many transcendental numbers satisfying all the same Ridout inequalities whose empirical digit measures in every base realize every shift-invariant probability measure as a subsequential limit, showing that finite-prime approximation bounds cannot by themselves resolve the normality of $\pi$.":
    r"对所有充分大的整数 $q$ 与所有非零整数 $p$ 均成立，且不要求 $p/q$ 既约或 $P, D$ 互不相交。沿 $\pi$ 的简单连分数渐近分数 $p_j/q_j$，这迫使 $\log\bigl(s_P(|p_j|) s_D(q_j)\bigr) / \log q_j \to 0$。在任意整数进制 $b \ge 2$ 下，它蕴含 $\pi$ 的首次重复子词位置 $r_b(k)$ 与子词复杂度 $p_b(k)$ 满足 $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$——严格超越了仅凭 $\mu(\pi) = 2$ 所能推出的界限——且展开式前段任意 $15$ 个连续等长数字块至少取到三种不同的块值。反之，我们构造出不可数多个超越数，它们同时满足上述全部 Ridout 不等式，且在一切进制下其经验数字测度均可将任意平移不变概率测度实现为子列极限，从而说明仅凭有限素数有理逼近界本身无法解决 $\pi$ 的正规性问题。",

    r"The arithmetic proof evaluates two complementary expansions of a single cleared interpolation minor—one exposing numerator prime powers and one exposing denominator prime powers—along a convergent subsequence of local valuation profiles. Each prime contributes an arithmetic saving matching its asymptotic valuation weight, so the total valuation weight $\tau$ cancels identically between the analytic and arithmetic bounds.":
    r"算术证明沿局部赋值分布的收敛子列，对同一清分母后的插值子式同时作两种互补的多重线性行展开：一种提取分子中的素数幂，另一种提取分母中的素数幂。每个素数都精确贡献与其渐近赋值权重相匹配的算术节省，从而总赋值权重 $\tau$ 在解析上界与算术下界之间恒等相消。",

    r"Introduction": r"引言",

    r"Borel's conjecture that $\pi$ is normal in every integer base $b \ge 2$ remains wide open, raising a fundamental question: how much digital randomness in $\pi$ can be proved unconditionally from rational approximation, and where do approximation bounds encounter an intrinsic limit? Following the resolution of the unrestricted irrationality exponent $\mu(\pi) = 2$~\cite{openai2026} and the fixed-base exponent $\mu_b(\pi) = 1$~\cite{yu2026}, this paper answers both halves of that question for finite sets of primes. We establish the full Ridout theorem for $\pi$ (the transcendental counterpart for $\pi$ of Ridout's $p$-adic generalization~\cite{ridout1957, ridout1958} of Roth's theorem), deduce subword-repetition and block-template laws for the digits of $\pi$ that $\mu(\pi) = 2$ alone provably cannot force, and construct transcendental numbers showing that all finite-prime Ridout bounds remain compatible with maximal digit-frequency oscillation in every base simultaneously.":
    r"关于 $\pi$ 在所有整数进制 $b \ge 2$ 下均为正规数的 Borel 猜想至今悬而未决，这自然引出一个核心问题：仅从无条件的理性逼近上界出发，究竟能在多大程度上证明 $\pi$ 的数字随机性；而这套丢番图方法又会在哪里遇到本质极限？继无约束无理性指数 $\mu(\pi) = 2$~\cite{openai2026} 与固定进制指数 $\mu_b(\pi) = 1$~\cite{yu2026} 获得解决之后，本文针对有限素数集完整回答了这一问题的正反两面：我们为超越数 $\pi$ 建立了完整的 Ridout 定理（对应 Ridout 对 Roth 定理的 $p$-adic 推广~\cite{ridout1957, ridout1958}），从中推导出仅凭 $\mu(\pi) = 2$ 所无法得到的子词重复与块模板律，并构造出一类超越数，证明全部有限素数 Ridout 界完全可以与一切进制下的极端数字频率震荡同时共存。",

    r"To state the arithmetic theorem precisely, for a positive integer $n$ and a finite set $S$ of primes, denote the $S$-smooth part of $n$ by":
    r"为精确表述这一算术定理，对正整数 $n$ 与有限素数集 $S$，记 $n$ 的 $S$-光滑部分为",

    r"Between arbitrary denominators ($\mu(\pi) = 2$) and purely $S$-smooth denominators (exponent $1$) lie general rational approximations $p/q$ whose numerators and denominators carry partial prime powers from prescribed finite sets while the remaining cofactors vary freely.":
    r"介于任意分母（$\mu(\pi) = 2$）与纯 $S$-光滑分母（指数 $1$）这两类极端之间的，是更一般的有理逼近 $p/q$：其分子与分母仅各自带有指定有限素数集中的部分素数幂，其余因子则自由变动。",

    r"Ridout's theorem for $\pi$": r"$\pi$ 的 Ridout 定理",

    r"Let $P$ and $D$ be finite sets of primes, and let $\varepsilon > 0$. There exists $Q = Q(P, D, \varepsilon) \ge 1$ such that for every integer $q \ge Q$ and every nonzero integer $p$,":
    r"设 $P$ 与 $D$ 为有限素数集，$\varepsilon > 0$。则存在常数 $Q = Q(P, D, \varepsilon) \ge 1$，使得对一切整数 $q \ge Q$ 及一切非零整数 $p$，均有",

    r"The prime sets $P$ and $D$ may overlap, and the fraction $p/q$ may be unreduced.":
    r"素数集 $P$ 与 $D$ 允许相交，分数 $p/q$ 也不必既约。",

    r"Equivalently, writing $|\cdot|_\ell = \ell^{-v_\ell(\cdot)}$ for the normalized $\ell$-adic absolute value, the inequality~\eqref{eq:main-ridout} reads":
    r"等价地，若记 $|\cdot|_\ell = \ell^{-v_\ell(\cdot)}$ 为标准化的 $\ell$-adic 绝对值，不等式~\eqref{eq:main-ridout} 可写作",

    r"for all $q \ge Q$ and $p \ne 0$. When $P = \varnothing$ and $s_D(q) = q$, Theorem~\ref{thm:main} recovers the smooth-denominator bound $|\pi - p/q| > q^{-1-\varepsilon}$~\cite[Theorem~1.2]{yu2026}. Crucially, the saving persists even when $q/s_D(q)$ grows unboundedly. For example, if $P = \varnothing$, $D = \{2\}$, and $q = 2^m r$ with $r$ odd and $2^m \le r < 2^{m+1}$, the factor $2^m \gg q^{1/2}$ immediately pushes the lower bound to $|\pi - p/q| > q^{-3/2 - \varepsilon}$, and every prescribed prime divisor of $p$ supplies a further multiplicative improvement. As in Roth's and Ridout's theorems, the proof proceeds by contradiction and yields an ineffective threshold $Q(P, D, \varepsilon)$.":
    r"对所有 $q \ge Q$ 与 $p \ne 0$ 成立。当 $P = \varnothing$ 且 $s_D(q) = q$ 时，定理~\ref{thm:main} 退化为纯光滑分母界 $|\pi - p/q| > q^{-1-\varepsilon}$~\cite[Theorem~1.2]{yu2026}。关键在于，即使互补因子 $q/s_D(q)$ 无界增长，这一乘性节省仍然完好保留：例如取 $P = \varnothing$，$D = \{2\}$，$q = 2^m r$（其中 $r$ 为奇数且 $2^m \le r < 2^{m+1}$），因子 $2^m \gg q^{1/2}$ 会立刻将下界推进到 $|\pi - p/q| > q^{-3/2 - \varepsilon}$，而 $p$ 中每一个来自 $P$ 的素因子都会带来额外的乘性改善。与 Roth 和 Ridout 定理相同，该证明采用反证法，给出的阈值 $Q(P, D, \varepsilon)$ 是非有效的。",

    r"Three applications to continued fractions and base-$b$ expansions follow from Theorem~\ref{thm:main}. First, along the simple continued-fraction convergents to $\pi$, fixed primes can contribute only a negligible logarithmic proportion to either the numerator or the denominator.":
    r"定理~\ref{thm:main} 直接导出连分数与 $b$ 进制数字展开的三方面应用。首先，沿 $\pi$ 的简单连分数渐近分数序列，任何固定有限素数集在分子或分母中所占的对数比重均趋于零。",

    r"Negligible fixed-prime parts in convergents": r"渐近分数中固定素因子比重可忽略",

    r"Let $p_j/q_j$ denote the $j$-th simple continued-fraction convergent to $\pi$ in lowest terms with $q_j > 0$. For any fixed finite sets of primes $P$ and $D$,":
    r"设 $p_j/q_j$ 为 $\pi$ 的第 $j$ 个既约简单连分数渐近分数（$q_j > 0$）。对任意固定有限素数集 $P$ 与 $D$，",

    r"Second, Theorem~\ref{thm:main} imposes rigid structural constraints on repeating patterns and block templates in the base-$b$ fractional digits of $\pi$. Fix an integer base $b \ge 2$ and write the fractional expansion of $\pi$ as $\pi - \lfloor \pi \rfloor = \sum_{k=0}^{\infty} d_k b^{-k-1}$ with $d_k \in \{0, 1, \dots, b-1\}$, indexing the first fractional digit by $0$. For $i, L \ge 0$, denote the length-$L$ factor starting at position $i$ by $d[i, i+L) = d_i d_{i+1} \cdots d_{i+L-1}$. Let $r_b(k)$ be the least positive index $r$ such that $d[r, r+k)$ equals $d[i, i+k)$ for some earlier start $i < r$, and let $p_b(k)$ be the total number of distinct length-$k$ factors appearing anywhere in the expansion.":
    r"其次，定理~\ref{thm:main} 对 $\pi$ 的 $b$ 进制小数数字中的重复模式和块模板施加了刚性结构限制。固定整数进制 $b \ge 2$，将 $\pi$ 的小数部分展开为 $\pi - \lfloor \pi \rfloor = \sum_{k=0}^{\infty} d_k b^{-k-1}$（$d_k \in \{0, 1, \dots, b-1\}$，小数点后首位索引记为 $0$）。对 $i, L \ge 0$，记从位置 $i$ 出发长度为 $L$ 的子词为 $d[i, i+L) = d_i d_{i+1} \cdots d_{i+L-1}$。设 $r_b(k)$ 为使得 $d[r, r+k)$ 与某个更早位置 $i < r$ 处的 $d[i, i+k)$ 相等的最小正索引 $r$，并记 $p_b(k)$ 为展开式中任意位置共出现过的不同长度为 $k$ 的子词总数。",

    r"Subword repetitions and complexity of $\pi$": r"$\pi$ 的子词重复与复杂度",

    r"For every integer base $b \ge 2$,": r"对任意整数进制 $b \ge 2$，均有",

    r"The lower bound $2$ separates $\pi$ sharply from numbers whose ordinary irrationality exponent alone is $2$. Bugeaud, Kaneko, and Kim~\cite{bugeaud-kaneko-kim2025} proved that $\mu(x) = 2$ forces $\limsup_{k\to\infty} p_b(k)/k \ge 4/3$, while the Kmo\v{s}ek--Shallit number $\xi = \sum_{m \ge 1} 2^{-2^m}$ satisfies $\mu(\xi) = 2$ yet attains only $\limsup_{k\to\infty} r_2(k)/k = 3/2$~\cite[p.~936]{bugeaud-kim2017} and $\limsup_{k\to\infty} p_2(k)/k = 5/3$ (verified in Section~\ref{sec:digits}).":
    r"下界 $2$ 将 $\pi$ 与仅满足通常无理性指数等于 $2$ 的数明确区分开来。Bugeaud、Kaneko 与 Kim~\cite{bugeaud-kaneko-kim2025} 证明了仅由 $\mu(x) = 2$ 只能保证 $\limsup_{k\to\infty} p_b(k)/k \ge 4/3$，而 Kmošek–Shallit 数 $\xi = \sum_{m \ge 1} 2^{-2^m}$ 满足 $\mu(\xi) = 2$，却只能达到 $\limsup_{k\to\infty} r_2(k)/k = 3/2$~\cite[p.~936]{bugeaud-kim2017} 以及 $\limsup_{k\to\infty} p_2(k)/k = 5/3$（详见第~\ref{sec:digits} 节验证）。",

    r"A second combinatorial consequence acts uniformly at every sufficiently large scale $t$ near the beginning of the expansion and rules out local repetition of two block templates, yielding a superlogarithmic Hamming distance from any sequence with at most two aligned block types per dyadic or $k$-adic scale.":
    r"第二条组合推论在展开式前段的所有充分大尺度 $t$ 上一致生效，彻底排除了仅用两种块模板作局部拼贴的可能，从而推出 $\pi$ 与任何在每个二进或 $k$ 进尺度上至多取两种对齐块值的序列之间均具有超对数级 Hamming 距离。",

    r"Fifteen-block template obstruction": r"十五块双模板障碍",

    r"Fix an integer base $b \ge 2$ and $C > 0$. For all sufficiently large $t \in \Z_{\ge 1}$ and every integer $0 \le i \le Ct$, the fifteen consecutive disjoint length-$t$ blocks $d[i + mt, i + (m+1)t)$ ($0 \le m < 15$) of $\pi$ take at least three distinct values.":
    r"固定整数进制 $b \ge 2$ 与常数 $C > 0$。对一切充分大的正整数 $t \in \Z_{\ge 1}$ 以及一切满足 $0 \le i \le Ct$ 的整数 $i$，$\pi$ 的连续 $15$ 个互不相交的长度-$t$ 数字块 $d[i + mt, i + (m+1)t)$（$0 \le m < 15$）至少取到三种不同的值。",

    r"Distance from two-template and substitution sequences": r"与双模板序列及代换序列的距离",

    r"Fix integers $b, k \ge 2$. Consider the class of digit sequences $v = (v_n)_{n \ge 0}$ over $\{0, \dots, b-1\}$ such that at every scale $t = k^j$ ($j \ge 0$), the aligned blocks $v[mt, (m+1)t)$ ($m \ge 0$) assume at most two distinct values. Writing $H_v(N) = \#\{0 \le n < N : v_n \ne d_n\}$ for the Hamming distance to the digits of $\pi$, we have":
    r"固定整数 $b, k \ge 2$。考虑字符表 $\{0, \dots, b-1\}$ 上满足如下性质的数字序列类：在每个尺度 $t = k^j$（$j \ge 0$）上，对齐块 $v[mt, (m+1)t)$（$m \ge 0$）至多取两种不同值。记 $H_v(N) = \#\{0 \le n < N : v_n \ne d_n\}$ 为 $v$ 与 $\pi$ 的数字序列之间的 Hamming 距离，则有",

    r"In particular, this uniform divergence holds for all letter-to-digit codings of fixed points of binary $k$-uniform substitutions.":
    r"特别地，该一致发散性对一切二元 $k$-一致代换不动点的字母到数字编码均成立。",

    r"In light of these combinatorial obstructions, it is natural to ask whether knowing all two-sided Ridout bounds~\eqref{eq:main-ridout} already constrains asymptotic digit frequencies or implies normality. Our second main theorem gives a sharp negative answer: all finite-prime approximation bounds remain compatible with maximal frequency oscillation in every base simultaneously.":
    r"鉴于上述组合结构障碍，人们自然会问：掌握了全部双边 Ridout 界~\eqref{eq:main-ridout}，是否就足以约束渐近数字频率乃至推出正规性？本文第二条主定理给出了否定的精确回答：所有有限素数集有理逼近界完全可以与全部进制下最极端的频率震荡同时共存。",

    r"For $x \in (0, 1)$, write $d_b(x) = (d_{b,k}(x))_{k \ge 0} \in \{0, \dots, b-1\}^{\N}$ for its base-$b$ fractional digits (resolving dyadic-style ambiguities arbitrarily, or away from countable grid endpoints), and let $T$ denote the left shift on $\{0, \dots, b-1\}^{\N}$ equipped with the product topology and weak topology on Borel probability measures.":
    r"对 $x \in (0, 1)$，记 $d_b(x) = (d_{b,k}(x))_{k \ge 0} \in \{0, \dots, b-1\}^{\N}$ 为其 $b$ 进制小数数字序列（在可数网格端点外唯一确定，端点处任取其一），并记 $T$ 为配备乘积拓扑及 Borel 概率测度弱拓扑的符号空间 $\{0, \dots, b-1\}^{\N}$ 上的左移位算子。",

    r"Arithmetic bounds admit extreme non-normality": r"算术逼近界与极端非正规性相容",

    r"For every countable subset $E \subset \R$, there exists a transcendental number $x \in (0, 1) \setminus E$ satisfying both of the following properties:":
    r"对任意可数子集 $E \subset \R$，存在超越数 $x \in (0, 1) \setminus E$ 同时满足以下两条性质：",

    r"For every pair of finite prime sets $P, D$ and every $\varepsilon > 0$, there exists $Q(x, P, D, \varepsilon) \ge 1$ such that":
    r"对任意有限素数集 $P, D$ 及任意 $\varepsilon > 0$，存在 $Q(x, P, D, \varepsilon) \ge 1$ 使得",

    r"for all integers $q \ge Q(x, P, D, \varepsilon)$ and all nonzero integers $p$.":
    r"对一切整数 $q \ge Q(x, P, D, \varepsilon)$ 及一切非零整数 $p$ 成立。",

    r"For every integer base $b \ge 2$, the set of subsequential weak limit points of the empirical digit measures":
    r"对一切整数进制 $b \ge 2$，经验数字测度序列",

    r"coincides with the set of all $T$-invariant Borel probability measures on $\{0, \dots, b-1\}^{\N}$.":
    r"的子列弱极限点集恰好等于 $\{0, \dots, b-1\}^{\N}$ 上的全体 $T$-不变 Borel 概率测度之集。",

    r"Consequently, in every base $b \ge 2$, every digit has lower asymptotic frequency $0$ and upper asymptotic frequency $1$ in the expansion of $x$.":
    r"从而，在一切进制 $b \ge 2$ 下，每个数字在 $x$ 的展开式中的下渐近频率均为 $0$、上渐近频率均为 $1$。",

    r"The extreme digit oscillation in~(2) alone was established by Olsen~\cite{olsen2004} via Baire category. Theorem~\ref{thm:barrier} exhibits a single changing-base Cantor probability measure of full mass on whose typical points extreme non-normality coexists with every two-sided Ridout bound. Finite-prime rational approximation estimates therefore control early word repetitions and local block structure, yet they face a structural barrier before the asymptotic digit-frequency problem of whether $\pi$ is normal.":
    r"仅性质~(2) 中的极端数字震荡此前已由 Olsen~\cite{olsen2004} 利用 Baire 纲定理确立。定理~\ref{thm:barrier} 则构造了单个满质量变进制 Cantor 概率测度，在其典型点上，极端非正规性与一切双边 Ridout 界同时成立。因此，有限素数有理逼近估计虽能控制早期子词重复与局部块结构，但在判断 $\pi$ 是否正规这一渐近数字频率问题面前存在根本性的结构壁垒。",

    r"Background and related work": r"背景与相关工作",

    r"For algebraic irrational numbers $\alpha$, Roth~\cite{roth1955} proved $\mu(\alpha) = 2$, and Ridout~\cite{ridout1957, ridout1958} incorporated finitely many $p$-adic places on both numerators and denominators (see also Mahler~\cite{mahler1961} and Bugeaud~\cite{bugeaud2004}). In the denominator-only form for $\pi$, OpenAI~\cite{openai2026} resolved $\mu(\pi) = 2$ (culminating a classical sequence of irrationality bounds beginning with Mahler~\cite{mahler1953} and reaching $7.103205\dots$ in Zeilberger and Zudilin~\cite{zeilberger-zudilin2020}) via a separated-weight interpolation theorem combined with Laurent's interpolation determinant method~\cite{laurent1991, laurent2000}, and~\cite{yu2026} bridged from $\mu_b(\pi) = 1$ (in the notation of Amou and Bugeaud~\cite{amou-bugeaud2010}) to $S$-smooth denominators, continued-fraction prime factors~\cite{erdos-mahler1939}, and superlogarithmic digit changes~\cite{rivoal2008}.":
    r"对于代数无理数 $\alpha$，Roth~\cite{roth1955} 证明了 $\mu(\alpha) = 2$，而 Ridout~\cite{ridout1957, ridout1958} 将有限个 $p$-adic 赋值同时纳入分子与分母（另见 Mahler~\cite{mahler1961} 与 Bugeaud~\cite{bugeaud2004}）。就 $\pi$ 的纯分母形式而言，OpenAI~\cite{openai2026} 将分离权重插值定理与 Laurent 插值行列式方法~\cite{laurent1991, laurent2000} 结合，解决了 $\mu(\pi) = 2$（终结了从 Mahler~\cite{mahler1953} 起至 Zeilberger 与 Zudilin~\cite{zeilberger-zudilin2020} 达 $7.103205\dots$ 的古典无理性测度改进序列）；文献~\cite{yu2026} 则进一步从 $\mu_b(\pi) = 1$（沿用 Amou 与 Bugeaud~\cite{amou-bugeaud2010} 的记号）推进到 $S$-光滑分母、连分数素因子~\cite{erdos-mahler1939} 以及超对数级数字变化~\cite{rivoal2008}。",

    r"Early subword repetitions and factor complexity in base-$b$ expansions provide finer measures of digital randomness than single digit counts~\cite{bugeaud2012}. Adamczewski and Bugeaud~\cite{adamczewski-bugeaud2007} showed that algebraic irrationals have superlinear complexity and cannot be $k$-automatic (see also Bailey, Borwein, Crandall, and Pomerance~\cite{bbcp2004}, Cobham~\cite{cobham1972}, and Allouche and Shallit~\cite{allouche-shallit2003}). The initial non-repetitive complexity $r_b(k)$ was studied by Nicholson and Rampersad~\cite{nicholson-rampersad2016} and Bugeaud and Kim~\cite{bugeaud-kim2017, bugeaud-kim2019}. While Bugeaud, Kaneko, and Kim~\cite{bugeaud-kaneko-kim2025} established $\limsup p_b(k)/k \ge 4/3$ under $\mu(x) = 2$, Kempner's~\cite{kempner1916} and Shallit's~\cite{shallit1979} lacunary binary number $\sum 2^{-2^m}$ shows that $\mu(x)=2$ falls short of $2$. The $b$-adic spacing bound from partial smoothness supplies the missing factor-separation estimate needed to reach $\limsup r_b(k)/k \ge 2$ and to defeat two-template blocks.":
    r"$b$ 进制展开中的早期子词重复与子词复杂度比单个数字计数更精细地刻画了数字随机性~\cite{bugeaud2012}。Adamczewski 与 Bugeaud~\cite{adamczewski-bugeaud2007} 证明代数无理数具有超线性复杂度且不可能是 $k$-自动序列（亦见 Bailey、Borwein、Crandall 与 Pomerance~\cite{bbcp2004}，Cobham~\cite{cobham1972}，以及 Allouche 与 Shallit~\cite{allouche-shallit2003}）。初始非重复复杂度 $r_b(k)$ 由 Nicholson 与 Rampersad~\cite{nicholson-rampersad2016} 及 Bugeaud 与 Kim~\cite{bugeaud-kim2017, bugeaud-kim2019} 系统研究。尽管 Bugeaud、Kaneko 与 Kim~\cite{bugeaud-kaneko-kim2025} 在 $\mu(x) = 2$ 下建立了 $\limsup p_b(k)/k \ge 4/3$，但 Kempner~\cite{kempner1916} 与 Shallit~\cite{shallit1979} 的缺项二进制数 $\sum 2^{-2^m}$ 说明仅靠 $\mu(x) = 2$ 无法达到 $2$。来自部分光滑性的 $b$-adic 间距下界恰好补齐了迈向 $\limsup r_b(k)/k \ge 2$ 并排除双模板块所缺失的子词分离估计。",

    r"Borel~\cite{borel1909} proved that Lebesgue-almost every real number is normal in every base, whereas Olsen~\cite{olsen2004} proved that extremely non-normal numbers form a comeager set. Metric Diophantine constructions on Cantor-type measures—such as Pollington and Velani~\cite{pollington-velani2005}, Das, Fishman, Simmons, and Urba\'nski~\cite{das-fishman-simmons-urbanski2018}, and Becher, Reimann, and Slaman~\cite{becher-reimann-slaman2018}—usually prescribe either the ordinary exponent or Hausdorff dimension. Theorem~\ref{thm:barrier} unites metric $p$-adic approximation across all finite prime sets $(P, D)$ with universal empirical limit behavior across all integer bases $b \ge 2$ on a single measure.":
    r"Borel~\cite{borel1909} 证明 Lebesgue 几乎所有实数在所有进制下都是正规的，而 Olsen~\cite{olsen2004} 证明极端非正规数在拓扑上构成残差集（comeager 集）。Cantor 型测度上的度量丢番图构造——例如 Pollington 与 Velani~\cite{pollington-velani2005}、Das、Fishman、Simmons 与 Urbański~\cite{das-fishman-simmons-urbanski2018} 以及 Becher、Reimann 与 Slaman~\cite{becher-reimann-slaman2018}——通常只指定普通逼近指数或 Hausdorff 维数。定理~\ref{thm:barrier} 在单一测度上同时实现了全部有限素数集 $(P, D)$ 下的 $p$-adic 逼近下界与一切整数进制 $b \ge 2$ 下的全域经验极限行为。",

    r"Overview of the proofs": r"证明概览",

    r"A natural obstacle arises when passing from pure $S$-smooth denominators $q$ to mixed fractions $p/q$: no single base divides all numerators and denominators, and the factor $s_P(|p|)s_D(q)$ may have size $q^\tau$ for any parameter $\tau \in [0, 2]$ (as when $s_D(q)$ scales like $q$, or $q$ is nearly prime while $p$ is $P$-smooth). How can one avoid losing the $\nu + \tau$ balance?":
    r"从纯 $S$-光滑分母 $q$ 过渡到双边混合分数 $p/q$ 时会遭遇一个本质障碍：没有任何单个基数能同时整除所有分子和分母，且光滑因子 $s_P(|p|)s_D(q)$ 的量级可能为 $q^\tau$，其中 $\tau$ 可以取 $[0, 2]$ 内任意值（例如 $s_D(q)$ 接近 $q$，或者 $q$ 接近素数而 $p$ 高度 $P$-光滑）。如何才能既处理双边混合，又不损失 $\nu + \tau$ 这一守恒平衡？",

    r"Assuming reduced counterexamples $p/q$ with $|\pi - p/q| \le s_P(|p|) s_D(q) q^{-2-\varepsilon}$, we orient each prime $\ell \in S = P \cup D$ to whichever side carries its valuation (taking denominators for $\ell \in P \cap D$ dividing $q$) and extract a subsequence on which the normalized logarithmic valuations $n_\ell(p, q)\log \ell / \lceil\log q\rceil$ converge to a fixed limit profile $(t_\ell)_{\ell \in S}$ with sum $\tau = \sum_{\ell \in S} t_\ell \in [0, 2]$. The remaining approximation exponent is $\nu = (2 + \varepsilon/2) - \tau > 0$.":
    r"假设存在反例既约分数 $p/q$ 满足 $|\pi - p/q| \le s_P(|p|) s_D(q) q^{-2-\varepsilon}$。我们对每个素数 $\ell \in S = P \cup D$ 定向到实际承载其赋值的那一侧（对 $\ell \in P \cap D$ 且 $\ell \mid q$ 的情形分配给分母），并抽取子列使归一化对数赋值 $n_\ell(p, q)\log \ell / \lceil\log q\rceil$ 收敛到固定极限分布 $(t_\ell)_{\ell \in S}$，其总和为 $\tau = \sum_{\ell \in S} t_\ell \in [0, 2]$，剩余有效逼近指数则为 $\nu = (2 + \varepsilon/2) - \tau > 0$。",

    r"Applying the separated-weight interpolation theorem~\cite{openai2026} along this profile produces a nonsingular $M \times M$ minor $\mathcal{M}_H$ whose rows correspond to centers $c_{ji} = 2\ii j p_i/q_i$ ($0 \le j < K$). Proposition~\ref{prop:analytic} extends the analytic bound of~\cite{openai2026, yu2026} to all $\nu > 0$ (even $\nu < 1$):":
    r"沿该极限分布应用分离权重插值定理~\cite{openai2026}，得到满行非奇异的 $M \times M$ 子式 $\mathcal{M}_H$，其行对应于节点 $c_{ji} = 2\ii j p_i/q_i$（$0 \le j < K$）。命题~\ref{prop:analytic} 将~\cite{openai2026, yu2026} 的解析上界推广至一切 $\nu > 0$（包括 $\nu < 1$ 的情形）：",

    r"On the arithmetic side, clearing the $q_i$ and truncated-logarithm denominators turns $\mathcal{M}_H$ into a Gaussian-integer matrix $\widetilde{\mathcal{M}}_H$ whose entries depend on $2\ii j p_i + q_i G_i(t) + u_i$. Crucially, the \emph{same} matrix $\widetilde{\mathcal{M}}_H$ admits two different multilinear row expansions:":
    r"在算术侧，消去 $q_i$ 与截断对数分母后，$\mathcal{M}_H$ 化为高斯整数矩阵 $\widetilde{\mathcal{M}}_H$，其矩阵元依赖于组合 $2\ii j p_i + q_i G_i(t) + u_i$。最为关键的是，\emph{同一个}矩阵 $\widetilde{\mathcal{M}}_H$ 允许两种截然不同的多重线性行展开：",

    r"regrouping $q_i G_i(t) + u_i$ together expands rows along $j$-independent vectors $u^{\mathrm{num}}_{s', a}$ with coefficients divisible by high powers of each \emph{numerator} prime $\ell$;":
    r"将 $q_i G_i(t) + u_i$ 合并为基变量，可将行按与 $j$ 无关的向量 $u^{\mathrm{num}}_{s', a}$ 展开，展开系数被各\emph{分子}素数 $\ell$ 的高次幂整除；",

    r"regrouping $2\ii j p_i + u_i$ together expands rows along $(j', k, a)$-vectors $u^{\mathrm{den}}_{j', k, a}$ with coefficients divisible by high powers of each \emph{denominator} prime $\ell$.":
    r"将 $2\ii j p_i + u_i$ 合并为基变量，可将行按指标 $(j', k, a)$-向量 $u^{\mathrm{den}}_{j', k, a}$ 展开，展开系数被各\emph{分母}素数 $\ell$ 的高次幂整除。",

    r"Because distinct prime powers are coprime in $\Z$, prime-by-prime divisibility multiplies cleanly to bound $\log|\det \widetilde{\mathcal{M}}_H|$, upgrading the arithmetic lower bound to":
    r"由于不同素数的幂次在 $\Z$ 中两两互素，逐素数整除性可直接相乘以估计 $\log|\det \widetilde{\mathcal{M}}_H|$，从而将算术下界升级为",

    r"where $\tau_- \approx \tau \approx \tau_+$ (Figure~\ref{fig:dual-wedge}). Adding $\nu(A(1-\eta) - \bar{w}_H)$ to this lower bound cancels $\tau$ completely: $(\nu + \tau) - 1 = 1 + \varepsilon/2 > 1$, collapsing all profiles $(\tau, \nu)$ onto the single line $(s_0 - 1)(A(1-\eta) - \theta) > 1 - A(1-\eta)$ slicing across the interior of the admissible wedge $A^2 < \theta < A < 1$.":
    r"其中 $\tau_- \approx \tau \approx \tau_+$（见图~\ref{fig:dual-wedge}）。将该下界与解析侧的 $\nu(A(1-\eta) - \bar{w}_H)$ 相加后，$\tau$ 完全消去：$(\nu + \tau) - 1 = 1 + \varepsilon/2 > 1$，从而将全部赋值分布 $(\tau, \nu)$ 折叠至单一阈值直线 $(s_0 - 1)(A(1-\eta) - \theta) > 1 - A(1-\eta)$，直穿容许参数楔形区 $A^2 < \theta < A < 1$ 的内部。",

    r"Left: dual multilinear expansions of the single cleared minor $\widetilde{\mathcal{M}}_H$ extracting prime powers from numerators and denominators simultaneously. Right: the sum $s_0 = \nu + \tau = 2 + \varepsilon/2 > 2$ collapses all valuation profiles onto one line $A = (1 + (s_0-1)\theta)/s_0$ entering the admissible wedge $A^2 < \theta < A < 1$.":
    r"左图：对同一个清分母子式 $\widetilde{\mathcal{M}}_H$ 作对偶多重线性展开，同时从分子与分母提取素数幂。右图：总和 $s_0 = \nu + \tau = 2 + \varepsilon/2 > 2$ 将一切赋值分布折叠为单一斜线 $A = (1 + (s_0-1)\theta)/s_0$，并进入容许参数楔形区 $A^2 < \theta < A < 1$。",

    r"For the base-$b$ digits in Section~\ref{sec:digits}, specializing Theorem~\ref{thm:main} to $P = \varnothing$ and $D = \{\text{primes dividing } b\}$ shows that whenever $b^k \mid q$, $|\pi - p/q| > b^k q^{-2-\eta}$. Applying this to $q = b^i(b^s - 1)$ rules out long closely separated equal factors $d[i, i+L) = d[i+s, i+s+L)$ once $L > s + \eta(i+s)$, which forces an infinite descent on earlier match positions unless $\limsup r_b(k)/k \ge 2$, and contradicts algebraic cancellation identities across fifteen consecutive length-$t$ blocks.":
    r"针对第~\ref{sec:digits} 节中的 $b$ 进制数字，取 $P = \varnothing$ 与 $D = \{\text{整除 } b \text{ 的素数}\}$ 特化定理~\ref{thm:main}，即可得到每当 $b^k \mid q$ 时就有 $|\pi - p/q| > b^k q^{-2-\eta}$。将其应用于 $q = b^i(b^s - 1)$，只要 $L > s + \eta(i+s)$ 便能排除长而相距较近的相等子词 $d[i, i+L) = d[i+s, i+s+L)$；这在假设 $\limsup r_b(k)/k < 2$ 时迫使更早匹配位置发生无穷递降，同时与连续 $15$ 个长度为 $t$ 的数字块上的代数消去恒等式矛盾。",

    r"Finally, in Section~\ref{sec:barrier}, we construct a Cantor-type measure $\lambda$ on $[0, 1]$ whose stages cycle infinitely often over all bases $b \ge 2$ and finite words $v$, writing periodic segments punctured by a sparse $1/j$ fraction of free digits. Because free digits occur at density $1/j \to 0$ yet diverge cumulatively between scales spaced by ratio $Q^{-\varepsilon}$, empirical measures converge to every invariant law while $\lambda$ enjoys superpolynomial two-scale decay $\exp(-c_\varepsilon u^{3/4})$ near separated rational centers grouped by $(s_P(|p|), s_D(q))$.":
    r"最后，在第~\ref{sec:barrier} 节，我们在 $[0, 1]$ 上构造 Cantor 型测度 $\lambda$：其各阶段无穷次遍历全部进制 $b \ge 2$ 与有限词 $v$，写出以稀疏密度 $1/j$ 穿插自由数字的周期片段。尽管自由数字密度 $1/j \to 0$，但在比值为 $Q^{-\varepsilon}$ 的双尺度间隔内其累积数依然发散；于是 $\lambda$-几乎处处经验测度收敛到全体平移不变律，同时 $\lambda$ 在按 $(s_P(|p|), s_D(q))$ 分组的分离有理中心附近具有超多项式双尺度衰减 $\exp(-c_\varepsilon u^{3/4})$。",

    r"Notation and conventions": r"记号与约定",

    r"Throughout the paper, $\N = \{0, 1, 2, \dots\}$, logarithms are natural, and $\log(1+t) = \sum_{k=1}^{\infty} (-1)^{k-1} t^k / k$ denotes the formal power series at $t = 0$. Multi-indices $\alpha \in \N^m$ have length $|\alpha| = \sum_{i=1}^m \alpha_i$, coordinatewise order $\alpha \le \beta$, and $\binom{\alpha}{\beta} = \prod_{i=1}^m \binom{\alpha_i}{\beta_i}$, where $\binom{u}{v} = 0$ if $v > u$. For $w \in (0, \infty)^m$, write $w \cdot \alpha = \sum_{i=1}^m w_i \alpha_i$. Given a real number $y$, write $\lfloor y \rfloor$, $\lceil y \rceil$, $\{y\} = y - \lfloor y \rfloor$, and $\|y\| = \min_{n \in \Z} |y - n|$. When working with $0^0$ inside multilinear expansions, we use the standard polynomial constant-term convention $0^0 = 1$. Empty sums equal $0$, and empty products and empty least common multiples equal $1$.":
    r"全文中，$\N = \{0, 1, 2, \dots\}$，对数皆指自然对数，$\log(1+t) = \sum_{k=1}^{\infty} (-1)^{k-1} t^k / k$ 表示在 $t = 0$ 处的形式幂级数。多重指标 $\alpha \in \N^m$ 的长度记为 $|\alpha| = \sum_{i=1}^m \alpha_i$，按分量偏序记为 $\alpha \le \beta$，且 $\binom{\alpha}{\beta} = \prod_{i=1}^m \binom{\alpha_i}{\beta_i}$（当 $v > u$ 时约定 $\binom{u}{v} = 0$）。对 $w \in (0, \infty)^m$，记 $w \cdot \alpha = \sum_{i=1}^m w_i \alpha_i$。对实数 $y$，记 $\lfloor y \rfloor$、$\lceil y \rceil$、小数部分 $\{y\} = y - \lfloor y \rfloor$ 以及到整数的距离 $\|y\| = \min_{n \in \Z} |y - n|$。在多重线性展开涉及 $0^0$ 时，我们采用标准的多项式常数项约定 $0^0 = 1$。空和为 $0$，空积与空集最小公倍数均为 $1$。",

    r"AI Declaration": r"人工智能贡献声明",

    r"The author discloses the following contributions of artificial intelligence systems to this work. Initial derivations extending the fixed-base divisibility method to two-sided prime parts, subword repetitions, and the Cantor counterexample, together with the companion Lean~4 formalization, were produced using OpenAI's GPT-6.2 Astra. Subsequent mathematical restructuring, complete paper-level proofs, bibliographic cross-checking, and the primary drafting of this manuscript were carried out with Google Gemini, with assistance on synchronization tooling. Yin-Kai Yu formulated the research problem, built the AI-automated research environment, reviewed the manuscript with partial understanding of the technical details, and assumes authorial responsibility for the work. Formal correctness of the main statements is supported by the accompanying machine-checked Lean~4.36.0 development.":
    r"作者特此披露人工智能系统在本工作中的贡献如下：将固定进制整除方法推广至双边素数因子、子词重复及 Cantor 反例的初始数学推导，以及配套的 Lean~4 形式化，均由 OpenAI 的 GPT-6.2 Astra 完成；随后的数学结构重组、完备的论文级证明、文献交叉核查、本论文初稿撰写及同步工具编写由 Google Gemini 协助完成。Yin-Kai Yu 提出了该研究问题、搭建了自动化研究环境、在对部分技术细节作有限理解的基础上审阅了论文全文，并对本研究负全责。主要结论的形式正确性由配套的 Lean~4.36.0 机械化验证工程提供支撑。",

    # Section 2
    r"Valuation profiles and the analytic upper bound": r"赋值分布与解析上界",

    r"Throughout Sections~\ref{sec:analytic}--\ref{sec:proof}, fix finite sets of primes $P, D$ and a real number $\varepsilon > 0$. Set $S = P \cup D$. We assume towards a contradiction that Theorem~\ref{thm:main} fails for reduced fractions, so there exist sequences $q \to \infty$ in $\Z_{\ge 1}$ and $p \in \Z$ with $\gcd(|p|, q) = 1$ and":
    r"在第~\ref{sec:analytic}--\ref{sec:proof} 节中，固定有限素数集 $P, D$ 及实数 $\varepsilon > 0$，令 $S = P \cup D$。为反证起见，假设定理~\ref{thm:main} 对既约分数不成立，于是存在序列 $q \to \infty$（$q \in \Z_{\ge 1}$）及 $p \in \Z$ 满足 $\gcd(|p|, q) = 1$ 与",

    r"For $q \ge 2$, reducedness prevents $p = 0$. Since $s_P(|p|) \le |p|$ and $s_D(q) \le q$, the right-hand side of~\eqref{eq:bad-bilat} is at most $|p/q|\, q^{-\varepsilon}$. Once $q^{-\varepsilon} < 1/2$, the triangle inequality gives $|p/q| - \pi \le |p/q|/2$, hence":
    r"当 $q \ge 2$ 时，互素性排除了 $p = 0$。因为 $s_P(|p|) \le |p|$ 且 $s_D(q) \le q$，不等式~\eqref{eq:bad-bilat} 右端至多为 $|p/q|\, q^{-\varepsilon}$。一旦 $q^{-\varepsilon} < 1/2$，三角不等式给出 $|p/q| - \pi \le |p/q|/2$，从而",

    r"We orient each prime $\ell \in S$ towards whichever side of $p/q$ carries its valuation: primes in $P \setminus D$ point to the numerator, primes in $D \setminus P$ point to the denominator, and each prime $\ell \in P \cap D$ is assigned to the denominator when $\ell \mid q$ and to the numerator otherwise. Passing to a subsequence on which this finite assignment of $S = S_{\mathrm{num}} \sqcup S_{\mathrm{den}}$ is fixed, define":
    r"我们将每个素数 $\ell \in S$ 定向到 $p/q$ 中实际承载其赋值的那一侧：$P \setminus D$ 中的素数指向分子，$D \setminus P$ 中的素数指向分母；对交集 $P \cap D$ 中的素数 $\ell$，若 $\ell \mid q$ 则划归分母，否则划归分子。抽取使有限划分 $S = S_{\mathrm{num}} \sqcup S_{\mathrm{den}}$ 固定不变的子列后，定义",

    r"Because $\gcd(|p|, q) = 1$, no prime $\ell \in P \cap D$ can divide both $|p|$ and $q$, so every $\ell \in P$ with $\ell \mid p$ lies in $S_{\mathrm{num}}$ and every $\ell \in D$ with $\ell \mid q$ lies in $S_{\mathrm{den}}$. Consequently,":
    r"由于 $\gcd(|p|, q) = 1$，$P \cap D$ 中没有任何素数能同时整除 $|p|$ 与 $q$，因而每个整除 $p$ 的 $\ell \in P$ 必在 $S_{\mathrm{num}}$ 中，每个整除 $q$ 的 $\ell \in D$ 必在 $S_{\mathrm{den}}$ 中。由此可见，",

    r"Put $w(q) = \lceil \log q \rceil \in \Z_{\ge 1}$. Since $s_P(|p|) s_D(q) \le |p| q < 8q^2$, the nonnegative profile vector $\bigl(n_\ell(p, q) \log \ell / w(q)\bigr)_{\ell \in S}$ has coordinate sum at most $\log(8q^2)/w(q) \to 2$. By compactness, we extract a subsequence along which each coordinate converges to a limit $t_\ell \ge 0$ ($\ell \in S$), with total limit weight":
    r"令 $w(q) = \lceil \log q \rceil \in \Z_{\ge 1}$。由于 $s_P(|p|) s_D(q) \le |p| q < 8q^2$，非负分布向量 $\bigl(n_\ell(p, q) \log \ell / w(q)\bigr)_{\ell \in S}$ 的分量之和至多为 $\log(8q^2)/w(q) \to 2$。由紧性，我们可抽取一条子列，使每个分量均收敛至某极限 $t_\ell \ge 0$（$\ell \in S$），其总极限权重为",

    r"(When $S = \varnothing$, $\tau = 0$.) Define": r"（当 $S = \varnothing$ 时 $\tau = 0$。）定义",

    r"Notice that $\nu$ may be smaller than $1$ whenever $\tau > 1$. Because $w(q)/\log q \to 1$ and $\log(s_P(|p|)s_D(q))/w(q) \to \tau$, \eqref{eq:bad-bilat} yields $|\pi - p/q| \le q^{-2-\varepsilon + \tau + o(1)} \le q^{-\nu}$ along a tail of the subsequence. Moreover, for any prescribed box radius $\delta > 0$, passing to a tail gives":
    r"注意，当 $\tau > 1$ 时 $\nu$ 可以小于 $1$。因为 $w(q)/\log q \to 1$ 且 $\log(s_P(|p|)s_D(q))/w(q) \to \tau$，由~\eqref{eq:bad-bilat} 沿子列充分靠后的尾部即有 $|\pi - p/q| \le q^{-2-\varepsilon + \tau + o(1)} \le q^{-\nu}$。进一步地，对任意给定的盒半径 $\delta > 0$，取该子列的充分尾部均有",

    r"where $l_\ell = \max(0, t_\ell - \delta)$ and $u_\ell = t_\ell + \delta$.": r"其中 $l_\ell = \max(0, t_\ell - \delta)$，$u_\ell = t_\ell + \delta$。",

    r"Separated-weight interpolation": r"分离权重插值",

    r"Let $m \ge 1$ be an integer. For positive rational numbers $W = (w_0, w_1, \dots, w_m)$, let $\mathcal{P}_W(H)$ be the complex vector space of polynomials $P(Y, X_1, \dots, X_m)$ supported on monomials $Y^h X^\alpha$ with $w_0 h + w \cdot \alpha \le H$, where $w = (w_1, \dots, w_m)$. For positive rational numbers $V = (v_0, v_1, \dots, v_m)$, let $\mathcal{J}_V(H)$ be the quotient of $\C[[t, u_1, \dots, u_m]]$ by the ideal of series whose monomials $t^s u^\beta$ all satisfy $v_0 s + v \cdot \beta \ge H$, where $v = (v_1, \dots, v_m)$.":
    r"设 $m \ge 1$ 为整数。对正有理数组 $W = (w_0, w_1, \dots, w_m)$，记 $\mathcal{P}_W(H)$ 为由所有满足 $w_0 h + w \cdot \alpha \le H$（其中 $w = (w_1, \dots, w_m)$）的单项式 $Y^h X^\alpha$ 张成的复系数多项式向量空间。对正有理数组 $V = (v_0, v_1, \dots, v_m)$，记 $\mathcal{J}_V(H)$ 为形式幂级数环 $\C[[t, u_1, \dots, u_m]]$ 商去所有单项式 $t^s u^\beta$ 均满足 $v_0 s + v \cdot \beta \ge H$（其中 $v = (v_1, \dots, v_m)$）之理想所得的商空间。",

    r"Separated-weight interpolation {\cite[Theorem~2.1]{openai2026}}": r"分离权重插值定理 {\cite[Theorem~2.1]{openai2026}}",

    r"Fix integers $m, K \ge 1$ and positive rational numbers $w_0, v_0, \theta$ with $0 < \theta < 1$ satisfying":
    r"固定正整数 $m, K \ge 1$ 与满足 $0 < \theta < 1$ 的正有理数 $w_0, v_0, \theta$，使之满足",

    r"There exist successive lower thresholds for positive rational numbers $w_1, \dots, w_m$, each depending only on $(m, K, w_0, v_0, \theta)$ and the previously chosen weights $w_1, \dots, w_{i-1}$, with the following property. Set $W = (w_0, w_1, \dots, w_m)$ and $V = (v_0, w_1/\theta, \dots, w_m/\theta)$. For any complex numbers $c_{ji}$ ($0 \le j < K$, $1 \le i \le m$) such that $c_{0i}, \dots, c_{K-1,i}$ are pairwise distinct for each $i$, the linear map":
    r"则存在正有理数 $w_1, \dots, w_m$ 的一组逐次下界阈值——其中 $w_i$ 的阈值仅依赖于 $(m, K, w_0, v_0, \theta)$ 及此前已选定的权重 $w_1, \dots, w_{i-1}$——具有如下性质。令 $W = (w_0, w_1, \dots, w_m)$ 及 $V = (v_0, w_1/\theta, \dots, w_m/\theta)$。对任意复数 $c_{ji}$（$0 \le j < K$，$1 \le i \le m$），只要对每个 $i$ 均有 $c_{0i}, \dots, c_{K-1,i}$ 两两互异，那么线性映射",

    r"with $G_i(t) = \log(1+t)$ is surjective for all sufficiently large, sufficiently divisible integers $H$. The divisibility condition on $H$ depends only on $W$ and $V$, while the lower threshold on $H$ may also depend on the points $c_{ji}$.":
    r"（其中 $G_i(t) = \log(1+t)$）对一切充分大且充分高度可整除的整数 $H$ 均为满射。对 $H$ 的整除性要求仅依赖于 $W$ 与 $V$，而 $H$ 的下界阈值还允许依赖于节点 $c_{ji}$。",

    r"Setup of the interpolation matrix": r"插值矩阵的构造",

    r"Fix parameters $m, K \ge 1$ and $w_0, v_0, \theta \in \Q \cap (0,\infty)$ with $0 < \theta < 1$ satisfying~\eqref{eq:vol-hyp}, together with $F > 2/\theta$ and $\delta > 0$. Because the weight thresholds of Theorem~\ref{thm:interp} do not depend on the centers $c_{ji}$, we may pick $m$ pairs $(p_i, q_i)$ ($1 \le i \le m$) successively from our convergent profile tail such that $q_i \ge 2$, $p_i > 0$, $|\pi - p_i/q_i| \le q_i^{-\nu}$, \eqref{eq:profile-box} holds for each $(p_i, q_i)$, and the weights $w_i = \lceil \log q_i \rceil \in \Z_{\ge 1}$ satisfy the successive thresholds of Theorem~\ref{thm:interp}. Set":
    r"固定参数 $m, K \ge 1$ 与满足 $0 < \theta < 1$ 及~\eqref{eq:vol-hyp} 的有理数 $w_0, v_0, \theta \in \Q \cap (0,\infty)$，再取 $F > 2/\theta$ 与 $\delta > 0$。由于定理~\ref{thm:interp} 的权重阈值不依赖于插值中心 $c_{ji}$，我们可在收敛分布子列的尾部逐次挑选 $m$ 对 $(p_i, q_i)$（$1 \le i \le m$），使 $q_i \ge 2$，$p_i > 0$，$|\pi - p_i/q_i| \le q_i^{-\nu}$，每对均满足~\eqref{eq:profile-box}，且权重 $w_i = \lceil \log q_i \rceil \in \Z_{\ge 1}$ 满足定理~\ref{thm:interp} 的逐次阈值。令",

    r"Since $F > 2/\theta$, we have $v_0 T_i \ge F w_i > w_i/\theta$, so $G_i(t) - \log(1+t)$ has $V$-weight strictly exceeding $w_i/\theta$. Substituting $u_i \mapsto u_i + G_i(t) - \log(1+t)$ therefore preserves surjectivity in~\eqref{eq:interp-map} with $G_i(t)$ in place of $\log(1+t)$ and distinct centers $c_{ji} = j r_i$ ($0 \le j < K$).":
    r"因为 $F > 2/\theta$，故 $v_0 T_i \ge F w_i > w_i/\theta$，从而 $G_i(t) - \log(1+t)$ 的 $V$-权严格超过 $w_i/\theta$。在 $\mathcal{J}_V(H)$ 中作变量代换 $u_i \mapsto u_i + G_i(t) - \log(1+t)$ 保持~\eqref{eq:interp-map} 的满射性，只是将 $\log(1+t)$ 替换为 $G_i(t)$ 并取互异中心 $c_{ji} = j r_i$（$0 \le j < K$）。",

    r"In the monomial basis of $\mathcal{P}_W(H)$ (columns $\sigma = (h, \alpha)$ with $w_0 h + w \cdot \alpha \le H$) and coefficient basis of $\bigoplus_{j=0}^{K-1} \mathcal{J}_V(H)$ (rows $\rho = (j, s, \beta)$ with $0 \le j < K$ and $v_0 s + (w \cdot \beta)/\theta < H$), this map has $(\rho, \sigma)$-entry":
    r"在 $\mathcal{P}_W(H)$ 的单项式基（列指标 $\sigma = (h, \alpha)$ 满足 $w_0 h + w \cdot \alpha \le H$）与 $\bigoplus_{j=0}^{K-1} \mathcal{J}_V(H)$ 的系数基（行指标 $\rho = (j, s, \beta)$ 满足 $0 \le j < K$ 及 $v_0 s + (w \cdot \beta)/\theta < H$）下，该映射的 $(\rho, \sigma)$ 元为",

    r"For each surjective degree $H$, choose an $M \times M$ full-row nonsingular submatrix $\mathcal{M}_H$ with determinant $\Delta_H = \det \mathcal{M}_H \ne 0$. Write":
    r"对每个满射次数 $H$，取定一个满行非奇异的 $M \times M$ 子矩阵 $\mathcal{M}_H$，记其行列式为 $\Delta_H = \det \mathcal{M}_H \ne 0$。记",

    r"Simplex asymptotics": r"单纯形渐近式",

    r"With all parameters except $H$ fixed, as $H \to \infty$ we have": r"固定除 $H$ 以外的所有参数，当 $H \to \infty$ 时，",

    r"and $0 \le \bar{w}_H \le \theta$ for every $H > 0$.": r"并且对任意 $H > 0$ 恒有 $0 \le \bar{w}_H \le \theta$。",

    r"Each row satisfies $0 \le w \cdot \beta_\rho < \theta(H - v_0 s_\rho) \le \theta H$, so $0 \le \bar{w}_H \le \theta$. Rescaling the defining inequalities $v_0 s + (w \cdot \beta)/\theta < H$ and $w \cdot a \le AH$ by $H^{-1}$ expresses $M/H^{m+1}$ and $N_A(H)/H^m$ as Riemann sums for the simplices $\{s \ge 0,\, \beta \in [0,\infty)^m : v_0 s + (w \cdot \beta)/\theta \le 1\}$ and $\{a \in [0,\infty)^m : w \cdot a \le A\}$, whose boundaries have measure zero. Evaluating their volumes gives both asymptotics.":
    r"每一行均满足 $0 \le w \cdot \beta_\rho < \theta(H - v_0 s_\rho) \le \theta H$，故 $0 \le \bar{w}_H \le \theta$。将定义不等式 $v_0 s + (w \cdot \beta)/\theta < H$ 与 $w \cdot a \le AH$ 同除以 $H$，即可将 $M/H^{m+1}$ 与 $N_A(H)/H^m$ 分别表为单纯形 $\{s \ge 0,\, \beta \in [0,\infty)^m : v_0 s + (w \cdot \beta)/\theta \le 1\}$ 与 $\{a \in [0,\infty)^m : w \cdot a \le A\}$（边界测度均为零）的 Riemann 和。计算其体积即得两式渐近式。",

    r"The analytic upper bound": r"解析上界",

    r"Because~\cite{openai2026} states its analytic bound under $\nu > 2$ while our mixed exponent $\nu = s_0 - \tau > 0$ can be arbitrarily small, we verify here that the estimate holds for all $\nu > 0$ and all denominators $q_i \ge 2$.":
    r"由于文献~\cite{openai2026} 在 $\nu > 2$ 的假设下陈述其解析上界，而本文混合情形中的有效逼近指数 $\nu = s_0 - \tau > 0$ 可以任意小，我们在此自洽验证该估计对一切 $\nu > 0$ 及一切分母 $q_i \ge 2$ 均成立。",

    r"Analytic upper bound": r"解析上界",

    r"Let $0 < A, \eta < 1$, and set $c = (\log 2)/4$. For every degree $H > 0$ at which $\mathcal{M}_H$ is defined,":
    r"设 $0 < A, \eta < 1$，记 $c = (\log 2)/4$。对 $\mathcal{M}_H$ 有定义的任意次数 $H > 0$，",

    r"where": r"其中",

    r"and $o(1) \to 0$ as $H \to \infty$, uniformly over the choice of the $M$ columns of $\mathcal{M}_H$.":
    r"且当 $H \to \infty$ 时，$o(1) \to 0$ 关于 $\mathcal{M}_H$ 所选 $M$ 列一致成立。",

    r"Put $\omega = 2\pi\ii$. For each $a \in \N^m$ and each selected column monomial $P(Y, X) = Y^h X^\alpha$, define the entire function $f_{a,P}(z) = [u^a] P(e^z, z + u_1, \dots, z + u_m) = \binom{\alpha}{a} e^{hz} z^{|\alpha|-|a|}$.":
    r"记 $\omega = 2\pi\ii$。对每个 $a \in \N^m$ 及每个所选列单项式 $P(Y, X) = Y^h X^\alpha$，定义整函数 $f_{a,P}(z) = [u^a] P(e^z, z + u_1, \dots, z + u_m) = \binom{\alpha}{a} e^{hz} z^{|\alpha|-|a|}$。",

    r"\emph{Step 1: Exact row translation.} Set $\epsilon_i = j(r_i - \omega)$ and $\tau_i(t) = G_i(t) - \log(1+t)$. Writing $z = j\omega + \log(1+t)$ gives $e^z = 1+t$ and $j r_i + G_i(t) + u_i = z + u_i + \epsilon_i + \tau_i(t)$. Expanding~\eqref{eq:bilat-entry} first in $u$ and then by the binomial theorem in $\epsilon_i + \tau_i(t)$ expresses each entry as":
    r"\emph{第一步：精确行平移展开。} 令 $\epsilon_i = j(r_i - \omega)$ 及 $\tau_i(t) = G_i(t) - \log(1+t)$。记 $z = j\omega + \log(1+t)$，则 $e^z = 1+t$ 且 $j r_i + G_i(t) + u_i = z + u_i + \epsilon_i + \tau_i(t)$。将~\eqref{eq:bilat-entry} 先对 $u$ 展开，再对 $\epsilon_i + \tau_i(t)$ 应用二项式定理，可将每个矩阵元写作",

    r"where $\xi_{\rho;\, a, \gamma, k} = \binom{a}{\beta}\binom{a-\beta}{\gamma}\bigl(\prod_{i=1}^m \epsilon_i^{a_i - \beta_i - \gamma_i}\bigr)\bigl([t^k]\prod_{i=1}^m \tau_i(t)^{\gamma_i}\bigr)$ does not depend on $P$. Since $w_i \ge 1$ and $s < H/v_0$, each row $\rho$ is a linear combination of at most $Q_H = (\lfloor H \rfloor + 1)^{2m} (\lfloor H/v_0 \rfloor + 1)$ row vectors $\bigl([t^\ell] f_{a,P}(j\omega + \log(1+t))\bigr)_P$ with $a \ge \beta$, $w \cdot a \le H$, and $0 \le \ell \le s$.":
    r"其中 $\xi_{\rho;\, a, \gamma, k} = \binom{a}{\beta}\binom{a-\beta}{\gamma}\bigl(\prod_{i=1}^m \epsilon_i^{a_i - \beta_i - \gamma_i}\bigr)\bigl([t^k]\prod_{i=1}^m \tau_i(t)^{\gamma_i}\bigr)$ 不依赖于 $P$。由 $w_i \ge 1$ 与 $s < H/v_0$，每行 $\rho$ 至多是 $Q_H = (\lfloor H \rfloor + 1)^{2m} (\lfloor H/v_0 \rfloor + 1)$ 个行向量 $\bigl([t^\ell] f_{a,P}(j\omega + \log(1+t))\bigr)_P$（满足 $a \ge \beta$，$w \cdot a \le H$，$0 \le \ell \le s$）的线性组合。",

    r"Whenever $\xi_{\rho;\, a, \gamma, k} \ne 0$, vanishing of $\tau_i(t)$ to order $T_i \ge F w_i / v_0$ forces $w \cdot \gamma \le v_0 k / F < H/F$. On $|t| = 1/2$, $|\tau_i(t)| \le \sum_{n \ge T_i} 2^{-n}/n \le 1$, so Cauchy's estimate gives $|[t^k]\prod_i \tau_i(t)^{\gamma_i}| \le 2^k \le \exp(H(\log 2)/v_0)$. Furthermore, $w_i < \log q_i + 1$ and $\nu > 0$ imply $|\epsilon_i| \le 2K q_i^{-\nu} < 2K e^{\nu - \nu w_i}$. Since $\binom{a}{\beta}\binom{a-\beta}{\gamma} \le 4^{|a|}$ and $|a| \le H/w_*$, we obtain":
    r"只要 $\xi_{\rho;\, a, \gamma, k} \ne 0$，由于 $\tau_i(t)$ 至少以 $T_i \ge F w_i / v_0$ 阶在原点为零，必有 $w \cdot \gamma \le v_0 k / F < H/F$。在圆周 $|t| = 1/2$ 上，$|\tau_i(t)| \le \sum_{n \ge T_i} 2^{-n}/n \le 1$，故 Cauchy 估计给出 $|[t^k]\prod_i \tau_i(t)^{\gamma_i}| \le 2^k \le \exp(H(\log 2)/v_0)$。此外，$w_i < \log q_i + 1$ 与 $\nu > 0$ 推出 $|\epsilon_i| \le 2K q_i^{-\nu} < 2K e^{\nu - \nu w_i}$。再由 $\binom{a}{\beta}\binom{a-\beta}{\gamma} \le 4^{|a|}$ 及 $|a| \le H/w_*$，得到",

    r"\emph{Step 2: Degree collisions.} Expanding $\Delta_H$ by multilinearity produces at most $Q_H^M$ terms $(\prod_\rho \xi_\rho)\det\mathcal{T}$, where row $\rho$ of $\mathcal{T}$ is $\bigl([t^{\ell_\rho}] f_{a_\rho, P}(j_\rho\omega + \log(1+t))\bigr)_P$. Let $n_a = \#\{\rho : a_\rho = a\}$. Put $R_0 = 100K$ and $E_{\mathrm{hol}} = 100K/w_0 + \log(200K)/w_*$. For $|z| \le R_0$, every selected column satisfies $|f_{a,P}(z)| \le 2^{|\alpha|} e^{h R_0} R_0^{|\alpha|} \le e^{H E_{\mathrm{hol}}}$. Expanding $f_{a,P}(z) = \sum_{n=0}^{\infty} c_{a,n,P}(z/R_0)^n$, Cauchy's estimate gives $|c_{a,n,P}| \le e^{H E_{\mathrm{hol}}}$, while on $|t| = 1/2$, $|j_\rho \omega + \log(1+t)| \le 2\pi(K-1) + \log 2 < R_0/2$ yields $\bigl|[t^{\ell_\rho}]((j_\rho\omega + \log(1+t))/R_0)^n\bigr| \le 2^{H/v_0} 2^{-n}$. Expanding $\det\mathcal{T}$ over all degree tuples $(n_\rho) \in \N^M$, any tuple with $(a_\rho, n_\rho) = (a_{\rho'}, n_{\rho'})$ for $\rho \ne \rho'$ produces equal rows and vanishes, forcing $\sum_\rho n_\rho \ge \sum_a \binom{n_a}{2} = \frac{1}{2}\sum_a n_a^2 - \frac{M}{2}$. Splitting $2^{-n_\rho} = 2^{-n_\rho/2} 2^{-n_\rho/2}$ and summing freely yields":
    r"\emph{第二步：次数碰撞估计。} 按多重线性展开 $\Delta_H$ 至多得到 $Q_H^M$ 项 $(\prod_\rho \xi_\rho)\det\mathcal{T}$，其中 $\mathcal{T}$ 的第 $\rho$ 行为 $\bigl([t^{\ell_\rho}] f_{a_\rho, P}(j_\rho\omega + \log(1+t))\bigr)_P$。记 $n_a = \#\{\rho : a_\rho = a\}$，取 $R_0 = 100K$ 并令 $E_{\mathrm{hol}} = 100K/w_0 + \log(200K)/w_*$。在 $|z| \le R_0$ 上，每个所选列均满足 $|f_{a,P}(z)| \le 2^{|\alpha|} e^{h R_0} R_0^{|\alpha|} \le e^{H E_{\mathrm{hol}}}$。将 $f_{a,P}(z) = \sum_{n=0}^{\infty} c_{a,n,P}(z/R_0)^n$ 展开，Cauchy 估计给出 $|c_{a,n,P}| \le e^{H E_{\mathrm{hol}}}$；同时在 $|t| = 1/2$ 上，由 $|j_\rho \omega + \log(1+t)| \le 2\pi(K-1) + \log 2 < R_0/2$ 得 $\bigl|[t^{\ell_\rho}]((j_\rho\omega + \log(1+t))/R_0)^n\bigr| \le 2^{H/v_0} 2^{-n}$。将 $\det\mathcal{T}$ 对所有次数元组 $(n_\rho) \in \N^M$ 展开，任何满足 $(a_\rho, n_\rho) = (a_{\rho'}, n_{\rho'})$（$\rho \ne \rho'$）的元组都会导致两行相同从而使行列式为零，于是必有 $\sum_\rho n_\rho \ge \sum_a \binom{n_a}{2} = \frac{1}{2}\sum_a n_a^2 - \frac{M}{2}$。将因子拆为 $2^{-n_\rho} = 2^{-n_\rho/2} 2^{-n_\rho/2}$ 并自由求和即得",

    r"\emph{Step 3: Dichotomy.} If at least $\eta M$ rows have $w \cdot a_\rho \le AH$, Cauchy--Schwarz gives $\sum_a n_a^2 \ge \eta^2 M^2 / N_A(H)$ while $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge 0$. Otherwise, more than $(1-\eta)M$ rows satisfy $w \cdot a_\rho > AH$, yielding $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge MH(A(1-\eta) - \bar{w}_H)$. Taking logarithms and dividing by $MH$ adds $(\log(M!) + M\log Q_H + O(M))/(MH)$, which vanishes as $H \to \infty$ by Lemma~\ref{lem:simplex}, proving~\eqref{eq:bilat-analytic}.":
    r"\emph{第三步：二分估计。} 若至少有 $\eta M$ 行满足 $w \cdot a_\rho \le AH$，则由 Cauchy–Schwarz 不等式有 $\sum_a n_a^2 \ge \eta^2 M^2 / N_A(H)$ 且 $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge 0$。否则，有超过 $(1-\eta)M$ 行满足 $w \cdot a_\rho > AH$，从而 $\sum_\rho w \cdot (a_\rho - \beta_\rho) \ge MH(A(1-\eta) - \bar{w}_H)$。取对数并除以 $MH$ 后，附加项 $(\log(M!) + M\log Q_H + O(M))/(MH)$ 随 $H \to \infty$ 由引理~\ref{lem:simplex} 趋于零，即证得~\eqref{eq:bilat-analytic}。",

    # Section 3
    r"Dual row decompositions and two-sided divisibility": r"对偶行分解与双边整除性",

    r"When every denominator is a power of a single base $b$, one expansion of the cleared interpolation minor suffices~\cite{yu2026}. In our mixed setting, numerator primes must extract divisors of $p_i$ while denominator primes must extract divisors of $q_i$. The crucial observation is that the \emph{exact same} cleared Gaussian-integer matrix admits two dual row expansions tailored to those two sides.":
    r"当每个分母都是单一基数 $b$ 的幂时，对清分母后的插值子式作一种展开便已足够~\cite{yu2026}。但在本文的混合情形中，分子素数必须提取 $p_i$ 的因子，而分母素数必须提取 $q_i$ 的因子。最关键的观察在于：\emph{完全同一个}清分母后的高斯整数矩阵同时允许分别针对这两侧的两种对偶行展开。",

    r"A multilinear mechanism for dual prime divisibility": r"双边素数整除性的多重线性机制",

    r"Let $d_i = \lcm(1, \dots, T_i - 1)$ (with $d_i = 1$ when $T_i = 1$) and set":
    r"令 $d_i = \lcm(1, \dots, T_i - 1)$（当 $T_i = 1$ 时 $d_i = 1$），并记",

    r"Rescale each column $\sigma = (h, \alpha)$ of $\mathcal{M}_H$ by $q^\alpha$ and each row $\rho = (j, s, \beta)$ by $D_H q^{-\beta}$ to obtain the cleared matrix $\widetilde{\mathcal{M}}_H$:":
    r"将 $\mathcal{M}_H$ 的每一列 $\sigma = (h, \alpha)$ 乘以 $q^\alpha$，并将每一行 $\rho = (j, s, \beta)$ 乘以 $D_H q^{-\beta}$，得到整化后的矩阵 $\widetilde{\mathcal{M}}_H$：",

    r"To verify the second equality, expand $[u^\beta]\prod_i (j r_i + G_i(t) + u_i)^{\alpha_i} = \binom{\alpha}{\beta}\prod_i (j r_i + G_i(t))^{\alpha_i - \beta_i}$ in~\eqref{eq:bilat-entry}, absorb $q_i^{\alpha_i - \beta_i}$ via $q_i r_i = 2\ii p_i$, and compare with the $u^\beta$ coefficient of the right-hand side.":
    r"为验证第二个等式，将~\eqref{eq:bilat-entry} 展开为 $[u^\beta]\prod_i (j r_i + G_i(t) + u_i)^{\alpha_i} = \binom{\alpha}{\beta}\prod_i (j r_i + G_i(t))^{\alpha_i - \beta_i}$，借助 $q_i r_i = 2\ii p_i$ 吸收因子 $q_i^{\alpha_i - \beta_i}$，再与右端关于 $u^\beta$ 的系数逐项比较即得。",

    r"To see in miniature why a single determinant extracts divisors from \emph{both} $p_i$ and $q_i$, consider an integer $2 \times 2$ row-entry of the form $(2\ii j p + q G(t) + u)^\alpha$.":
    r"为了在微观尺度上看清单个行列式为何能同时从 $p_i$ 与 $q_i$ 两侧提取公因子，不妨考察形如 $(2\ii j p + q G(t) + u)^\alpha$ 的 $2 \times 2$ 行元微缩模型：",

    r"Viewing $2\ii j p$ as the perturbation of $q G(t) + u$ writes row $\rho$ as a combination of $j$-independent vectors built from $(q G(t) + u)^\alpha$ weighted by powers of $2\ii j p$; avoiding repeated labels extracts powers of $p$.":
    r"若将 $2\ii j p$ 视为对 $q G(t) + u$ 的扰动，则可将行 $\rho$ 表为由 $(q G(t) + u)^\alpha$ 构造的与 $j$ 无关的基向量之线性组合，系数带有 $2\ii j p$ 的幂次；借助避免基向量指标重复即提取出 $p$ 的幂次。",

    r"Viewing $q G(t)$ as the perturbation of $2\ii j p + u$ writes the \emph{same} row $\rho$ as a combination of monomial vectors built from $(2\ii j p + u)^\alpha$ weighted by powers of $q$; avoiding repeated labels extracts powers of $q$.":
    r"反之，若将 $q G(t)$ 视为对 $2\ii j p + u$ 的扰动，则可将\emph{同一}行 $\rho$ 表为由 $(2\ii j p + u)^\alpha$ 构造的单项式向量的线性组合，系数带有 $q$ 的幂次；借助避免指标重复即提取出 $q$ 的幂次。",

    r"Because $\det \widetilde{\mathcal{M}}_H \in \Z[\ii]$ is a single algebraic number invariant under how we expand it, distinct prime powers dividing it multiply cleanly. We first record the abstract ring divisibility lemma~\cite[Lemma~3.1]{yu2026}.":
    r"由于 $\det \widetilde{\mathcal{M}}_H \in \Z[\ii]$ 是同一个不依赖于展开方式的代数整数，整除它的互素素数幂可以直接相乘。我们先记录抽象的环整除引理~\cite[Lemma~3.1]{yu2026}。",

    r"Determinant divisibility over a commutative ring": r"交换环上的行列式整除引理",

    r"Let $R$ be a commutative ring, let $I$ and $J$ be finite index sets, and let $b \in R$. Suppose a matrix $U = (U_{i,k})_{i,k \in I}$ over $R$ admits a row decomposition":
    r"设 $R$ 为交换环，$I$ 与 $J$ 为有限指标集，$b \in R$。假设 $R$ 上的矩阵 $U = (U_{i,k})_{i,k \in I}$ 允许按行分解",

    r"where $c_{i, j} \in R$, $v_j \in R^I$, and $e(i, j) \in \N$. Suppose further that there exist functions $e_0 : I \to \N$ and $e_1 : J \to \N$, an integer $A_0 \in \N$, and a subset $J_{\mathrm{low}} \subseteq J$ such that:":
    r"其中 $c_{i, j} \in R$，$v_j \in R^I$，$e(i, j) \in \N$。再假设存在函数 $e_0 : I \to \N$、$e_1 : J \to \N$，非负整数 $A_0 \in \N$ 及子集 $J_{\mathrm{low}} \subseteq J$ 使得：",

    r"whenever $c_{i, j} \ne 0$, we have $e(i, j) = e_1(j) - e_0(i) \ge 0$, and":
    r"每当 $c_{i, j} \ne 0$ 时，都有 $e(i, j) = e_1(j) - e_0(i) \ge 0$，且",

    r"for every $j \in J \setminus J_{\mathrm{low}}$, we have $e_1(j) \ge A_0$.":
    r"对每个 $j \in J \setminus J_{\mathrm{low}}$，都有 $e_1(j) \ge A_0$。",

    r"Then $b^\kappa$ divides $\det U$ in $R$, where $\kappa = \max\bigl\{0,\; (|I| - |J_{\mathrm{low}}|) A_0 - \sum_{i \in I} e_0(i)\bigr\}$.":
    r"则 $b^\kappa$ 在环 $R$ 中整除 $\det U$，其中 $\kappa = \max\bigl\{0,\; (|I| - |J_{\mathrm{low}}|) A_0 - \sum_{i \in I} e_0(i)\bigr\}$。",

    r"Expanding $\det U$ by row multilinearity gives $\sum_{\tau : I \to J} \bigl(\prod_{i \in I} b^{e(i, \tau(i))} c_{i, \tau(i)}\bigr) \det(v_{\tau(i)})_{i \in I}$. Non-injective maps $\tau$ repeat a row and vanish, and maps with some $c_{i, \tau(i)} = 0$ also vanish. For every remaining injective map $\tau$, at least $|I| - |J_{\mathrm{low}}|$ elements $i \in I$ satisfy $\tau(i) \notin J_{\mathrm{low}}$, hence $e_1(\tau(i)) \ge A_0$. By~(i), each $e(i, \tau(i)) = e_1(\tau(i)) - e_0(i) \ge 0$, so summing over $i \in I$ shows $\sum_{i \in I} e(i, \tau(i)) \ge \max\bigl\{0, (|I| - |J_{\mathrm{low}}|) A_0 - \sum_{i \in I} e_0(i)\bigr\} = \kappa$. Thus $b^\kappa$ divides every surviving term, and hence divides $\det U$.":
    r"按行多重线性展开 $\det U$ 得 $\sum_{\tau : I \to J} \bigl(\prod_{i \in I} b^{e(i, \tau(i))} c_{i, \tau(i)}\bigr) \det(v_{\tau(i)})_{i \in I}$。非单射的 $\tau$ 会导致行向量重复而为零，存在 $c_{i, \tau(i)} = 0$ 的映射亦为零。对余下的每个单射 $\tau$，至少有 $|I| - |J_{\mathrm{low}}|$ 个元素 $i \in I$ 满足 $\tau(i) \notin J_{\mathrm{low}}$，从而 $e_1(\tau(i)) \ge A_0$。由条件~(i)，每项 $e(i, \tau(i)) = e_1(\tau(i)) - e_0(i) \ge 0$，对 $i \in I$ 求和便得 $\sum_{i \in I} e(i, \tau(i)) \ge \max\bigl\{0, (|I| - |J_{\mathrm{low}}|) A_0 - \sum_{i \in I} e_0(i)\bigr\} = \kappa$。因此 $b^\kappa$ 整除每个非零展开项，从而整除 $\det U$。",

    r"The numerator and denominator row decompositions": r"分子与分母行分解",

    r"Let $\mathcal{A}_H = \{a \in \N^m : w \cdot a \le H\}$. Define the two finite label sets":
    r"记 $\mathcal{A}_H = \{a \in \N^m : w \cdot a \le H\}$，并定义如下两个有限指标集：",

    r"For each $(s', a) \in \mathcal{J}^{\mathrm{num}}_H$ and each selected column $\sigma = (h, \alpha)$, put":
    r"对每个 $(s', a) \in \mathcal{J}^{\mathrm{num}}_H$ 及每个所选列 $\sigma = (h, \alpha)$，定义",

    r"since $\alpha_i \le \lfloor H/w_i \rfloor$ and $d_i G_i(t) \in \Z[t]$ guarantee integrality. For each $(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H$ and $\sigma = (h, \alpha)$, define":
    r"其中由 $\alpha_i \le \lfloor H/w_i \rfloor$ 与 $d_i G_i(t) \in \Z[t]$ 保证了整性。对每个 $(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H$ 及 $\sigma = (h, \alpha)$，定义",

    r"which lies in $\Z[\ii]$ cleanly with our polynomial convention $0^0 = 1$ when $j' = 0$ and $\alpha_i = a_i$.":
    r"在约定 $0^0 = 1$（处理 $j' = 0$ 且 $\alpha_i = a_i$ 的情形）下，它自然落在 $\Z[\ii]$ 中。",

    r"Dual row decompositions": r"对偶行分解",

    r"For every prime $\ell \in S$, define the $\ell$-adic weight function $e_\ell(a) = \sum_{i=1}^m n_\ell(p_i, q_i) a_i$ for $a \in \N^m$. Let $\rho = (j, s, \beta)$ be any row of $\mathcal{M}_H$.":
    r"对每个素数 $\ell \in S$，在 $\N^m$ 上定义 $\ell$-adic 权函数 $e_\ell(a) = \sum_{i=1}^m n_\ell(p_i, q_i) a_i$。设 $\rho = (j, s, \beta)$ 为 $\mathcal{M}_H$ 的任意一行。",

    r"\textbf{Numerator decomposition.} For $(s', a) \in \mathcal{J}^{\mathrm{num}}_H$, put":
    r"\textbf{分子分解。} 对 $(s', a) \in \mathcal{J}^{\mathrm{num}}_H$，记",

    r"where $\ell \in S_{\mathrm{num}}$. Then $c^{\mathrm{num}}_{\rho;\, s', a} \in \Z[\ii]$ and":
    r"其中 $\ell \in S_{\mathrm{num}}$。则 $c^{\mathrm{num}}_{\rho;\, s', a} \in \Z[\ii]$ 且",

    r"\textbf{Denominator decomposition.} For $(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H$, put":
    r"\textbf{分母分解。} 对 $(j', k, a) \in \mathcal{J}^{\mathrm{den}}_H$，记",

    r"where $\ell \in S_{\mathrm{den}}$. Then $c^{\mathrm{den}}_{\rho;\, j', k, a} \in \Z$ and":
    r"其中 $\ell \in S_{\mathrm{den}}$。则 $c^{\mathrm{den}}_{\rho;\, j', k, a} \in \Z$ 且",

    r"For~(a), put $Q_{\sigma}(t, u) = D_H (1+t)^h \prod_{i=1}^m (q_i G_i(t) + u_i)^{\alpha_i}$. Since $v_0 s < H$, we have $s \le \lfloor H/v_0 \rfloor$, and $w \cdot \alpha \le H$ forces $[u^a] Q_\sigma(t, u) = 0$ unless $w \cdot a \le H$. Applying the polynomial shift identity $[u^\beta] Q_\sigma(t, u + z) = \sum_{a \ge \beta} \binom{a}{\beta} z^{a-\beta} [u^a] Q_\sigma(t, u)$ with $z_i = 2\ii j p_i$ in~\eqref{eq:bilat-cleared} yields~\eqref{eq:decomp-num}. Whenever $\ell \in S_{\mathrm{num}}$ and $a \ge \beta$, we have $n_\ell(p_i, q_i) = v_\ell(p_i)$, so $\ell^{e_\ell(a) - e_\ell(\beta)}$ divides $\prod_{i=1}^m p_i^{a_i - \beta_i}$ in $\Z$, proving $c^{\mathrm{num}}_{\rho;\, s', a} \in \Z[\ii]$.":
    r"对~(a)，记 $Q_{\sigma}(t, u) = D_H (1+t)^h \prod_{i=1}^m (q_i G_i(t) + u_i)^{\alpha_i}$。因为 $v_0 s < H$，故 $s \le \lfloor H/v_0 \rfloor$，且 $w \cdot \alpha \le H$ 迫使当 $w \cdot a > H$ 时 $[u^a] Q_\sigma(t, u) = 0$。在~\eqref{eq:bilat-cleared} 中对多变量平移恒等式 $[u^\beta] Q_\sigma(t, u + z) = \sum_{a \ge \beta} \binom{a}{\beta} z^{a-\beta} [u^a] Q_\sigma(t, u)$ 代入 $z_i = 2\ii j p_i$ 即得~\eqref{eq:decomp-num}。每当 $\ell \in S_{\mathrm{num}}$ 且 $a \ge \beta$ 时，都有 $n_\ell(p_i, q_i) = v_\ell(p_i)$，于是 $\ell^{e_\ell(a) - e_\ell(\beta)}$ 在 $\Z$ 中整除 $\prod_{i=1}^m p_i^{a_i - \beta_i}$，证得 $c^{\mathrm{num}}_{\rho;\, s', a} \in \Z[\ii]$。",

    r"For~(b), take $\sigma = (h, \alpha)$. If $\beta_i > \alpha_i$ for some $i$, both sides of~\eqref{eq:decomp-den} vanish. When $\beta \le \alpha$, expanding $[u^\beta]\prod_{i=1}^m (2\ii j p_i + q_i G_i(t) + u_i)^{\alpha_i} = \binom{\alpha}{\beta}\prod_{i=1}^m (2\ii j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$, expanding $(1+t)^h$, and applying the binomial theorem to each factor $(2\ii j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$ with $\binom{\alpha}{\beta}\binom{\alpha-\beta}{a-\beta} = \binom{\alpha}{a}\binom{a}{\beta}$ yields~\eqref{eq:decomp-den} (extending sums over $a \in \mathcal{A}_H$ and $k \le \lfloor H/w_0 \rfloor$ adds only zero terms). Since $a \in \mathcal{A}_H$ gives $a_i - \beta_i \le \lfloor H/w_i \rfloor$ and $d_i G_i(t) \in \Z[t]$, $D_H [t^{s-k}]\prod_{i=1}^m G_i(t)^{a_i - \beta_i}$ is an integer. Moreover, when $\ell \in S_{\mathrm{den}}$, $n_\ell(p_i, q_i) = v_\ell(q_i)$, so $\ell^{e_\ell(a) - e_\ell(\beta)}$ divides $\prod_{i=1}^m q_i^{a_i - \beta_i}$ in $\Z$, showing $c^{\mathrm{den}}_{\rho;\, j', k, a} \in \Z$.":
    r"对~(b)，取 $\sigma = (h, \alpha)$。若存在 $i$ 使 $\beta_i > \alpha_i$，则~\eqref{eq:decomp-den} 两端皆为零。当 $\beta \le \alpha$ 时，先展开 $[u^\beta]\prod_{i=1}^m (2\ii j p_i + q_i G_i(t) + u_i)^{\alpha_i} = \binom{\alpha}{\beta}\prod_{i=1}^m (2\ii j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$，再展开 $(1+t)^h$ 并对每个因子 $(2\ii j p_i + q_i G_i(t))^{\alpha_i - \beta_i}$ 使用二项式定理，配合恒等式 $\binom{\alpha}{\beta}\binom{\alpha-\beta}{a-\beta} = \binom{\alpha}{a}\binom{a}{\beta}$ 即得~\eqref{eq:decomp-den}（将求和扩展到整个 $a \in \mathcal{A}_H$ 与 $k \le \lfloor H/w_0 \rfloor$ 仅增加零项）。由于 $a \in \mathcal{A}_H$ 给出 $a_i - \beta_i \le \lfloor H/w_i \rfloor$ 且 $d_i G_i(t) \in \Z[t]$，故 $D_H [t^{s-k}]\prod_{i=1}^m G_i(t)^{a_i - \beta_i} \in \Z$。此外，当 $\ell \in S_{\mathrm{den}}$ 时 $n_\ell(p_i, q_i) = v_\ell(q_i)$，于是 $\ell^{e_\ell(a) - e_\ell(\beta)}$ 在 $\Z$ 中整除 $\prod_{i=1}^m q_i^{a_i - \beta_i}$，从而 $c^{\mathrm{den}}_{\rho;\, j', k, a} \in \Z$。",

    r"The two-sided arithmetic lower bound": r"双边算术下界",

    r"Write $N_{\mathrm{num}}(H) = (1 + \lfloor H/v_0 \rfloor) N_A(H)$ and $N_{\mathrm{den}}(H) = K (1 + \lfloor H/w_0 \rfloor) N_A(H)$ for the bounds on low-weight labels in $\mathcal{J}^{\mathrm{num}}_H$ and $\mathcal{J}^{\mathrm{den}}_H$, and let $\tau_- = \sum_{\ell \in S} l_\ell$ and $\tau_+ = \sum_{\ell \in S} u_\ell$ from~\eqref{eq:profile-box}.":
    r"记 $N_{\mathrm{num}}(H) = (1 + \lfloor H/v_0 \rfloor) N_A(H)$ 与 $N_{\mathrm{den}}(H) = K (1 + \lfloor H/w_0 \rfloor) N_A(H)$ 分别为 $\mathcal{J}^{\mathrm{num}}_H$ 与 $\mathcal{J}^{\mathrm{den}}_H$ 中低权指标个数的上界，并令~\eqref{eq:profile-box} 中的 $\tau_- = \sum_{\ell \in S} l_\ell$ 与 $\tau_+ = \sum_{\ell \in S} u_\ell$。",

    r"Two-sided arithmetic lower bound": r"双边算术下界",

    r"Let $0 < A, \eta < 1$, and put $\Lambda = 4\log 2$. For any degree $H > 0$ at which $\mathcal{M}_H$ is defined and satisfies":
    r"设 $0 < A, \eta < 1$，令 $\Lambda = 4\log 2$。对 $\mathcal{M}_H$ 有定义且满足",

    r"we have": r"的任意次数 $H > 0$，我们有",

    r"Fix any prime $\ell \in S$, and put $A_\ell = \lceil l_\ell A H / \log \ell \rceil \in \N$ (since $l_\ell \ge 0$, $A, H > 0$, $\log \ell > 0$). Let $J_{\mathrm{low}}$ consist of those labels in $\mathcal{J}^{\mathrm{num}}_H$ (if $\ell \in S_{\mathrm{num}}$) or $\mathcal{J}^{\mathrm{den}}_H$ (if $\ell \in S_{\mathrm{den}}$) with $w \cdot a \le A H$. By~\eqref{eq:bilat-low}, $|J_{\mathrm{low}}| \le \eta M$. For every high label $w \cdot a > AH$, \eqref{eq:profile-box} gives":
    r"任取素数 $\ell \in S$，令 $A_\ell = \lceil l_\ell A H / \log \ell \rceil \in \N$（因为 $l_\ell \ge 0$，$A, H > 0$ 且 $\log \ell > 0$）。令 $J_{\mathrm{low}}$ 由 $\mathcal{J}^{\mathrm{num}}_H$（当 $\ell \in S_{\mathrm{num}}$ 时）或 $\mathcal{J}^{\mathrm{den}}_H$（当 $\ell \in S_{\mathrm{den}}$ 时）中满足 $w \cdot a \le A H$ 的指标组成。由~\eqref{eq:bilat-low} 可知 $|J_{\mathrm{low}}| \le \eta M$。对每个高权指标 $w \cdot a > AH$，\eqref{eq:profile-box} 给出",

    r"so $e_\ell(a) \ge A_\ell$. Applying Lemma~\ref{lem:ring-dvd} in $R = \Z[\ii]$ to $U = \widetilde{\mathcal{M}}_H$ via Lemma~\ref{lem:dual-decomp} with $e_0(\rho) = e_\ell(\beta_\rho)$, $e_1 = e_\ell(a)$, and $b = \ell$ shows that $\ell^{b_\ell}$ divides $\det \widetilde{\mathcal{M}}_H$ in $\Z[\ii]$, where":
    r"从而 $e_\ell(a) \ge A_\ell$。利用引理~\ref{lem:dual-decomp}，在环 $R = \Z[\ii]$ 中对 $U = \widetilde{\mathcal{M}}_H$ 取 $e_0(\rho) = e_\ell(\beta_\rho)$、$e_1 = e_\ell(a)$ 与 $b = \ell$ 应用引理~\ref{lem:ring-dvd}，即得 $\ell^{b_\ell}$ 在 $\Z[\ii]$ 中整除 $\det \widetilde{\mathcal{M}}_H$，其中",

    r"Because $\det \widetilde{\mathcal{M}}_H = X + \ii Y \in \Z[\ii]$ is divisible by $\ell^{b_\ell}$ for each $\ell \in S$, both integers $X, Y \in \Z$ are divisible by $\ell^{b_\ell}$ for every $\ell \in S$, and hence by $\prod_{\ell \in S} \ell^{b_\ell}$. Since $\det \widetilde{\mathcal{M}}_H \ne 0$, at least one of $|X|, |Y|$ is positive, so $|\det \widetilde{\mathcal{M}}_H| \ge \prod_{\ell \in S} \ell^{b_\ell}$ (including when $S = \varnothing$). Using $M - |J_{\mathrm{low}}| \ge (1-\eta)M$, $A_\ell \log \ell \ge l_\ell AH$, and~\eqref{eq:profile-box} on $\sum_\rho e_\ell(\beta_\rho) \log \ell \le u_\ell \sum_\rho w \cdot \beta_\rho = u_\ell M H \bar{w}_H$, summing over $\ell \in S$ yields":
    r"由于 $\det \widetilde{\mathcal{M}}_H = X + \ii Y \in \Z[\ii]$ 对每个 $\ell \in S$ 均被 $\ell^{b_\ell}$ 整除，两个整数 $X, Y \in \Z$ 对一切 $\ell \in S$ 均被 $\ell^{b_\ell}$ 整除，从而被乘积 $\prod_{\ell \in S} \ell^{b_\ell}$ 整除。因为 $\det \widetilde{\mathcal{M}}_H \ne 0$，$|X|, |Y|$ 中至少有一个正整数，故 $|\det \widetilde{\mathcal{M}}_H| \ge \prod_{\ell \in S} \ell^{b_\ell}$（包括 $S = \varnothing$ 的情形）。利用 $M - |J_{\mathrm{low}}| \ge (1-\eta)M$、$A_\ell \log \ell \ge l_\ell AH$ 以及由~\eqref{eq:profile-box} 得到的 $\sum_\rho e_\ell(\beta_\rho) \log \ell \le u_\ell \sum_\rho w \cdot \beta_\rho = u_\ell M H \bar{w}_H$，对 $\ell \in S$ 求和即得",

    r"On the other hand, undoing the column and row rescalings in~\eqref{eq:bilat-cleared} gives":
    r"另一方面，还原~\eqref{eq:bilat-cleared} 中的行、列缩放因子得",

    r"Here $\sum_\sigma \sum_{i=1}^m \alpha_{\sigma,i}\log q_i \le \sum_\sigma w \cdot \alpha_\sigma \le MH$. Using $\log q_i > w_i - 1$ and $\sum_{i=1}^m \beta_{\rho, i} \le (w \cdot \beta_\rho)/w_*$, we have":
    r"其中 $\sum_\sigma \sum_{i=1}^m \alpha_{\sigma,i}\log q_i \le \sum_\sigma w \cdot \alpha_\sigma \le MH$。利用 $\log q_i > w_i - 1$ 与 $\sum_{i=1}^m \beta_{\rho, i} \le (w \cdot \beta_\rho)/w_*$，有",

    r"since $\bar{w}_H \le \theta$ by Lemma~\ref{lem:simplex}.": r"其中用到了引理~\ref{lem:simplex} 中的 $\bar{w}_H \le \theta$。",

    r"Finally, to bound $\log D_H$, we recall the elementary bound $\log \lcm(1, \dots, N) \le \Lambda N$ for every integer $N \ge 0$. For $N = 0$ both sides vanish; for $\ell \ge 1$, any prime power $p^r \in (\ell, 2\ell]$ contributes $1$ to $v_p\bigl(\binom{2\ell}{\ell}\bigr) = \sum_{k \ge 1}\bigl(\lfloor 2\ell/p^k \rfloor - 2\lfloor \ell/p^k \rfloor\bigr)$, while at most one power of $p$ lies in $(\ell, 2\ell]$, so $\lcm(1,\dots,2\ell)/\lcm(1,\dots,\ell)$ divides $\binom{2\ell}{\ell} \le 4^\ell$. Multiplying over $\ell = 1, 2, \dots, 2^r$ with $2^r < N \le 2^{r+1}$ gives $\lcm(1,\dots,N) \le 4^{2^{r+1}-1} < 4^{2N}$, so $\log \lcm(1,\dots,N) \le \Lambda N$. Applying this to $T_i - 1 < F w_i / v_0$ yields":
    r"最后，为估计 $\log D_H$，我们利用初等估计 $\log \lcm(1, \dots, N) \le \Lambda N$（对所有整数 $N \ge 0$）。当 $N = 0$ 时两端皆为零；对 $\ell \ge 1$，任意落在 $(\ell, 2\ell]$ 中的素数幂 $p^r$ 对 $v_p\bigl(\binom{2\ell}{\ell}\bigr) = \sum_{k \ge 1}\bigl(\lfloor 2\ell/p^k \rfloor - 2\lfloor \ell/p^k \rfloor\bigr)$ 贡献 $1$，且同一素数至多有一个幂次落在 $(\ell, 2\ell]$ 中，因此 $\lcm(1,\dots,2\ell)/\lcm(1,\dots,\ell)$ 整除 $\binom{2\ell}{\ell} \le 4^\ell$。沿 $\ell = 1, 2, \dots, 2^r$（$2^r < N \le 2^{r+1}$）累乘即得 $\lcm(1,\dots,N) \le 4^{2^{r+1}-1} < 4^{2N}$，于是 $\log \lcm(1,\dots,N) \le \Lambda N$。将其应用于 $T_i - 1 < F w_i / v_0$ 给出",

    r"Combining these bounds proves~\eqref{eq:bilat-lower}.": r"综合以上各估计即证得~\eqref{eq:bilat-lower}。",

    # Section 4
    r"Parameter selection and proof of Theorem~\ref{thm:main}": r"参数选择与定理~\ref{thm:main} 的证明",

    r"We now choose parameters in strict dependency order (Table~\ref{tab:params}) so that the analytic bound~\eqref{eq:bilat-analytic} and arithmetic bound~\eqref{eq:bilat-lower} contradict one another.":
    r"现在按严格的依赖顺序（见表~\ref{tab:params}）逐次选取参数，使解析上界~\eqref{eq:bilat-analytic} 与算术下界~\eqref{eq:bilat-lower} 产生矛盾。",

    r"Admissible parameter wedge": r"容许参数楔形区",

    r"For every real number $s > 1$, there exist rational numbers $\theta, A, B, C, \eta \in (0, 1)$ with $C > 1$ such that":
    r"对任意实数 $s > 1$，存在满足 $C > 1$ 的有理数 $\theta, A, B, C, \eta \in (0, 1)$ 使得",

    r"and": r"且",

    r"Pick a rational number $\lambda \in \bigl(1/2,\, s/(s+1)\bigr)$, which is nonempty since $s > 1$. For a sufficiently small rational $\delta_0 > 0$, set $\theta = 1 - \delta_0$ and $A = 1 - \lambda \delta_0$. Then $0 < \theta < A < 1$, $\theta - A^2 = (2\lambda - 1)\delta_0 - \lambda^2 \delta_0^2 > 0$, and $s(A - \theta) - (1 - A) = \bigl(s - (s+1)\lambda\bigr)\delta_0 > 0$. Because $A^2 < \theta < A$, the interval $(A/\theta, 1/A)$ is nonempty with $A/\theta > 1$; choose any rational $C$ inside it, forcing $C\theta < 1$ and $A < \min\{1/C, C\theta\}$. Pick any rational $B \in (A, \min\{1/C, C\theta\})$, and finally take a sufficiently small rational $\eta \in (0, 1)$ preserving the strict inequality above.":
    r"任取有理数 $\lambda \in \bigl(1/2,\, s/(s+1)\bigr)$（因为 $s > 1$，该区间非空）。对充分小的正有理数 $\delta_0 > 0$，令 $\theta = 1 - \delta_0$ 且 $A = 1 - \lambda \delta_0$。于是 $0 < \theta < A < 1$，$\theta - A^2 = (2\lambda - 1)\delta_0 - \lambda^2 \delta_0^2 > 0$，且 $s(A - \theta) - (1 - A) = \bigl(s - (s+1)\lambda\bigr)\delta_0 > 0$。由于 $A^2 < \theta < A$，区间 $(A/\theta, 1/A)$ 非空且 $A/\theta > 1$；在其中任取有理数 $C$ 即强迫 $C\theta < 1$ 且 $A < \min\{1/C, C\theta\}$。再任取有理数 $B \in (A, \min\{1/C, C\theta\})$，最后取充分小的正有理数 $\eta \in (0, 1)$ 以保持上述严格不等式成立。",

    r"Strict dependency order of parameter choices in the proof of Theorem~\ref{thm:main}.":
    r"定理~\ref{thm:main} 证明中参数选取的严格依赖顺序。",

    r"Stage": r"阶段",
    r"Parameters chosen": r"所选参数",
    r"Dependencies and governing constraints": r"依赖关系与控制约束",
    r"1": r"1",
    r"$\theta, A, B, C, \eta \in \Q$": r"$\theta, A, B, C, \eta \in \Q$",
    r"Depends on $s_0 - 1 = 1 + \varepsilon/2$, giving $a > \theta$ and $s_0 a - (s_0 - 1)\theta - 1 > 0$":
    r"仅依赖 $s_0 - 1 = 1 + \varepsilon/2$，给出 $a > \theta$ 及 $s_0 a - (s_0 - 1)\theta - 1 > 0$",
    r"2": r"2",
    r"Profile box radius $\delta > 0$": r"分布盒半径 $\delta > 0$",
    r"Small enough that $G = (\nu + \tau_-)a - (\nu + \tau_+ - 1)\theta - 1 > 0$ and $\tau_+ - \tau_- \le 1$":
    r"取足够小使得 $G = (\nu + \tau_-)a - (\nu + \tau_+ - 1)\theta - 1 > 0$ 且 $\tau_+ - \tau_- \le 1$",
    r"3": r"3",
    r"Truncation factor $F > 2/\theta$": r"截断因子 $F > 2/\theta$",
    r"Depends on $\nu, \theta, G$, making $\nu/F < \kappa/4$":
    r"依赖 $\nu, \theta, G$，使 $\nu/F < \kappa/4$",
    r"4": r"4",
    r"Dimension data $m, K, w_0, v_0$": r"维度参数 $m, K, w_0, v_0$",
    r"Ensures $cL > 2$, $N_{\mathrm{num}}/M < \eta/2$, $N_{\mathrm{den}}/M < \eta/2$, and $(w_0, v_0)$ error $< \kappa/4$":
    r"保证 $cL > 2$，$N_{\mathrm{num}}/M < \eta/2$，$N_{\mathrm{den}}/M < \eta/2$，且 $(w_0, v_0)$ 误差项 $< \kappa/4$",
    r"5": r"5",
    r"Pairs $(p_i, q_i)_{i=1}^m$": r"有理数对 $(p_i, q_i)_{i=1}^m$",
    r"Meets Theorem~\ref{thm:interp} thresholds, \eqref{eq:profile-box}, and $w_*$ budget $< \kappa/4$":
    r"满足定理~\ref{thm:interp} 的权重阈值、\eqref{eq:profile-box}，且 $w_*$ 分母预算 $< \kappa/4$",
    r"6": r"6",
    r"Degree $H \to \infty$": r"次数 $H \to \infty$",
    r"Full-row minor $\Delta_H \ne 0$ exists and remainder $o(1) \to 0$":
    r"满行非奇异子式 $\Delta_H \ne 0$ 存在且余项 $o(1) \to 0$",

    r"Proof of Theorem~\ref{thm:main}": r"定理~\ref{thm:main} 的证明",

    r"Recall our reduced counterexample subsequence with limit profile sum $\tau \in [0, 2]$, $s_0 = 2 + \varepsilon/2$, and $\nu = s_0 - \tau > 0$. Write $a = A(1-\eta)$.":
    r"回顾前述既约反例子列：其极限分布总和为 $\tau \in [0, 2]$，$s_0 = 2 + \varepsilon/2$，且 $\nu = s_0 - \tau > 0$。记 $a = A(1-\eta)$。",

    r"\emph{Stages 1--2.} Apply Lemma~\ref{lem:params} with $s = s_0 - 1 = 1 + \varepsilon/2 > 1$ to obtain rational $\theta, A, B, C, \eta \in (0,1)$ and $C > 1$ satisfying~\eqref{eq:param-conds} and $(s_0 - 1)(a - \theta) > 1 - a$, or equivalently":
    r"\emph{第 1--2 阶段。} 对 $s = s_0 - 1 = 1 + \varepsilon/2 > 1$ 应用引理~\ref{lem:params}，得到满足~\eqref{eq:param-conds} 与 $(s_0 - 1)(a - \theta) > 1 - a$ 的有理数 $\theta, A, B, C, \eta \in (0,1)$ 与 $C > 1$，等价地有",

    r"In the box~\eqref{eq:profile-box}, $\tau_- \to \tau$ and $\tau_+ \to \tau$ as $\delta \downarrow 0$. Fix $\delta > 0$ sufficiently small that $\tau_+ - \tau_- \le 1$ and":
    r"在邻域盒~\eqref{eq:profile-box} 中，当 $\delta \downarrow 0$ 时 $\tau_- \to \tau$ 且 $\tau_+ \to \tau$。固定充分小的 $\delta > 0$ 使得 $\tau_+ - \tau_- \le 1$ 且",

    r"noting also that $\nu + \tau_+ \ge \nu + \tau = s_0 > 2$, so $\nu + \tau_+ - 1 > 1 > 0$. Set $\kappa = \min(G, 1/2) > 0$.":
    r"同时注意到 $\nu + \tau_+ \ge \nu + \tau = s_0 > 2$，因此 $\nu + \tau_+ - 1 > 1 > 0$。令 $\kappa = \min(G, 1/2) > 0$。",

    r"\emph{Stages 3--4.} Choose $F > 2/\theta$ large enough that $\nu/F < \kappa/4$. For candidate integers $m \ge 1$, put $K = \lfloor C^m \rfloor$, $w_0 = B^{-m}$, and $v_0 = 2K \theta^m w_0$. Once $m$ is large enough that $K \ge 1$,~\eqref{eq:vol-hyp} holds since $C\theta < 1$. By Lemma~\ref{lem:simplex}, for fixed $m$,":
    r"\emph{第 3--4 阶段。} 选取足够大的 $F > 2/\theta$ 使得 $\nu/F < \kappa/4$。对候选正整数 $m \ge 1$，令 $K = \lfloor C^m \rfloor$，$w_0 = B^{-m}$，$v_0 = 2K \theta^m w_0$。当 $m$ 大到满足 $K \ge 1$ 时，由 $C\theta < 1$ 立刻得到~\eqref{eq:vol-hyp}。对于固定的 $m$，由引理~\ref{lem:simplex} 可知，",

    r"As $m \to \infty$,~\eqref{eq:param-conds} ensures $B/A > 1$, $A/(C\theta) < 1$, $CA < 1$, $CB < 1$, and $C\theta/B > 1$, so $L \to \infty$, both label ratios tend to $0$, $K/w_0 \le (CB)^m \to 0$, and $v_0 \sim 2(C\theta/B)^m \to \infty$. Pick $m$ large enough that $K \ge 1$, $cL > 2$, both label limits lie below $\eta/2$, and $(\Lambda Fm + 2\log 2)/v_0 + 100K/w_0 < \kappa/4$.":
    r"当 $m \to \infty$ 时，条件~\eqref{eq:param-conds} 保证 $B/A > 1$、$A/(C\theta) < 1$、$CA < 1$、$CB < 1$ 且 $C\theta/B > 1$，因此 $L \to \infty$，两个指标比例极限均趋于 $0$，$K/w_0 \le (CB)^m \to 0$，且 $v_0 \sim 2(C\theta/B)^m \to \infty$。固定充分大的 $m$，使得 $K \ge 1$、$cL > 2$、两个指标比值极限均小于 $\eta/2$，且 $(\Lambda Fm + 2\log 2)/v_0 + 100K/w_0 < \kappa/4$。",

    r"\emph{Stages 5--6 and contradiction.} Select $m$ pairs $(p_i, q_i)$ from the profile tail meeting the successive thresholds of Theorem~\ref{thm:interp}, \eqref{eq:profile-box}, and making all $w_*$-denominator terms in $E_{\mathrm{an}} + E_{\mathrm{ar}}$ sum to less than $\kappa/4$. Then $E_{\mathrm{an}} + E_{\mathrm{ar}} < 3\kappa/4$. Pick a sufficiently large surjective degree $H$ for which $\Delta_H \ne 0$, \eqref{eq:bilat-low} holds, $c \eta^2 M / (H N_A(H)) > 3/2$, and $|o(1)| < \kappa/4$. Put $D_0 = -1 + a\tau_- + (1 - \tau_+)\bar{w}_H$. Using $0 \le \bar{w}_H \le \theta < a$ and $\tau_+ - \tau_- \le 1$, we have":
    r"\emph{第 5--6 阶段与矛盾导出。} 从分布尾部逐次选取满足定理~\ref{thm:interp} 阈值及~\eqref{eq:profile-box} 的 $m$ 对 $(p_i, q_i)$，并使其余以 $w_*$ 为分母的误差项在 $E_{\mathrm{an}} + E_{\mathrm{ar}}$ 中之和小于 $\kappa/4$，于是 $E_{\mathrm{an}} + E_{\mathrm{ar}} < 3\kappa/4$。再取充分大的满射次数 $H$，使 $\Delta_H \ne 0$、\eqref{eq:bilat-low} 成立、$c \eta^2 M / (H N_A(H)) > 3/2$ 且 $|o(1)| < \kappa/4$。令 $D_0 = -1 + a\tau_- + (1 - \tau_+)\bar{w}_H$。由 $0 \le \bar{w}_H \le \theta < a$ 与 $\tau_+ - \tau_- \le 1$ 可得",

    r"so $D_0 \ge -1$. At the same time, because $\nu + \tau_+ - 1 > 0$ and $\bar{w}_H \le \theta$,":
    r"于是 $D_0 \ge -1$。同时，因为 $\nu + \tau_+ - 1 > 0$ 且 $\bar{w}_H \le \theta$，有",

    r"Thus $D_0 - \max\{-c\eta^2 M/(H N_A(H)),\, -\nu(a - \bar{w}_H)\} \ge \min(1/2, G) = \kappa > E_{\mathrm{an}} + E_{\mathrm{ar}} + |o(1)|$, making~\eqref{eq:bilat-analytic} and~\eqref{eq:bilat-lower} incompatible. This proves Theorem~\ref{thm:main} for all reduced fractions $p/q$.":
    r"因此 $D_0 - \max\{-c\eta^2 M/(H N_A(H)),\, -\nu(a - \bar{w}_H)\} \ge \min(1/2, G) = \kappa > E_{\mathrm{an}} + E_{\mathrm{ar}} + |o(1)|$，使解析上界~\eqref{eq:bilat-analytic} 与算术下界~\eqref{eq:bilat-lower} 互相矛盾。这就证明了定理~\ref{thm:main} 对一切既约分数 $p/q$ 成立。",

    r"Finally, let $p \ne 0$ and $q \ge 1$ be arbitrary, and write $p = g p'$, $q = g q'$ with $g = \gcd(|p|, q) \ge 1$ and $\gcd(|p'|, q') = 1$. Since $s_P(g) s_D(g) \le g^2$, we have":
    r"最后，设 $p \ne 0$ 与 $q \ge 1$ 为任意整数，记 $p = g p'$、$q = g q'$，其中 $g = \gcd(|p|, q) \ge 1$ 且 $\gcd(|p'|, q') = 1$。由于 $s_P(g) s_D(g) \le g^2$，有",

    r"Let $Q_0$ be the threshold established for reduced fractions. If $q' \ge Q_0$, the reduced case gives $|\pi - p/q| = |\pi - p'/q'| > s_P(|p'|)s_D(q')(q')^{-2-\varepsilon} \ge s_P(|p|)s_D(q) q^{-2-\varepsilon}$. On the other hand, there are only finitely many reduced fractions $p'/q'$ with $q' < Q_0$ and $|p'/q'| < 8$. Since $\pi$ is irrational, $\mu_0 := \min\{|\pi - p'/q'| : q' < Q_0,\, |p'/q'| < 8\} > 0$, whereas the right-hand side of~\eqref{eq:main-ridout} is at most $|p'/q'| q^{-\varepsilon} \le 8 q^{-\varepsilon}$ (while for $|p'/q'| \ge 8$, $|\pi - p'/q'| \ge 8 - \pi > 4$ while~\eqref{eq:main-ridout} can only fail if the right-hand side exceeds $4$, impossible when $q^{-\varepsilon} < 1/2$ because $|p'/q'| \le 2\pi$ whenever~\eqref{eq:bad-bilat} holds). Taking $q$ large enough that $8 q^{-\varepsilon} < \min(\mu_0, 4)$ completes the proof for all unreduced fractions.":
    r"记 $Q_0$ 为既约情形已确立的分母阈值。若 $q' \ge Q_0$，由既约情形成立即得 $|\pi - p/q| = |\pi - p'/q'| > s_P(|p'|)s_D(q')(q')^{-2-\varepsilon} \ge s_P(|p|)s_D(q) q^{-2-\varepsilon}$。另一方面，满足 $q' < Q_0$ 且 $|p'/q'| < 8$ 的既约分数 $p'/q'$ 仅有有限多个。由 $\pi$ 的无理性可知 $\mu_0 := \min\{|\pi - p'/q'| : q' < Q_0,\, |p'/q'| < 8\} > 0$，而此时~\eqref{eq:main-ridout} 右端至多为 $|p'/q'| q^{-\varepsilon} \le 8 q^{-\varepsilon}$（至于 $|p'/q'| \ge 8$ 的情形，总有 $|\pi - p'/q'| \ge 8 - \pi > 4$，而~\eqref{eq:main-ridout} 失效时一旦 $q^{-\varepsilon} < 1/2$ 必迫使 $|p'/q'| \le 2\pi$，故不可能失效）。只需取 $q$ 充分大使得 $8 q^{-\varepsilon} < \min(\mu_0, 4)$，便对所有非既约分数完成了证明。",

    # Section 5
    r"Continued fractions, subword repetitions, and block templates": r"连分数、子词重复与块模板",

    r"In this section we deduce Corollary~\ref{cor:convergents}, Theorem~\ref{thm:first-repeat}, Theorem~\ref{thm:fifteen}, and Corollary~\ref{cor:hamming} from Theorem~\ref{thm:main}.":
    r"本节由定理~\ref{thm:main} 推导推论~\ref{cor:convergents}、定理~\ref{thm:first-repeat}、定理~\ref{thm:fifteen} 与推论~\ref{cor:hamming}。",

    r"Prime parts along the convergents": r"渐近分数中的素因子部分",

    r"Proof of Corollary~\ref{cor:convergents}": r"推论~\ref{cor:convergents} 的证明",

    r"By the classical theory of simple continued fractions~\cite{khinchin1964}, the convergents $p_j/q_j$ satisfy $q_j \to \infty$ and $|\pi - p_j/q_j| < q_j^{-2}$ for all $j \ge 1$. Applying Theorem~\ref{thm:main} with any fixed $\varepsilon > 0$ gives $1 \le s_P(|p_j|)\, s_D(q_j) < q_j^{\varepsilon}$ for all sufficiently large $j$. Taking logarithms yields $0 \le \log\bigl(s_P(|p_j|)\, s_D(q_j)\bigr)/\log q_j < \varepsilon$, proving the limit.":
    r"由经典简单连分数理论~\cite{khinchin1964}，渐近分数 $p_j/q_j$ 满足 $q_j \to \infty$ 及对一切 $j \ge 1$ 均有 $|\pi - p_j/q_j| < q_j^{-2}$。对任意固定 $\varepsilon > 0$ 应用定理~\ref{thm:main}，对充分大的 $j$ 可得 $1 \le s_P(|p_j|)\, s_D(q_j) < q_j^{\varepsilon}$。两边取对数即得 $0 \le \log\bigl(s_P(|p_j|)\, s_D(q_j)\bigr)/\log q_j < \varepsilon$，从而证明该极限为零。",

    r"When $P = \varnothing$, Corollary~\ref{cor:convergents} forces the greatest prime factor of $q_j$ to tend to infinity, recovering~\cite[Corollary~1.3]{yu2026} and further showing that even partial fixed-prime powers in both $p_j$ and $q_j$ have exponent $o(1)$.":
    r"取 $P = \varnothing$ 时，推论~\ref{cor:convergents} 迫使 $q_j$ 的最大素因子趋于无穷，不仅收回了~\cite[Corollary~1.3]{yu2026}，更表明即使仅统计固定有限素数在 $p_j$ 与 $q_j$ 中的部分幂次，其总指数亦为 $o(1)$。",

    r"Separation of equal factors": r"相等子词的间距分离",

    r"Fix an integer base $b \ge 2$ and let $d = (d_k)_{k \ge 0} \in \{0, \dots, b-1\}^{\N}$ be the fractional digits of $\pi$ in base $b$. Taking $P = \varnothing$ and $D = \{\text{primes dividing } b\}$ in Theorem~\ref{thm:main} yields $s_D(q) \ge b^k$ whenever $b^k \mid q$, hence for every $\eta > 0$ and all sufficiently large $q \in \Z_{\ge 1}$,":
    r"固定整数进制 $b \ge 2$，设 $d = (d_k)_{k \ge 0} \in \{0, \dots, b-1\}^{\N}$ 为 $\pi$ 在 $b$ 进制下的小数数字序列。在定理~\ref{thm:main} 中取 $P = \varnothing$ 与 $D = \{\text{整除 } b \text{ 的素数}\}$：每当 $b^k \mid q$ 时就有 $s_D(q) \ge b^k$，因此对任意 $\eta > 0$ 与所有充分大的 $q \in \Z_{\ge 1}$，均有",

    r"where $p = 0$ is immediate from $b^k \le q$.": r"其中 $p = 0$ 的情形由 $b^k \le q$ 直接成立。",

    r"For every $\eta > 0$, if $s \ge 1$, $i + s$ is sufficiently large, and $d[i, i+L) = d[i+s, i+s+L)$, then":
    r"对任意 $\eta > 0$，若 $s \ge 1$，$i + s$ 充分大且 $d[i, i+L) = d[i+s, i+s+L)$，则",

    r"Consequently, for each fixed $C > 0$, equal factors of length $L$ with starts $i < i + s \le Ck$ satisfy $L \le s + o_C(k)$ as $k \to \infty$, uniformly in both starts and in $L$.":
    r"从而对每个固定常数 $C > 0$，当 $k \to \infty$ 时，起止位置满足 $i < i + s \le Ck$ 且长度为 $L$ 的相等子词关于两个起点及长度 $L$ 一致满足 $L \le s + o_C(k)$。",

    r"Set $q = b^i(b^s - 1)$ and $p = \lfloor b^{i+s}\pi \rfloor - \lfloor b^i\pi \rfloor$. Since $\{b^{i+s}\pi\}$ and $\{b^i\pi\}$ agree in their first $L$ base-$b$ digits, $|q\pi - p| = |\{b^{i+s}\pi\} - \{b^i\pi\}| \le b^{-L}$. Because $q \ge b^{i+s}/2$, \eqref{eq:base-divisor} applies once $i + s$ is sufficiently large (with $\eta/2$ in place of $\eta$, absorbing the constant factor $2$), giving":
    r"令 $q = b^i(b^s - 1)$ 且 $p = \lfloor b^{i+s}\pi \rfloor - \lfloor b^i\pi \rfloor$。由于 $\{b^{i+s}\pi\}$ 与 $\{b^i\pi\}$ 的前 $L$ 位 $b$ 进制小数完全一致，故 $|q\pi - p| = |\{b^{i+s}\pi\} - \{b^i\pi\}| \le b^{-L}$。因为 $q \ge b^{i+s}/2$，当 $i + s$ 充分大时可对 $b^i \mid q$ 应用~\eqref{eq:base-divisor}（以 $\eta/2$ 代 $\eta$ 吸收常数因子 $2$），得到",

    r"whence $L \le s + \eta(i+s)$. For the uniform assertion, fix $\delta_1 > 0$ and take $\eta < \delta_1 / C$. Each of the finitely many pairs of starts $(i, i+s)$ below the threshold from the first part has finite longest common prefix (as $\pi$ is irrational). Hence for all sufficiently large $k$, every pair with $i + s \le Ck$ satisfies $L - s \le \delta_1 k$.":
    r"从而 $L \le s + \eta(i+s)$。为证一致结论，固定 $\delta_1 > 0$ 并取 $\eta < \delta_1 / C$。低于前述阈值的起点对 $(i, i+s)$ 仅有有限多对，且因 $\pi$ 无理，每对的最长公共前缀长度均有限；故对所有充分大的 $k$，一切满足 $i + s \le Ck$ 的起点对皆满足 $L - s \le \delta_1 k$。",

    r"The first repeated factor": r"首次重复子词位置",

    r"Recall that $r_b(k) \ge 1$ is the least position $r > 0$ at which $d[r, r+k)$ repeats an earlier factor $d[i, i+k)$ with $i < r$. By definition, $d[0, k), d[1, 1+k), \dots, d[r_b(k)-1, r_b(k)-1+k)$ are pairwise distinct, so $p_b(k) \ge r_b(k)$. Clearly $r_b(k)$ is nondecreasing, and $r_b(k) \to \infty$ as $k \to \infty$ (otherwise two fixed starts would match for all lengths, making $\pi$ eventually periodic).":
    r"回顾 $r_b(k) \ge 1$ 是使 $d[r, r+k)$ 与某个更早因子 $d[i, i+k)$（$i < r$）相等的最小正索引 $r$。由定义，$d[0, k), d[1, 1+k), \dots, d[r_b(k)-1, r_b(k)-1+k)$ 两两互异，故 $p_b(k) \ge r_b(k)$。显然 $r_b(k)$ 单调不减，且当 $k \to \infty$ 时 $r_b(k) \to \infty$（否则存在固定的一对起点在一切长度上都匹配，导致 $\pi$ 最终周期）。",

    r"Proof of Theorem~\ref{thm:first-repeat}": r"定理~\ref{thm:first-repeat} 的证明",

    r"For each $k \ge 1$, let $i(k) < r_b(k)$ be the unique earlier start matching $d[r_b(k), r_b(k)+k)$ (uniqueness follows from minimality of $r_b(k)$). Whenever $r_b(k+1) = r_b(k)$, this uniqueness forces $i(k+1) = i(k)$.":
    r"对每个 $k \ge 1$，记 $i(k) < r_b(k)$ 为与之匹配的唯一更早起点（唯一性由 $r_b(k)$ 的极小性保证）。每当 $r_b(k+1) = r_b(k)$ 时，该唯一性即迫使 $i(k+1) = i(k)$。",

    r"Assume towards a contradiction that $r_b(k) \le \kappa k$ for all sufficiently large $k$, for some fixed $\kappa \in (1, 2)$. At any sufficiently large strict increase $s := r_b(k+1) > r := r_b(k)$, put $j = i(k+1)$, $t = r - i(k)$, and $u = s - j$. By Lemma~\ref{lem:separation} applied to the matches at $(i(k), r)$ of length $k$ and $(j, s)$ of length $k+1$ (noting all starts are at most $\kappa(k+1) = O(k)$), we have":
    r"为反证起见，假设对某固定常数 $\kappa \in (1, 2)$，对所有充分大的 $k$ 均有 $r_b(k) \le \kappa k$。在任意充分大的严格增长处 $s := r_b(k+1) > r := r_b(k)$，令 $j = i(k+1)$，$t = r - i(k)$，$u = s - j$。分别对长度为 $k$ 的匹配对 $(i(k), r)$ 与长度为 $k+1$ 的匹配对 $(j, s)$（注意所有起点均不超过 $\kappa(k+1) = O(k)$）应用引理~\ref{lem:separation}，得",

    r"Consequently, $i(k), j \le (\kappa - 1)k + o(k)$ and $X := s - r \le (\kappa - 1)k + o(k)$.":
    r"因此 $i(k), j \le (\kappa - 1)k + o(k)$ 且 $X := s - r \le (\kappa - 1)k + o(k)$。",

    r"We claim that $j < i(k)$ at every sufficiently large strict increase. Suppose otherwise that $j \ge i(k)$, and put $Y = j - i(k) \ge 0$; thus $0 < X < k$ and $0 \le Y < k$. On the intersection $[j, i(k)+k)$ of length $k - Y$, shifting by $t$ or by $u$ leaves the digits invariant, so the factors starting at $j + t = r + Y$ and $j + u = s$ agree for length $k - Y$ and start $|X - Y|$ apart. Similarly, on the intersection $[s, r+k)$ of length $k - X$, shifting back by $t$ or by $u$ yields two equal factors starting at $j$ and $i(k) + X$ of length $k - X$ with start difference $|X - Y|$.":
    r"我们断言在每个充分大的严格增长处必有 $j < i(k)$。假设不然，$j \ge i(k)$，令 $Y = j - i(k) \ge 0$；于是 $0 < X < k$ 且 $0 \le Y < k$。在长度为 $k - Y$ 的交区间 $[j, i(k)+k)$ 上，平移 $t$ 与平移 $u$ 均保持数字不变，因此分别从 $j + t = r + Y$ 与 $j + u = s$ 出发、长度为 $k - Y$ 的两个子词相等，且起点之距为 $|X - Y|$。类似地，在长度为 $k - X$ 的交区间 $[s, r+k)$ 上分别回退 $t$ 与 $u$，得到分别从 $j$ 与 $i(k) + X$ 出发、长度为 $k - X$、起点相距 $|X - Y|$ 的两个相等子词。",

    r"If $X = Y$, then $t = u$ and $0 < j - i(k) < k$, so $j < i(k) + k < j + k + 1$. Comparing position $i(k) + k$ with its shifted counterpart $i(k) + k + u = r + k$ inside $d[j, j+k+1) = d[s, s+k+1)$ gives $d_{i(k)+k} = d_{r+k}$. Together with $d[i(k), i(k)+k) = d[r, r+k)$, this yields $d[i(k), i(k)+k+1) = d[r, r+k+1)$, forcing $r_b(k+1) \le r < s$, a contradiction.":
    r"若 $X = Y$，则 $t = u$ 且 $0 < j - i(k) < k$，于是 $j < i(k) + k < j + k + 1$。将位置 $i(k) + k$ 与它在匹配 $d[j, j+k+1) = d[s, s+k+1)$ 中的对应位置 $i(k) + k + u = r + k$ 比较，即得 $d_{i(k)+k} = d_{r+k}$。结合 $d[i(k), i(k)+k) = d[r, r+k)$ 可知 $d[i(k), i(k)+k+1) = d[r, r+k+1)$，这迫使 $r_b(k+1) \le r < s$，矛盾。",

    r"If $X \ne Y$, applying Lemma~\ref{lem:separation} to the longer of the two equal factors of length $\max(k - X, k - Y) = k - \min(X, Y)$ (with start separation $|X - Y| \ge 1$) yields":
    r"若 $X \ne Y$，对上述两对相等子词中较长者（长度为 $\max(k - X, k - Y) = k - \min(X, Y)$，起点间距 $|X - Y| \ge 1$）应用引理~\ref{lem:separation}，得",

    r"so $k \le |X - Y| + \min(X, Y) + o(k) = \max(X, Y) + o(k) \le (\kappa - 1)k + o(k)$, impossible for large $k$ since $\kappa < 2$.":
    r"于是 $k \le |X - Y| + \min(X, Y) + o(k) = \max(X, Y) + o(k) \le (\kappa - 1)k + o(k)$，当 $k$ 充分大时与 $\kappa < 2$ 矛盾。",

    r"Therefore, for all sufficiently large $k$, $i(k+1)$ stays constant on every plateau of $r_b(k)$ and decreases strictly at every strict increase of $r_b(k)$. Because $r_b(k) \to \infty$ produces infinitely many strict increases, this forces an infinite strictly decreasing sequence of nonnegative integers $i(k)$, a contradiction. Hence $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$.":
    r"因此，对所有充分大的 $k$，$i(k+1)$ 在 $r_b(k)$ 的每个平台段保持常数，而在每次严格增长处严格递减。由于 $r_b(k) \to \infty$ 会产生无穷多次严格增长，这迫使非负整数序列 $i(k)$ 无穷次严格递减，矛盾！于是 $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$。",

    r"\paragraph{Comparison with the ordinary irrationality exponent.} To verify that $\mu(x) = 2$ alone cannot force Theorem~\ref{thm:first-repeat}, recall the Kmo\v{s}ek--Shallit number $\xi = \sum_{m \ge 1} 2^{-2^m}$~\cite{kempner1916, shallit1979}, whose continued-fraction partial quotients are bounded, so $\mu(\xi) = 2$. In our zero-based indexing, the $1$s of $\xi$ occur precisely at positions $2^m - 1$ ($m \ge 1$), namely $1, 3, 7, 15, \dots$. For any $k \ge 1$, pick $A = 2^m$ with $2A \le k + 1 < 4A$.":
    r"\paragraph{与通常无理性指数的对比。} 为验证仅凭 $\mu(x) = 2$ 不足以推出定理~\ref{thm:first-repeat}，考察 Kmošek–Shallit 数 $\xi = \sum_{m \ge 1} 2^{-2^m}$~\cite{kempner1916, shallit1979}，其连分数部分商有界，故 $\mu(\xi) = 2$。在本文从零开始的索引约定下，$\xi$ 中的数字 $1$ 恰好出现在位置 $2^m - 1$（$m \ge 1$），即 $1, 3, 7, 15, \dots$。对任意 $k \ge 1$，选取 $A = 2^m$ 使 $2A \le k + 1 < 4A$：",

    r"If $k < 3A$, then $[A, A+k)$ and $[3A, 3A+k)$ contain only the single $1$ at $2A - 1$ and $4A - 1$ respectively (both at offset $A - 1$), so $r_2(k) \le 3A \le \frac{3}{2}(k+1)$.":
    r"若 $k < 3A$，则 $[A, A+k)$ 与 $[3A, 3A+k)$ 分别仅在相对偏移 $A - 1$ 处含有一个数字 $1$（即 $2A - 1$ 与 $4A - 1$），故 $r_2(k) \le 3A \le \frac{3}{2}(k+1)$。",

    r"If $k \ge 3A$ (so $k \ge 3$ and $k \le 4A - 2$), then both $[4A, 4A+k)$ and $[4A+1, 4A+1+k)$ lie strictly inside $(4A-1, 8A-1)$ and are all-zero, giving $r_2(k) \le 4A+1 < \frac{3}{2}(k+1)$.":
    r"若 $k \ge 3A$（从而 $k \ge 3$ 且 $k \le 4A - 2$），则 $[4A, 4A+k)$ 与 $[4A+1, 4A+1+k)$ 均严格落在 $(4A-1, 8A-1)$ 内部且全为零，给出 $r_2(k) \le 4A+1 < \frac{3}{2}(k+1)$。",

    r"Bugeaud and Kim measure the length of the prefix containing both occurrences, which in our notation is $k+r_2(k)$. Their value $5/2$ for the limit superior of this length divided by $k$ gives $\limsup_{k\to\infty}r_2(k)/k=3/2$~\cite[p.~936]{bugeaud-kim2017}. For total complexity, taking $A = 2^m$ with $2A \le k < 4A$: there are at most $k+1$ factors with at most one $1$, at most $A$ factors starting below $A$, and any factor starting at $i \ge A$ containing two $1$s must cover $2A - 1$ and $4A - 1$, forcing $4A - k \le i < 2A$. Thus $p_2(k) \le k + 1 + A + \min(A, k - 2A) \le 1 + \frac{5}{3}k$. Equality in the limiting ratio follows by taking $k=3A$ with $A$ a power of two tending to infinity. The factors starting at $0,\ldots,2A-1$ are all distinct: for starts below $A$ their last two ones have gap $A$, and for the other starts the gap is $2A$. Within each group the offset of the last one determines the start. Farther along the expansion one finds the all-zero factor and all $k$ factors with a single one. Thus $p_2(3A)\ge 2A+3A+1$.":
    r"Bugeaud 和 Kim 计数的是含有两次出现的前缀长度，即本文的 $k+r_2(k)$。该长度与 $k$ 之比的上极限为 $5/2$，因此 $\limsup_{k\to\infty}r_2(k)/k=3/2$~\cite[p.~936]{bugeaud-kim2017}。取 $A=2^m$ 使 $2A\le k<4A$。至多有 $k+1$ 个因子只含至多一个 $1$，至多有 $A$ 个因子的起点小于 $A$。起点 $i\ge A$ 且含两个 $1$ 的因子必覆盖 $2A-1$ 与 $4A-1$，故 $4A-k\le i<2A$。于是 $p_2(k)\le k+1+A+\min(A,k-2A)\le 1+5k/3$。为得到相反方向的极限界，令 $k=3A$，让 $A$ 沿二的幂趋于无穷。起点为 $0,\ldots,2A-1$ 的因子两两不同：起点小于 $A$ 时最后两个 $1$ 的间距为 $A$，其余起点对应的间距为 $2A$。在每组中，最后一个 $1$ 的偏移量唯一确定起点。在更远处还有全零因子以及仅含一个 $1$ 的全部 $k$ 个因子。因此 $p_2(3A)\ge 2A+3A+1$。",

    r"Fifteen-block certificate and uniform substitutions": r"十五块证书与一致代换",

    r"We say that a binary word $e_0 e_1 \cdots e_{14} \in \{0, 1\}^{15}$ satisfies a shift relation of type $(h_1, h_2)$ (with degree $g = h_1 + h_2$) at offset $a$ if $a + 2g < 15$ and":
    r"我们称长为 $15$ 的二元词 $e_0 e_1 \cdots e_{14} \in \{0, 1\}^{15}$ 在偏移 $a$ 处满足类型为 $(h_1, h_2)$（次数 $g = h_1 + h_2$）的平移关系，若 $a + 2g < 15$ 且",

    r"Notice that the coefficients $(1, 1, -1, -1)$ of $T^g + T^{h_1} - T^{h_2} - 1 = (T^{h_1} - 1)(T^{h_2} + 1)$ have sum $0$ and sum of absolute values at most $4$. Let":
    r"注意多项式 $T^g + T^{h_1} - T^{h_2} - 1 = (T^{h_1} - 1)(T^{h_2} + 1)$ 的系数 $(1, 1, -1, -1)$ 之和为 $0$，绝对值之和至多为 $4$。令",

    r"Table~\ref{tab:fifteen} records the corresponding polynomials $P(T) = (T^{h_1} - 1)(T^{h_2} + 1)$, window lengths $2g+1$, and generating binary patterns (under complement $0 \leftrightarrow 1$ and reversal).":
    r"表~\ref{tab:fifteen} 列出了相应的多项式 $P(T) = (T^{h_1} - 1)(T^{h_2} + 1)$、窗口长度 $2g+1$ 以及（在比特取反 $0 \leftrightarrow 1$ 与序列反转意义下的）生成二元模式。",

    r"The six shift-relation families forcing two-value obstructions within fifteen binary digits.":
    r"在 $15$ 个二元数字内迫使产生双值障碍的六组平移关系族。",

    r"Pair $(h_1, h_2)$": r"参数对 $(h_1, h_2)$",
    r"Polynomial $P(T)$": r"多项式 $P(T)$",
    r"Window": r"窗口",
    r"Generating patterns": r"生成模式",
    r"$(1, 0)$": r"$(1, 0)$",
    r"$2(T - 1)$": r"$2(T - 1)$",
    r"$3$": r"$3$",
    r"\texttt{000}": r"\texttt{000}",
    r"$(2, 0)$": r"$(2, 0)$",
    r"$2(T^2 - 1)$": r"$2(T^2 - 1)$",
    r"$5$": r"$5$",
    r"\texttt{01010}": r"\texttt{01010}",
    r"$(3, 0)$": r"$(3, 0)$",
    r"$2(T^3 - 1)$": r"$2(T^3 - 1)$",
    r"$7$": r"$7$",
    r"\texttt{0010010}, \texttt{0110110}": r"\texttt{0010010}, \texttt{0110110}",
    r"$(1, 2)$": r"$(1, 2)$",
    r"$(T - 1)(T^2 + 1)$": r"$(T - 1)(T^2 + 1)$",
    r"\texttt{0011001}": r"\texttt{0011001}",
    r"$(1, 4)$": r"$(1, 4)$",
    r"$(T - 1)(T^4 + 1)$": r"$(T - 1)(T^4 + 1)$",
    r"$11$": r"$11$",
    r"\texttt{00101101001}, \texttt{01001011010}": r"\texttt{00101101001}, \texttt{01001011010}",
    r"$(6, 0)$": r"$(6, 0)$",
    r"$2(T^6 - 1)$": r"$2(T^6 - 1)$",
    r"$13$": r"$13$",
    r"\texttt{0010110010110}, \texttt{0011010011010},\newline \texttt{0100110100110}": r"\texttt{0010110010110}, \texttt{0011010011010}, \texttt{0100110100110}",

    r"Proof of Theorem~\ref{thm:fifteen}": r"定理~\ref{thm:fifteen} 的证明",

    r"First, every binary word of length $15$ satisfies~\eqref{eq:finite-relation} for at least one $(h_1, h_2) \in \mathcal{F}$ and offset $0 \le a < 15 - 2g$. Extending words from the empty string bit by bit and pruning whenever a suffix matches~\eqref{eq:finite-relation} (for any $(h_1, h_2) \in \mathcal{F}$ with $2g + 1 \le m$, testing $a = m - 2g - 1$) yields survivor counts":
    r"首先，每个长度为 $15$ 的二元词至少在一个 $(h_1, h_2) \in \mathcal{F}$ 与偏移 $0 \le a < 15 - 2g$ 处满足~\eqref{eq:finite-relation}。从空串出发逐位向右扩展二元词，每当后缀匹配~\eqref{eq:finite-relation}（对任意满足 $2g + 1 \le m$ 的 $(h_1, h_2) \in \mathcal{F}$ 检验 $a = m - 2g - 1$）即行剪枝，所得长度为 $m = 0, 1, \dots, 15$ 的幸存词个数依次为",

    r"for lengths $m = 0, 1, \dots, 15$; no word survives at $m = 15$, which completes the finite check.":
    r"在 $m = 15$ 时无一幸存，这就完成了有限枚举验证。",

    r"Now put $B = b^t$, and let $W_m \in [0, B)$ be the base-$B$ integer value of the block $d[i + mt, i + (m+1)t)$ ($0 \le m < 15$). Suppose for contradiction that $\{W_0, \dots, W_{14}\}$ has cardinality at most $2$, say $W_m = U + (V - U) e_m$ with $e_m \in \{0, 1\}$. Choose $(h_1, h_2) \in \mathcal{F}$ and $a$ satisfying~\eqref{eq:finite-relation} for $e_0 \cdots e_{14}$, and write $P(T) = (T^{h_1} - 1)(T^{h_2} + 1) = \sum_{v=0}^g c_v T^v$, where $g = h_1 + h_2 \le 6$. Because $\sum_v c_v = P(1) = 0$, the exact linear relation $\sum_{v=0}^g c_v W_{a+j+v} = 0$ holds for every $0 \le j \le g$.":
    r"现在令 $B = b^t$，记 $W_m \in [0, B)$ 为数字块 $d[i + mt, i + (m+1)t)$（$0 \le m < 15$）对应的 $B$ 进制整数值。为反证起见，设 $\{W_0, \dots, W_{14}\}$ 的基数至多为 $2$，记为 $W_m = U + (V - U) e_m$（其中 $e_m \in \{0, 1\}$）。为二元词 $e_0 \cdots e_{14}$ 选取满足~\eqref{eq:finite-relation} 的 $(h_1, h_2) \in \mathcal{F}$ 与偏移 $a$，并将 $P(T) = (T^{h_1} - 1)(T^{h_2} + 1)$ 写为 $\sum_{v=0}^g c_v T^v$，其中 $g = h_1 + h_2 \le 6$。因为 $\sum_v c_v = P(1) = 0$，对每个 $0 \le j \le g$ 均有精确线性恒等式 $\sum_{v=0}^g c_v W_{a+j+v} = 0$。",

    r"For $0 \le v \le g$, set $x_v = \{b^{i + (a+v)t} \pi\} = \sum_{j=0}^{g} W_{a+v+j} B^{-j-1} + \theta_v B^{-g-1}$ with $0 \le \theta_v < 1$. Multiplying by $c_v$ and summing over $v$ cancels all $j$-terms for $0 \le j \le g$:":
    r"对 $0 \le v \le g$，令 $x_v = \{b^{i + (a+v)t} \pi\} = \sum_{j=0}^{g} W_{a+v+j} B^{-j-1} + \theta_v B^{-g-1}$（$0 \le \theta_v < 1$）。乘以 $c_v$ 并对 $v$ 求和，便恰好消去所有 $0 \le j \le g$ 项：",

    r"Since $\sum_{v=0}^g |c_v| \le 4$ (when $h_2 = 0$, $P(T) = 2(T^{h_1} - 1)$ has $|c_0| + |c_{h_1}| = 4$; when $h_2 \ge 1$, $h_1 = 1 < h_2$ makes $1, T, T^{h_2}, T^{h_2+1}$ distinct so $|c_v|$ sums to $4$) and $b^{i + (a+v)t} = b^{i+at} B^v$, setting $q = b^{i+at} P(B) \ge 1$ and $p = \sum_{v=0}^g c_v \lfloor b^{i+(a+v)t}\pi \rfloor \in \Z$ yields $q\pi - p = \sum_{v=0}^g c_v x_v$, and therefore":
    r"因为 $\sum_{v=0}^g |c_v| \le 4$（当 $h_2 = 0$ 时，$P(T) = 2(T^{h_1} - 1)$ 有 $|c_0| + |c_{h_1}| = 4$；当 $h_2 \ge 1$ 时，$h_1 = 1 < h_2$ 使 $1, T, T^{h_2}, T^{h_2+1}$ 两两不同，故系数绝对值和为 $4$）且 $b^{i + (a+v)t} = b^{i+at} B^v$，取分母 $q = b^{i+at} P(B) \ge 1$ 与分子 $p = \sum_{v=0}^g c_v \lfloor b^{i+(a+v)t}\pi \rfloor \in \Z$ 即得 $q\pi - p = \sum_{v=0}^g c_v x_v$，于是",

    r"On the other hand, $B - 1 \le P(B) \le 2 B^g$ (both when $h_2 = 0$, where $P(B) = 2(B^{h_1}-1) \in [2B-2, 2B^g]$, and when $h_2 \ge 1$, where $P(B) = (B-1)(B^{h_2}+1) \in [B-1, 2B^g]$) and $i + (a+g)t \le (C + 15)t$, so $q \le 2 B^{C+15}$. Applying~\eqref{eq:base-divisor} with $\eta = 1/\bigl(2(C+15)\bigr)$ to $b^{i+at} \mid q$ for sufficiently large $t$ yields":
    r"另一方面，$B - 1 \le P(B) \le 2 B^g$（无论 $h_2 = 0$ 时 $P(B) = 2(B^{h_1}-1) \in [2B-2, 2B^g]$，还是 $h_2 \ge 1$ 时 $P(B) = (B-1)(B^{h_2}+1) \in [B-1, 2B^g]$）且 $i + (a+g)t \le (C + 15)t$，所以 $q \le 2 B^{C+15}$。当 $t$ 充分大时，对 $b^{i+at} \mid q$ 并取 $\eta = 1/\bigl(2(C+15)\bigr)$ 应用~\eqref{eq:base-divisor}，即得",

    r"contradicting $|q\pi - p| \le 4 B^{-g-1}$ for large $t$.": r"对充分大的 $t$，这与 $|q\pi - p| \le 4 B^{-g-1}$ 矛盾。",

    r"Proof of Corollary~\ref{cor:hamming}": r"推论~\ref{cor:hamming} 的证明",

    r"Fix any integer $M \ge 1$. For large $N$, let $t = k^j$ be the largest power of $k$ at most $N/\bigl(30(M+1)\bigr)$, so $t > N/\bigl(30k(M+1)\bigr)$. Starting from $i_0 = t\lceil N/t \rceil \in [N, N+t)$, the interval $[N, 2N)$ contains $M$ disjoint groups of fifteen aligned length-$t$ blocks because $i_0 + 15Mt < N + (15M + 1)t < 2N$. For each group, its start $i_r$ satisfies $i_r \le 2N < 60k(M+1)t$. By Theorem~\ref{thm:fifteen} (with $C = 60k(M+1)$), once $N$ is large enough that $t$ exceeds the threshold $t_0(b, C)$, no sequence $v$ whose aligned $t$-blocks take at most two values can match all fifteen blocks of any of these $M$ groups, forcing $H_v(2N) - H_v(N) \ge M$. Summing over dyadic scales $[2^s, 2^{s+1})$ yields $\liminf_{N\to\infty} \inf_v H_v(N)/\log N \ge M/\log 2$. Letting $M \to \infty$ proves the divergence. For a binary $k$-uniform substitution fixing an infinite word, its $k^j$-aligned blocks are the $j$-fold substitution images of the two alphabet letters, so any letter-to-digit coding takes at most two values per scale $t = k^j$.":
    r"任取整数 $M \ge 1$。对充分大的 $N$，取不超过 $N/\bigl(30(M+1)\bigr)$ 的最大 $k$ 次幂 $t = k^j$，故 $t > N/\bigl(30k(M+1)\bigr)$。从 $i_0 = t\lceil N/t \rceil \in [N, N+t)$ 出发，由于 $i_0 + 15Mt < N + (15M + 1)t < 2N$，区间 $[N, 2N)$ 内恰好包含 $M$ 组互不相交的 $15$ 连对齐长度-$t$ 块。每组的起始索引 $i_r$ 均满足 $i_r \le 2N < 60k(M+1)t$。由定理~\ref{thm:fifteen}（取 $C = 60k(M+1)$），只要 $N$ 充分大使得 $t$ 超过阈值 $t_0(b, C)$，任何在 $t$-对齐块上至多取两种值的序列 $v$ 都无法完全匹配这 $M$ 组中的任何一组，从而迫使 $H_v(2N) - H_v(N) \ge M$。对二进区间 $[2^s, 2^{s+1})$ 累加即得 $\liminf_{N\to\infty} \inf_v H_v(N)/\log N \ge M/\log 2$，令 $M \to \infty$ 即证其一致发散。对二元 $k$-一致代换所固定的无穷词而言，其 $k^j$-对齐块正是字母表两个字母的 $j$ 重代换像，因此任意字母到数字的编码在尺度 $t = k^j$ 上至多取两种块值。",

    # Section 6
    r"Simultaneous Ridout bounds and extreme non-normality": r"全域 Ridout 界与极端非正规性",

    r"In this section we prove Theorem~\ref{thm:barrier} by constructing a single atomless changing-base Cantor probability measure $\lambda$ on $[0, 1]$ combining maximal empirical digit oscillation in all bases with superpolynomial two-scale decay near separated rational points.":
    r"本节在 $[0, 1]$ 上构造单个无原子变进制 Cantor 概率测度 $\lambda$，将一切进制下的最大经验数字震荡与分离有理中心附近的超多项式双尺度衰减结合起来，从而证明定理~\ref{thm:barrier}。",

    r"A changing-base Cantor construction": r"变进制 Cantor 构造",

    r"For each base $b \ge 2$, write $\mathcal{A}_b = \{0, 1, \dots, b-1\}$. Choose an infinite job schedule $(b_j, v_j)_{j \ge 1}$ with $2 \le b_j \le j + 2$ and $v_j$ a nonempty finite word over $\mathcal{A}_{b_j}$ such that every valid pair $(b, v)$ occurs infinitely often. (For instance, enumerate all pairs $(b, v)$, run through prefixes $1, \dots, n$ for $n = 1, 2, \dots$, and pad with dummy jobs $(2, 0)$ whenever the next base exceeds $j+2$.)":
    r"对每个进制 $b \ge 2$，记字符表 $\mathcal{A}_b = \{0, 1, \dots, b-1\}$。选取无穷任务调度表 $(b_j, v_j)_{j \ge 1}$，满足 $2 \le b_j \le j + 2$、$v_j$ 为 $\mathcal{A}_{b_j}$ 上的非空有限词，且每一个合法对 $(b, v)$ 都出现无穷多次。（例如可枚举所有对 $(b, v)$，依次轮询前 $1, \dots, n$ 项，并在下一个任务的进制超过 $j+2$ 时插入哑任务 $(2, 0)$ 填充。）",

    r"Begin at level $0$ with $[0, 1]$. At the start of stage $j \ge 1$, suppose all surviving parent intervals have equal width $L > 0$. Write $b = b_j$ and $\ell = |v_j|$, and set":
    r"第 $0$ 层从区间 $[0, 1]$ 出发。在第 $j \ge 1$ 阶段开始时，设所有幸存父区间具有相同的宽度 $L > 0$。记 $b = b_j$ 与 $\ell = |v_j|$，令",

    r"Stage $j$ proceeds in two phases (Figure~\ref{fig:cantor}):": r"第 $j$ 阶段按以下两步执行（见图~\ref{fig:cantor}）：",

    r"\emph{Base alignment.} In each parent interval with left endpoint $a$, retain the single $b$-adic grid cell $[r b^{-k}, (r+1) b^{-k}]$ with $r = \lceil b^k a \rceil$. Since $2b^{-k} \le L$, this cell lies completely inside the parent and has width $b^{-k} > L/(2b)$.":
    r"\emph{进制对齐。} 在每个左端点为 $a$ 的父区间内，保留单个 $b$-进网格单元 $[r b^{-k}, (r+1) b^{-k}]$（$r = \lceil b^k a \rceil$）。因为 $2b^{-k} \le L$，该网格单元完全包含在父区间内部且宽度为 $b^{-k} > L/(2b)$。",

    r"\emph{Periodic-plus-free subdivisions.} Perform $m$ consecutive $b$-adic subdivisions ($1 \le t \le m$): whenever $j \mid t$, allow \emph{all} $b$ child subintervals (\emph{free digits}); whenever $j \nmid t$, retain only the single child dictated cyclically by the next letter of $v_j$ (\emph{forced digits}).":
    r"\emph{周期加自由细划。} 连续执行 $m$ 步 $b$-进细划（$1 \le t \le m$）：每当 $j \mid t$ 时，保留\emph{全部} $b$ 个子区间（\emph{自由数字}）；每当 $j \nmid t$ 时，仅保留由 $v_j$ 的下一个字符循环指定的单个子区间（\emph{受迫数字}）。",

    r"Stage $j$ of the changing-base Cantor construction: alignment onto a single $b$-adic cell followed by $m = j^3(k+\ell+1)$ $b$-adic digit steps with free branching at density $1/j$.":
    r"变进制 Cantor 构造的第 $j$ 阶段：先对齐至单个 $b$-进网格单元，随后执行 $m = j^3(k+\ell+1)$ 步密度为 $1/j$ 的自由分叉细划。",

    r"Distribute probability mass equally among all retained children at every step. At any level with $M_{\mathrm{cell}}$ surviving grid cells, each cell path has probability $1/M_{\mathrm{cell}}$. Each step shrinks interval widths by at least $b_j \ge 2$, so every infinite path converges to a unique point in $[0, 1]$, pushing forward to a Borel probability measure $\lambda$. Because $M_{\mathrm{cell}} \to \infty$ (every stage contains free digits) and at most two closed grid cells share any boundary point, $\lambda$ is atomless. Removing the countable set $\mathcal{E}_{\mathrm{grid}}$ of all grid endpoints at all levels ensures that $\lambda(\mathcal{E}_{\mathrm{grid}}) = 0$ and that every surviving point $x$ has a unique non-terminating digit expansion matching its stage cells in every base $b$.":
    r"在每一步都将概率质量均匀分配给所有保留下来的子区间；在共有 $M_{\mathrm{cell}}$ 个幸存网格单元的任意一层，每条单元路径的概率均为 $1/M_{\mathrm{cell}}$。每一步至少将区间宽度缩小 $b_j \ge 2$ 倍，因而每条无穷路径收敛到 $[0, 1]$ 中的唯一一点，从而诱导出 Borel 概率测度 $\lambda$。因为 $M_{\mathrm{cell}} \to \infty$（每个阶段均含自由数字）且至多两个闭网格单元共有一个边界点，所以 $\lambda$ 无原子。除去所有层级上全体网格端点构成的可数集 $\mathcal{E}_{\mathrm{grid}}$，既有 $\lambda(\mathcal{E}_{\mathrm{grid}}) = 0$，又保证每个余点 $x$ 在任意进制 $b$ 下都具有唯一的不终止展开且精确匹配其所在阶段的网格单元。",

    r"Realizing all shift-invariant digit laws": r"实现全部平移不变数字分布律",

    r"For a finite word $w$ of length $h$ over $\mathcal{A}_b$, let $[w] \subset \mathcal{A}_b^{\N}$ be its cylinder set, and let $\eta_{b,N}(x) = N^{-1}\sum_{t=0}^{N-1} \delta_{T^t d_b(x)}$.":
    r"对 $\mathcal{A}_b$ 上长度为 $h$ 的有限词 $w$，记 $[w] \subset \mathcal{A}_b^{\N}$ 为其柱集，并令 $\eta_{b,N}(x) = N^{-1}\sum_{t=0}^{N-1} \delta_{T^t d_b(x)}$。",

    r"Empirical measures and invariant laws": r"经验测度与不变分布律",

    r"For every $x \in [0, 1] \setminus \mathcal{E}_{\mathrm{grid}}$ and every integer $b \ge 2$, the subsequential weak limit set of $(\eta_{b,N}(x))_{N \ge 1}$ is the set of all $T$-invariant Borel probability measures on $\mathcal{A}_b^{\N}$.":
    r"对每个 $x \in [0, 1] \setminus \mathcal{E}_{\mathrm{grid}}$ 及每个整数 $b \ge 2$，序列 $(\eta_{b,N}(x))_{N \ge 1}$ 的子列弱极限集恰为 $\mathcal{A}_b^{\N}$ 上的全体 $T$-不变 Borel 概率测度。",

    r"First, for any continuous observable $f$, telescoping gives $\bigl|\int (f \circ T - f)\, d\eta_{b,N}(x)\bigr| \le 2\|f\|_\infty / N \to 0$, so every subsequential limit is $T$-invariant.":
    r"首先，对任意连续可观测量 $f$，裂项相消给出 $\bigl|\int (f \circ T - f)\, d\eta_{b,N}(x)\bigr| \le 2\|f\|_\infty / N \to 0$，因而一切子列极限皆为 $T$-不变测度。",

    r"Conversely, let $\nu$ be a $T$-invariant Borel probability on $\mathcal{A}_b^{\N}$. Because the space of probability measures is compact metrizable and cylinder functions span a uniformly dense subspace of $C(\mathcal{A}_b^{\N})$, it suffices to show that every periodic orbit measure $\nu_v$ (the uniform empirical distribution of the periodic word $v^\infty$) is a weak limit point of $\eta_{b,N}(x)$, and that cyclic orbit measures $\{\nu_v\}$ are weak-dense among all $T$-invariant laws:":
    r"反之，设 $\nu$ 为 $\mathcal{A}_b^{\N}$ 上的任意 $T$-不变 Borel 概率测度。由于概率测度空间是紧可度量化空间且柱集特征函数在 $C(\mathcal{A}_b^{\N})$ 中张成一致稠密子空间，只需证明：每个周期轨道测度 $\nu_v$（即周期词 $v^\infty$ 的均匀经验分布）都是 $\eta_{b,N}(x)$ 的弱极限点，且全体循环轨道测度 $\{\nu_v\}$ 在所有 $T$-不变测度中弱稠密：",

    r"\emph{Occurrence of $\nu_v$.} Consider any stage $j$ executing job $(b, v)$ with parameters $k, m$, $\ell = |v|$, and put $N = k + m$. Because the stage begins in a $b^{-k}$-grid cell, positions $k, k+1, \dots, k+m-1$ of $d_b(x)$ match $v^\infty$ everywhere except at the $\lfloor m/j \rfloor$ free positions. A word $w$ of length $h$ hits at most $h$ windows per free position, at most $k$ windows from the alignment prefix, and at most $h - 1$ boundary windows, while complete periods in $v^\infty$ differ from $m\nu_v([w])$ by at most $\ell$. Hence":
    r"\emph{$\nu_v$ 的出现。} 考察执行任务 $(b, v)$ 的任意阶段 $j$（参数为 $k, m$ 与 $\ell = |v|$），令 $N = k + m$。由于该阶段从 $b^{-k}$-网格单元开始，$d_b(x)$ 在位置 $k, k+1, \dots, k+m-1$ 上除至多 $\lfloor m/j \rfloor$ 个自由位置外与 $v^\infty$ 完全吻合。长度为 $h$ 的词 $w$ 在每个自由位置处至多影响 $h$ 个滑动窗口，对齐前缀至多带来 $k$ 个窗口，阶段末尾边界至多差 $h - 1$ 个窗口，而 $v^\infty$ 中完整周期的总和与 $m\nu_v([w])$ 相差不超过 $\ell$。从而",

    r"as $j \to \infty$ along infinitely many $(b, v)$-stages (using $m \ge j^3(k + \ell + 1)$).":
    r"沿无穷多个 $(b, v)$-阶段令 $j \to \infty$ 即趋于零（用到 $m \ge j^3(k + \ell + 1)$）。",

    r"\emph{Density of $\nu_v$.} Given $\nu$, a length bound $h$, and $H \gg h$, approximate the probability vector $(\nu([u]))_{|u|=H}$ in $\ell^1$ within $\eta_1 > 0$ by rational weights $a_u/K$ summing to $1$. Concatenate $a_u$ copies of each $H$-word $u$ into a $KH$-letter word $v$. By shift-invariance of $\nu$, every offset inside an $H$-block where a test word $w$ ($|w| \le h$) fits contributes $\nu([w])$ within error $\eta_1$, while fewer than $h$ offsets per block cross block boundaries (contributing at most $h/H$). Letting $H \to \infty$ and $\eta_1 \to 0$ yields $\nu_v([w]) \to \nu([w])$ simultaneously for all $|w| \le h$.":
    r"\emph{$\nu_v$ 的弱稠密性。} 给定 $\nu$、长度上界 $h$ 与 $H \gg h$，用和为 $1$ 的有理权重 $a_u/K$ 在 $\ell^1$ 范数下以误差不超过 $\eta_1 > 0$ 逼近概率向量 $(\nu([u]))_{|u|=H}$。将每个长度为 $H$ 的词 $u$ 拼接 $a_u$ 次形成长度为 $KH$ 的词 $v$。由 $\nu$ 的平移不变性，每个测试词 $w$（$|w| \le h$）在 $H$-块内部的完整偏移所贡献的平均频率与 $\nu([w])$ 之差不超过 $\eta_1$，而每块跨越边界的偏移少于 $h$ 个（总贡献不超过 $h/H$）。令 $H \to \infty$ 并取 $\eta_1 \to 0$，即对所有 $|w| \le h$ 一致得到 $\nu_v([w]) \to \nu([w])$。",

    r"Applying Lemma~\ref{lem:invariant} to Dirac measures on constant streams $a^\infty$ vs $c^\infty$ ($a \ne c \in \mathcal{A}_b$) yields upper digit frequency $1$ and lower digit frequency $0$ for every digit in every base.":
    r"对常数串 $a^\infty$ 与 $c^\infty$（$a \ne c \in \mathcal{A}_b$）上的 Dirac 测度应用引理~\ref{lem:invariant}，立刻推出在所有进制下每个数字的上频率均为 $1$、下频率均为 $0$。",

    r"Two spatial scales": r"双尺度测度衰减",

    r"Two-scale measure decay": r"双尺度测度衰减",

    r"For every $\varepsilon > 0$, there exists $c_\varepsilon > 0$ such that for all sufficiently large $Q = 2^u$, all $1/(4Q^2) \le r \le 2$, and every set $Z \subset \R$ of mutually $r$-separated points, putting $\delta = 4r Q^{-\varepsilon}$, we have":
    r"对任意 $\varepsilon > 0$，存在常数 $c_\varepsilon > 0$，使得对一切充分大的 $Q = 2^u$、一切 $1/(4Q^2) \le r \le 2$ 以及任意互为 $r$-分离的点集 $Z \subset \R$，记 $\delta = 4r Q^{-\varepsilon}$，皆有",

    r"Take $u$ large enough that $\delta \le r$ and $\delta < 1$. Let $c$ and $f$ be the first tree levels whose cell widths satisfy $w_c \le r$ and $w_f \le \delta$ (allowing the root for $c$), with respective cell counts $M_c$ and $M_f$. Let $J \ge 1$ be the stage producing level $f$. Prior to level $f$, every previous stage $1 \le j < J$ completed at least $j^3$ subdivisions, each shrinking width by at least $2$; since $\delta \ge Q^{-(2+\varepsilon)}$,":
    r"取 $u$ 充分大使得 $\delta \le r$ 且 $\delta < 1$。记 $c$ 与 $f$ 分别为构造树中首次满足单元宽度 $w_c \le r$ 与 $w_f \le \delta$ 的层级（允许 $c$ 取为根节点），对应的幸存单元数分别记为 $M_c$ 与 $M_f$。设第 $f$ 层产生于第 $J \ge 1$ 阶段。在第 $f$ 层之前，每个先验阶段 $1 \le j < J$ 至少完成了 $j^3$ 次细划，每次至少将区间缩小 $2$ 倍；由 $\delta \ge Q^{-(2+\varepsilon)}$ 可得",

    r"Each individual tree step up through level $f$ reduces cell width by a factor of at most $\max(2b_j) \le 2(J+2)$, so $r \le 2(J+2) w_c$ (also true if $c$ is the root since $r \le 2$) and $\delta \le 2(J+2) w_f$.":
    r"截至第 $f$ 层，树的每一步使单元宽度缩小的倍数至多为 $\max(2b_j) \le 2(J+2)$，于是 $r \le 2(J+2) w_c$（若 $c$ 为根节点则因 $r \le 2$ 亦然）且 $\delta \le 2(J+2) w_f$。",

    r"Partition the subdivisions between levels $c$ and $f$ by stage. A block of $s_j$ consecutive digit steps in stage $j$ contains at least $\lfloor s_j / j \rfloor \ge s_j/j - 1$ free digits, contributing $(s_j/j - 1)\log b_j$ to $\log(M_f / M_c)$, while base alignment steps shrink widths by factors bounded by $2(J+2)$ and contribute at most $J \log(2(J+2))$ to $\log(w_c/w_f)$. Summing across stages $j \le J$ gives":
    r"将第 $c$ 层与第 $f$ 层之间的所有细划按阶段划分。第 $j$ 阶段中一段连续 $s_j$ 步细划至少包含 $\lfloor s_j / j \rfloor \ge s_j/j - 1$ 个自由数字，从而对 $\log(M_f / M_c)$ 贡献 $(s_j/j - 1)\log b_j$；而各阶段进制对齐步骤将宽度缩小不超过 $2(J+2)$ 倍，对 $\log(w_c/w_f)$ 至多贡献 $J \log(2(J+2))$。对 $j \le J$ 求和得",

    r"so $\log(M_f / M_c) \gg_\varepsilon u^{3/4}$ for large $u$.":
    r"于是当 $u$ 充分大时 $\log(M_f / M_c) \gg_\varepsilon u^{3/4}$。",

    r"Each coarse cell expanded by $\delta$ on both sides has length $w_c + 2\delta \le 3r$, so by $r$-separation it meets at most four neighborhoods $[z-\delta, z+\delta]$. Each such neighborhood meets at most $2 + 2\delta/w_f \le 2 + 4(J+2)$ fine cells (ignoring null endpoints). Summing over the $M_c$ coarse cells gives total $\lambda$-measure at most $4(6 + 4J) M_c / M_f \le \exp(-c_\varepsilon u^{3/4})$ for large $u$.":
    r"每个粗单元向两端各扩张 $\delta$ 后的长度为 $w_c + 2\delta \le 3r$，故由 $r$-分离性它至多与四个邻域 $[z-\delta, z+\delta]$ 相交；每个此类邻域（忽略零测端点）至多与 $2 + 2\delta/w_f \le 2 + 4(J+2)$ 个细单元相交。对全部 $M_c$ 个粗单元求和，总 $\lambda$-测度至多为 $4(6 + 4J) M_c / M_f \le \exp(-c_\varepsilon u^{3/4})$（对充分大的 $u$ 成立）。",

    r"Grouping rational centers and proof of Theorem~\ref{thm:barrier}": r"有理中心分组与定理~\ref{thm:barrier} 的证明",

    r"Proof of Theorem~\ref{thm:barrier}": r"定理~\ref{thm:barrier} 的证明",

    r"Fix finite prime sets $P, D$ and $\varepsilon > 0$. For $u \ge 1$ and $Q = 2^u$, suppose a point $x \in [0, 1]$ fails~\eqref{eq:main-ridout} for some $Q \le q < 2Q$ and $p \ne 0$:":
    r"固定有限素数集 $P, D$ 与 $\varepsilon > 0$。对 $u \ge 1$ 与 $Q = 2^u$，假设某点 $x \in [0, 1]$ 对某对满足 $Q \le q < 2Q$、$p \ne 0$ 的整数破坏了~\eqref{eq:main-ridout}：",

    r"Once $q^{-\varepsilon} \le 1/2$, we obtain $|p|/q \le 1 + |p|/(2q)$, so $|p| \le 2q < 4Q$. Partition these rational centers $p/q$ into groups indexed by the prime-part pairs $(g_P, g_D) = \bigl(s_P(|p|),\, s_D(q)\bigr)$. Because each prime exponent of an integer at most $4Q$ is at most $u + 2$, there are at most $(u+3)^{|P| + |D|}$ distinct groups.":
    r"一旦 $q^{-\varepsilon} \le 1/2$，就有 $|p|/q \le 1 + |p|/(2q)$，故 $|p| \le 2q < 4Q$。按光滑因子对 $(g_P, g_D) = \bigl(s_P(|p|),\, s_D(q)\bigr)$ 将这些有理中心 $p/q$ 分组。由于不超过 $4Q$ 的正整数在每个素数上的幂次至多为 $u + 2$，不同组别至多只有 $(u+3)^{|P| + |D|}$ 个。",

    r"For any two distinct rational numbers $p/q \ne p'/q'$ belonging to the same group $(g_P, g_D)$, we have $g_P \mid p, p'$ and $g_D \mid q, q'$, so $g_P g_D$ divides $pq' - p'q \ne 0$ even when $P \cap D \ne \varnothing$ or the fractions are unreduced. Thus distinct centers in one group are separated by at least":
    r"对同一组 $(g_P, g_D)$ 中的任意两个不同有理中心 $p/q \ne p'/q'$，总有 $g_P \mid p, p'$ 且 $g_D \mid q, q'$，因此即使 $P \cap D \ne \varnothing$ 或分数未约分，$g_P g_D$ 仍必整除 $pq' - p'q \ne 0$。从而同组内不同中心之间的距离至少为",

    r"(since $g_P g_D \le |p| q < 8 Q^2$), while every bad interval has radius at most $g_P g_D Q^{-2-\varepsilon} = 4r Q^{-\varepsilon}$. Applying Lemma~\ref{lem:orbitpacking} to each group and summing over all $(u+3)^{|P|+|D|}$ groups bounds the $\lambda$-measure of the bad set at scale $Q = 2^u$ by $O_{P, D}\bigl((u+3)^{|P|+|D|} \exp(-c_\varepsilon u^{3/4})\bigr)$, which is summable in $u \ge 1$.":
    r"（其中用到了 $g_P g_D \le |p| q < 8 Q^2$），同时每个坏区间的半径至多为 $g_P g_D Q^{-2-\varepsilon} = 4r Q^{-\varepsilon}$。对每一组应用引理~\ref{lem:orbitpacking}，并对至多 $(u+3)^{|P|+|D|}$ 个组求和，可知尺度 $Q = 2^u$ 处的坏集合总 $\lambda$-测度以 $O_{P, D}\bigl((u+3)^{|P|+|D|} \exp(-c_\varepsilon u^{3/4})\bigr)$ 为上界，关于 $u \ge 1$ 级数收敛。",

    r"By the first Borel--Cantelli lemma, $\lambda$-almost every $x \in [0, 1]$ satisfies~\eqref{eq:main-ridout} for a given triple $(P, D, \varepsilon)$. Intersecting these full-measure events over the countably many finite prime sets $P, D$ and rational exponents $\varepsilon = 1/n$ ($n \ge 1$), and then excluding the countable set $E \cup (\Q \cap [0,1]) \cup \{\text{real algebraic numbers}\} \cup \mathcal{E}_{\mathrm{grid}}$ of zero $\lambda$-measure, leaves a full-measure (hence uncountable) set of transcendental numbers $x \in (0, 1) \setminus E$ satisfying both~(1) and~(2) via Lemma~\ref{lem:invariant}.":
    r"由第一 Borel–Cantelli 引理，对给定的 $(P, D, \varepsilon)$，$\lambda$-几乎所有 $x \in [0, 1]$ 均满足~\eqref{eq:main-ridout}。将这组满测度事件对可数多个有限素数集对 $(P, D)$ 及有理指数 $\varepsilon = 1/n$（$n \ge 1$）取交，并进一步剔除零 $\lambda$-测度的可数集 $E \cup (\Q \cap [0,1]) \cup \{\text{实代数数}\} \cup \mathcal{E}_{\mathrm{grid}}$，便留下满测度（因而是不可数的）超越数集合 $x \in (0, 1) \setminus E$，由引理~\ref{lem:invariant} 它们同时满足条件~(1) 与~(2)。",

    r"Taking Theorem~\ref{thm:interp} from~\cite{openai2026} as input, all remaining proofs above are complete on paper. Independently, the companion Lean~4.36.0 development (building on~\cite{openai2026, yu2026}, with 37 declarations exported in \texttt{lean/Main.lean} and kernel-replayed across all 64 follow-up modules) verifies Theorems~\ref{thm:main}, \ref{thm:first-repeat}, \ref{thm:fifteen}, and~\ref{thm:barrier} together with Corollaries~\ref{cor:convergents} and~\ref{cor:hamming} using only Lean's standard axioms, and a standalone Python script independently reproduces the finite fifteen-block enumeration in Theorem~\ref{thm:fifteen}. The repository and bilingual online HTML edition are available at \url{https://github.com/YinkaiYu/pi-ridout-theorem} and \url{https://www.yykspace.com/pi-ridout-theorem/}.":
    r"在将文献~\cite{openai2026} 中的定理~\ref{thm:interp} 作为外部输入的前提下，上文其余全部证明均已在纸面上独立完整给出。独立地，配套的 Lean~4.36.0 形式化工程（基于~\cite{openai2026, yu2026}，在 \texttt{lean/Main.lean} 导出全部 $37$ 条核验声明并在所有 $64$ 个后续模块完成内核重放）仅依赖 Lean 标准公理验证了定理~\ref{thm:main}、\ref{thm:first-repeat}、\ref{thm:fifteen}、\ref{thm:barrier} 以及推论~\ref{cor:convergents}、\ref{cor:hamming}，且独立 Python 脚本完整复现了定理~\ref{thm:fifteen} 的有限十五块穷举验证。代码仓库与双语在线 HTML 版可访问 \url{https://github.com/YinkaiYu/pi-ridout-theorem} 与 \url{https://www.yykspace.com/pi-ridout-theorem/}。",
}
