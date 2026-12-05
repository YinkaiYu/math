"""Chinese mathematical translation table for paper/main.html."""

from __future__ import annotations

ENV_KINDS_ZH = {
    "Theorem": "定理",
    "Proposition": "命题",
    "Lemma": "引理",
    "Corollary": "推论",
    "Remark": "注",
    "Proof": "证明",
}

ZH_MAP: dict[str, str] = {
    "For every fixed integer $b \\ge 2$ and every $\\varepsilon > 0$, we prove that":
        "对任意固定的整数 $b \\ge 2$ 与任意 $\\varepsilon > 0$，我们证明",

    "for all sufficiently large integers $n$ and all $p \\in \\Z$. Nearest-integer rounding gives the reverse exponent bound, so the base-$b$ irrationality exponent of $\\pi$ equals $1$. We deduce that $|\\pi - p/q| > q^{-1-\\varepsilon}$ holds for all sufficiently large integers $q$ whose prime factors lie in a fixed finite set $S$ and all $p \\in \\Z$. Consequently, the greatest prime factor of the denominator of the $k$-th simple continued-fraction convergent to $\\pi$ tends to infinity, and in every base $b \\ge 2$ the number of digit changes among the first $N$ base-$b$ digits of $\\pi$ grows faster than any constant multiple of $\\log N$.":
        "对所有充分大的整数 $n$ 及所有 $p \\in \\Z$ 成立。由最近整数取整可得相反方向的指数界，从而 $\\pi$ 的 $b$ 进制无理性指数等于 $1$。由此推得，对任意固定有限素数集 $S$，当整数 $q$ 充分大且其素因子全部属于 $S$ 时，对所有 $p \\in \\Z$ 都有 $|\\pi - p/q| > q^{-1-\\varepsilon}$。进而，$\\pi$ 的第 $k$ 个简单连分数渐近分数分母的最大素因子趋于无穷大；在任意进制 $b \\ge 2$ 下，$\\pi$ 的前 $N$ 位小数数字中的数位变化次数也快于 $\\log N$ 的任意常数倍。",

    "The proof builds on the separated-weight interpolation theorem and analytic collision estimate used to establish $\\mu(\\pi) = 2$. When all approximation denominators $q_i = b^{n_i}$ are powers of a single base $b$, clearing denominators expands each matrix row as a sum of fixed Gaussian-integer vectors weighted by powers of $b$. Multilinearity forces distinct row labels in every nonvanishing term of the determinant, and counting labels of low weight extracts a large power of $b$ dividing the determinant. This arithmetic divisibility strengthens the determinant lower bound enough to bridge the entire gap from exponent $2$ down to $1$.":
        "证明以建立 $\\mu(\\pi) = 2$ 所用的分离权重插值定理和解析碰撞估计为基础。当所有逼近分母 $q_i = b^{n_i}$ 都是同一底数 $b$ 的幂时，消去分母会把矩阵的每一行展开为若干固定高斯整数向量乘以 $b$ 的幂次的线性组合。行列式的多重线性性迫使每个非零展开项中的行标签互不相同，而对低权重标签进行计数则能从行列式中提取出 $b$ 的高次幂因子。这一算术整除性将行列式下界大幅加强，从而跨越从指数 $2$ 到指数 $1$ 的全部鸿沟。",

    "Introduction": "引言",

    "How closely can rational numbers with restricted denominators approximate $\\pi$? When all denominators $q \\ge 1$ are permitted, Dirichlet's theorem gives infinitely many fractions $p/q$ satisfying $|\\pi - p/q| < q^{-2}$, and the classical conjecture that the irrationality exponent $\\mu(\\pi)$ equals $2$ was recently established in~\\cite{openai2026}. If we restrict denominators to powers $q = b^n$ of a fixed integer base $b \\ge 2$—which arise directly from truncating the base-$b$ expansion of $\\pi$—then rounding $b^n \\pi$ to a nearest integer always achieves $|\\pi - p/b^n| \\le \\frac{1}{2} b^{-n}$, dropping the natural threshold from $2$ to $1$.":
        "分母受限的有理数究竟能以多高的精度逼近 $\\pi$？当允许取遍一切分母 $q \\ge 1$ 时，狄利克雷定理给出无穷多个满足 $|\\pi - p/q| < q^{-2}$ 的分数 $p/q$，而关于无理性指数 $\\mu(\\pi) = 2$ 的经典猜想也已于近期在文献~\\cite{openai2026} 中得到证明。若将分母限制为固定整数底数 $b \\ge 2$ 的幂 $q = b^n$（这直接对应于截断 $\\pi$ 的 $b$ 进制展开），则将 $b^n\\pi$ 取到最近整数恒能达到 $|\\pi - p/b^n| \\le \\frac{1}{2}b^{-n}$，自然阈值便从 $2$ 降至 $1$。",

    "For a real number $y$, write $\\|y\\| = \\min_{p \\in \\Z} |y - p|$ for its distance to the nearest integer. Following Rivoal~\\cite[\\S7]{rivoal2008}, define the base-$b$ irrationality exponent of an irrational real number $x$ by":
        "对实数 $y$，记 $\\|y\\| = \\min_{p \\in \\Z} |y - p|$ 为其到最近整数的距离。沿用 Rivoal~\\cite[\\S7]{rivoal2008} 的定义，无理实数 $x$ 的 $b$ 进制无理性指数定义为",

    "Equivalently,": "等价地，",

    "In the notation of Amou and Bugeaud~\\cite{amou-bugeaud2010} and Bugeaud~\\cite[Ch.~7]{bugeaud2012}, the limsup on the right is denoted by $v_b(x)$, so $\\mu_b(x) = 1 + v_b(x)$. Nearest-integer rounding guarantees $\\mu_b(x) \\ge 1$ for every $x$, while $\\mu(\\pi) = 2$ gives $\\mu_b(\\pi) \\le 2$. Our main result closes the gap between $1$ and $2$ completely.":
        "在 Amou 与 Bugeaud~\\cite{amou-bugeaud2010} 以及 Bugeaud~\\cite[Ch.~7]{bugeaud2012} 的记号中，右侧的上极限记作 $v_b(x)$，即 $\\mu_b(x) = 1 + v_b(x)$。最近整数取整保证对任意 $x$ 均有 $\\mu_b(x) \\ge 1$，而 $\\mu(\\pi) = 2$ 给出 $\\mu_b(\\pi) \\le 2$。本文的主要结果彻底弥合了 $1$ 与 $2$ 之间的差距。",

    "For every integer $b \\ge 2$, we have $\\mu_b(\\pi) = 1$. Equivalently, for every integer $b \\ge 2$ and every real $\\nu > 1$, there exists a threshold $n_0(b,\\nu)$ such that":
        "对任意整数 $b \\ge 2$，均有 $\\mu_b(\\pi) = 1$。等价地，对任意整数 $b \\ge 2$ 与任意实数 $\\nu > 1$，存在阈值 $n_0(b,\\nu)$，使得",

    "for all integers $n \\ge n_0(b,\\nu)$ and all $p \\in \\Z$.":
        "对所有整数 $n \\ge n_0(b,\\nu)$ 及所有 $p \\in \\Z$ 成立。",

    "The inequality~\\eqref{eq:main-bound} holds for all integer numerators $p$, whether or not $p$ is coprime to $b$. As in Roth's theorem~\\cite{roth1955} and Ridout's $p$-adic extension~\\cite{ridout1957, ridout1958}, the proof proceeds by contradiction and does not yield an effective value for $n_0(b,\\nu)$.":
        "不等式~\\eqref{eq:main-bound} 对一切整数分子 $p$ 均成立，无论 $p$ 是否与 $b$ 互素。与 Roth 定理~\\cite{roth1955} 及 Ridout 的 $p$-adic 推广~\\cite{ridout1957, ridout1958} 相同，本文采用反证法，并不给出 $n_0(b,\\nu)$ 的有效界。",

    "A covering argument transfers Theorem~\\ref{thm:main} from powers of a single base $b$ to all integers supported on a fixed finite set of primes.":
        "通过一个覆盖论证，可将定理~\\ref{thm:main} 从单一底数 $b$ 的幂推广到素因子支集落在任意固定有限素数集中的一切整数。",

    "Let $S$ be a finite set of primes and let $\\varepsilon > 0$. There exists $q_0(S,\\varepsilon)$ such that every integer $q \\ge q_0(S,\\varepsilon)$ having all its prime factors in $S$ satisfies":
        "设 $S$ 为有限素数集且 $\\varepsilon > 0$。存在 $q_0(S,\\varepsilon)$，使得对所有满足 $q \\ge q_0(S,\\varepsilon)$ 且全部素因子均属于 $S$ 的整数 $q$，均有",

    "for all $p \\in \\Z$.": "对所有 $p \\in \\Z$ 成立。",

    "Two direct consequences follow for continued fractions and the digital expansion of $\\pi$. Denote by $P(q)$ the greatest prime factor of a positive integer $q$, with $P(1) = 1$.":
        "由此可直接得出关于 $\\pi$ 的连分数与进制展开的两个推论。记 $P(q)$ 为正整数 $q$ 的最大素因子，并约定 $P(1) = 1$。",

    "Let $(p_k/q_k)_{k \\ge 1}$ be any sequence of rational numbers with $q_k \\to \\infty$ satisfying $|\\pi - p_k/q_k| \\le q_k^{-1-\\delta}$ for some fixed $\\delta > 0$. Then $P(q_k) \\to \\infty$ as $k \\to \\infty$. In particular, the greatest prime factor of the denominator of the $k$-th simple continued-fraction convergent to $\\pi$ tends to infinity.":
        "设 $(p_k/q_k)_{k \\ge 1}$ 为任意有理数列，满足 $q_k \\to \\infty$ 且对某个固定 $\\delta > 0$ 有 $|\\pi - p_k/q_k| \\le q_k^{-1-\\delta}$。则当 $k \\to \\infty$ 时必有 $P(q_k) \\to \\infty$。特别地，$\\pi$ 的第 $k$ 个简单连分数渐近分数分母的最大素因子趋于无穷大。",

    "Write the base-$b$ expansion of $\\pi$ as": "将 $\\pi$ 的 $b$ 进制展开写作",

    "and let $C_b(N) = \\#\\{1 \\le k \\le N : d_k \\ne d_{k+1}\\}$ count the indices $k \\le N$ at which the digit changes from $d_k$ to $d_{k+1}$.":
        "并记 $C_b(N) = \\#\\{1 \\le k \\le N : d_k \\ne d_{k+1}\\}$ 为满足 $k \\le N$ 且第 $k$ 位与第 $k+1$ 位数字不同的下标个数。",

    "Let $b \\ge 2$ be an integer.": "设 $b \\ge 2$ 为整数。",

    "For every $\\varepsilon > 0$, there exists $n_1(b,\\varepsilon)$ such that for all $n \\ge n_1(b,\\varepsilon)$, the base-$b$ digits $d_{n+1}, d_{n+2}, \\dots, d_{\\lfloor(1+\\varepsilon)n\\rfloor}$ of $\\pi$ cannot all be equal.":
        "对任意 $\\varepsilon > 0$，存在 $n_1(b,\\varepsilon)$，使得对所有 $n \\ge n_1(b,\\varepsilon)$，$\\pi$ 的 $b$ 进制数字 $d_{n+1}, d_{n+2}, \\dots, d_{\\lfloor(1+\\varepsilon)n\\rfloor}$ 不可能全部相等。",

    "We have": "我们有",

    "Consequently, for every fixed digit $d \\in \\{0, \\dots, b-1\\}$, the number of positions $1 \\le k \\le N$ with $d_k \\ne d$ divided by $\\log N$ tends to infinity. In particular, in base $2$, both the number of zeros and the number of ones among the first $N$ binary digits of $\\pi$ exceed any constant multiple of $\\log N$ for large $N$.":
        "因此，对任意固定数字 $d \\in \\{0, \\dots, b-1\\}$，前 $N$ 位中满足 $d_k \\ne d$ 的位置数除以 $\\log N$ 趋于无穷大。特别地，在二进制下，当 $N$ 充分大时，$\\pi$ 的前 $N$ 位二进制数字中 $0$ 的个数和 $1$ 的个数均超过 $\\log N$ 的任意常数倍。",

    "Background and related work": "背景与相关工作",

    "Borel~\\cite{borel1909} proved that Lebesgue-almost every real number is normal in every integer base $b \\ge 2$, and Khinchin's metric theory~\\cite{khinchin1964} implies that almost every real number $x$ satisfies $\\mu(x) = 2$ and $\\mu_b(x) = 1$ for every $b \\ge 2$. More detailed relations between $\\mu_b(x)$, $b$-ary expansions, and Cantor sets have been established by Bugeaud~\\cite{bugeaud2004, bugeaud2008, bugeaud2012} and Amou and Bugeaud~\\cite{amou-bugeaud2010}. For algebraic irrational numbers $\\alpha$, Roth's theorem~\\cite{roth1955} proves $\\mu(\\alpha) = 2$, and Ridout's $p$-adic theorem~\\cite{ridout1957, ridout1958} proves $\\mu_b(\\alpha) = 1$ along with the $S$-unit lower bound $|\\alpha - p/q| > q^{-1-\\varepsilon}$. Ridout's theorem also yields quantitative digit bounds for algebraic numbers, later sharpened by Bailey, Borwein, Crandall, and Pomerance~\\cite{bbcp2004} and by Adamczewski and Bugeaud~\\cite{adamczewski-bugeaud2007}, who proved that the base-$b$ expansion of an irrational algebraic number cannot be generated by a finite automaton.":
        "Borel~\\cite{borel1909} 证明了勒贝格几乎所有实数在任意整数进制 $b \\ge 2$ 下都是正规数，而 Khinchin 的度量理论~\\cite{khinchin1964} 蕴含几乎所有实数 $x$ 对每个 $b \\ge 2$ 均满足 $\\mu(x) = 2$ 与 $\\mu_b(x) = 1$。Bugeaud~\\cite{bugeaud2004, bugeaud2008, bugeaud2012} 以及 Amou 与 Bugeaud~\\cite{amou-bugeaud2010} 进一步揭示了 $\\mu_b(x)$、$b$ 进制展开与康托尔集之间的精细联系。对于代数无理数 $\\alpha$，Roth 定理~\\cite{roth1955} 证明了 $\\mu(\\alpha) = 2$，Ridout 的 $p$-adic 定理~\\cite{ridout1957, ridout1958} 证明了 $\\mu_b(\\alpha) = 1$ 以及 $S$-单位下界 $|\\alpha - p/q| > q^{-1-\\varepsilon}$。Ridout 定理还导出了代数数数字复杂度的定量下界，随后被 Bailey、Borwein、Crandall 与 Pomerance~\\cite{bbcp2004} 以及 Adamczewski 与 Bugeaud~\\cite{adamczewski-bugeaud2007} 进一步加强；后者证明了无理代数数的 $b$ 进制展开不能由有限自动机生成。",

    "For classical transcendental constants such as $\\pi$, proving normality or even nontrivial digit-complexity bounds remains deeply challenging~\\cite{bailey-crandall2002, waldschmidt2004}. Rivoal~\\cite{rivoal2008} introduced the base-$2$ exponent $\\mu_2(x)$ precisely to study the binary bits-counting function, showed that $\\mu_2(\\pi) = 1$ implies Corollary~\\ref{cor:digits}(b) in base $2$, and noted that the exponent $\\mu_2(\\pi)$ remained undetermined~\\cite[\\S\\S1, 7]{rivoal2008}. Fischler and Rivoal~\\cite{fischler-rivoal2018} established sharp base-$b$ approximation bounds for values of $G$-functions at rational points $a/b$ when $b$ is sufficiently large, leaving fixed small bases such as $b=2$ out of reach.":
        "对于 $\\pi$ 等经典超越常数，证明正规性乃至非平凡的数字复杂度下界始终极具挑战性~\\cite{bailey-crandall2002, waldschmidt2004}。Rivoal~\\cite{rivoal2008} 引入二进制指数 $\\mu_2(x)$ 正是为了研究二进制位计数函数，他指出 $\\mu_2(\\pi) = 1$ 蕴含推论~\\ref{cor:digits}(b) 的二进制情形，同时指出 $\\mu_2(\\pi)$ 的值尚未确定~\\cite[\\S\\S1, 7]{rivoal2008}。Fischler 与 Rivoal~\\cite{fischler-rivoal2018} 对充分大底数 $b$ 下的 $G$-函数在有理点 $a/b$ 处的值建立了尖锐的 $b$ 进制逼近界，但 $b=2$ 等固定小底数仍在其方法覆盖范围之外。",

    "Rational approximations to $\\pi$ with unrestricted denominators have a long history beginning with Mahler's bound $\\mu(\\pi) \\le 42$ (and $30$ eventually)~\\cite{mahler1953}. Subsequent Pad\\'e and integral refinements by Mignotte~\\cite{mignotte1974}, Chudnovsky~\\cite{chudnovsky1982}, Hata~\\cite{hata1993}, Salikhov~\\cite{salikhov2008, salikhov2010}, and Zeilberger and Zudilin~\\cite{zeilberger-zudilin2020} improved the bound to $\\mu(\\pi) \\le 7.103205\\dots$. OpenAI~\\cite{openai2026} resolved $\\mu(\\pi) = 2$ by proving a multivariable separated-weight interpolation theorem on the logarithmic curve and combining it with Laurent's interpolation-determinant framework~\\cite{laurent1991, laurent2000}. When specialized to power denominators $q = b^n$, $\\mu(\\pi) = 2$ gives $\\mu_b(\\pi) \\le 2$.":
        "分母不受限的 $\\pi$ 的有理逼近有着悠久历史，始于 Mahler 的界 $\\mu(\\pi) \\le 42$（以及最终的 $30$）~\\cite{mahler1953}。此后 Mignotte~\\cite{mignotte1974}、Chudnovsky~\\cite{chudnovsky1982}、Hata~\\cite{hata1993}、Salikhov~\\cite{salikhov2008, salikhov2010} 以及 Zeilberger 与 Zudilin~\\cite{zeilberger-zudilin2020} 通过 Pad\\'e 逼近与积分构造不断改进，将上界推进至 $\\mu(\\pi) \\le 7.103205\\dots$。OpenAI~\\cite{openai2026} 在对数曲线上证明了多变量分离权重插值定理，并将其与 Laurent 的插值行列式框架~\\cite{laurent1991, laurent2000} 相结合，最终确立了 $\\mu(\\pi) = 2$。将其特化到幂分母 $q = b^n$ 时，可得 $\\mu_b(\\pi) \\le 2$。",

    "For continued-fraction convergents $p_k/q_k$, Erd\\H{o}s and Mahler~\\cite{erdos-mahler1939} proved that if $P(q_k)$ stays bounded for all $k$, then the number must be a Liouville number, and conjectured the same conclusion if $P(p_k q_k)$ is bounded along an infinite subsequence. Knowing $\\mu(\\pi) = 2$ rules out Liouville behavior for $\\pi$, yet ruling out bounded $P(q_k)$ along a subsequence of convergents requires excluding $S$-smooth denominators with exponent $2$, which lies just beyond $\\mu(\\pi) = 2$. Allez~\\cite[\\S\\S4, 6.3]{allez2026} posed the convergent prime-factor question for $\\pi$, noted extra divisibility by $b$ in small interpolation determinants, and highlighted the competing loss from Taylor truncation of the logarithm.":
        "对于连分数渐近分数 $p_k/q_k$，Erd\\H{o}s 与 Mahler~\\cite{erdos-mahler1939} 证明了若 $P(q_k)$ 对一切 $k$ 一致有界，则该数必为 Liouville 数，并猜想若仅沿无穷子列有 $P(p_k q_k)$ 有界亦然。已知 $\\mu(\\pi) = 2$ 虽可排除 $\\pi$ 为 Liouville 数，但要排除渐近分数分母沿某子列保持 $P(q_k)$ 有界，还需在指数 $2$ 处排除 $S$-光滑分母，这恰恰超出了 $\\mu(\\pi) = 2$ 所能触及的边界。Allez~\\cite[\\S\\S4, 6.3]{allez2026} 提出了关于 $\\pi$ 的渐近分数素因子问题，注意到了小规模插值行列式中 $b$ 的额外整除性，并指出了对数泰勒截断所带来的竞争性损失。",

    "Overview of the proof": "证明概览",

    "To see clearly why exponent $2$ is a hard barrier for general denominators and how power denominators break through to exponent $1$, consider the determinant comparison in~\\cite{openai2026}. Assume towards a contradiction that infinitely many approximations $|\\pi - p/b^n| \\le b^{-n\\nu}$ exist for some $\\nu > 1$. Given $m$ widely separated approximations $p_i/q_i$ with $q_i = b^{n_i}$ and weights $w_i = \\lceil \\log q_i \\rceil$, the separated-weight interpolation theorem produces, for arbitrarily large degree parameter $H$, a nonvanishing $M \\times M$ minor $\\Delta_H = \\det \\mathcal{M}_H$ whose rows are indexed by triples $(j, s, \\beta)$ with $0 \\le j < K$ and $v_0 s + (w \\cdot \\beta)/\\theta < H$.":
        "为看清为何指数 $2$ 对一般分母构成硬性壁垒、而幂分母又如何突破至指数 $1$，我们考察文献~\\cite{openai2026} 中的行列式比较框架。反设存在某个 $\\nu > 1$ 及无穷多个逼近 $|\\pi - p/b^n| \\le b^{-n\\nu}$。给定 $m$ 组充分分离的逼近 $p_i/q_i$（其中 $q_i = b^{n_i}$，权重 $w_i = \\lceil \\log q_i \\rceil$），分离权重插值定理对任意大的次数参数 $H$ 均给出一个非零的 $M \\times M$ 子式 $\\Delta_H = \\det \\mathcal{M}_H$，其行指标为三元组 $(j, s, \\beta)$，满足 $0 \\le j < K$ 且 $v_0 s + (w \\cdot \\beta)/\\theta < H$。",

    "On the analytic side, translating each row of $\\mathcal{M}_H$ to exact logarithmic periods $2\\pi\\ii j$ and applying Laurent's degree-collision principle~\\cite{laurent2000} yields the upper bound":
        "在解析方面，将 $\\mathcal{M}_H$ 的每一行平移到精确的对数周期 $2\\pi\\ii j$ 并应用 Laurent 的次数碰撞原理~\\cite{laurent2000}，可得上界",

    "where $0 < \\theta < A < 1$, $\\eta \\in (0,1)$, $N_A(H) = \\#\\{a \\in \\N^m : w \\cdot a \\le AH\\}$, and $\\bar{w}_H = \\frac{1}{MH}\\sum_{\\rho} w \\cdot \\beta_\\rho \\in [0, \\theta]$. As we verify in Proposition~\\ref{prop:analytic}, this analytic upper bound relies solely on $\\nu > 0$.":
        "其中 $0 < \\theta < A < 1$，$\\eta \\in (0,1)$，$N_A(H) = \\#\\{a \\in \\N^m : w \\cdot a \\le AH\\}$，而 $\\bar{w}_H = \\frac{1}{MH}\\sum_{\\rho} w \\cdot \\beta_\\rho \\in [0, \\theta]$。正如命题~\\ref{prop:analytic} 所验证的，这一解析上界仅依赖 $\\nu > 0$。",

    "On the arithmetic side, clearing the rational denominators $q_i^{\\alpha_i - \\beta_i}$ and the Taylor denominators of the truncated logarithms yields a Gaussian-integer matrix $\\widetilde{\\mathcal{M}}_H$. For general denominators $q_i$, one knows only that $|\\det \\widetilde{\\mathcal{M}}_H| \\ge 1$, giving the lower bound":
        "在算术方面，消去有理分母 $q_i^{\\alpha_i - \\beta_i}$ 与截断对数的泰勒分母后，得到高斯整数矩阵 $\\widetilde{\\mathcal{M}}_H$。对于一般分母 $q_i$，人们仅能利用 $|\\det \\widetilde{\\mathcal{M}}_H| \\ge 1$，从而得到下界",

    "Comparing this against $-\\nu(A(1-\\eta) - \\bar{w}_H)$ uniformly over $\\bar{w}_H \\in [0, \\theta]$ forces $\\nu(A(1-\\eta) - \\theta) > 1 - \\theta$. The geometric volume conditions $K\\theta^m < 1$ and $B > A$ constrain $A$ and $\\theta$ to the wedge $A^2 < \\theta < A < 1$. By the AM--GM inequality, every point $(\\theta, A)$ in this wedge satisfies $A < \\sqrt{\\theta} < (1+\\theta)/2$, so":
        "将其与 $-\\nu(A(1-\\eta) - \\bar{w}_H)$ 在 $\\bar{w}_H \\in [0, \\theta]$ 上一致比较，迫使 $\\nu(A(1-\\eta) - \\theta) > 1 - \\theta$。几何体积条件 $K\\theta^m < 1$ 与 $B > A$ 将 $A$ 和 $\\theta$ 限制在楔形区域 $A^2 < \\theta < A < 1$ 内。由算术–几何平均不等式，该区域中的每一点 $(\\theta, A)$ 都满足 $A < \\sqrt{\\theta} < (1+\\theta)/2$，因此",

    "and the method for general denominators stops at $\\nu > 2$.":
        "于是针对一般分母的方法必然止步于 $\\nu > 2$。",

    "When every denominator $q_i = b^{n_i}$ is a power of the \\emph{same} base $b$, each row $\\rho = (j, s, \\beta)$ of $\\widetilde{\\mathcal{M}}_H$ expands as an integer combination of fixed Gaussian-integer row vectors $v_{j,a,\\ell}$ multiplied by powers $b^{e(a) - e(\\beta)}$ of that single integer $b$, where $e(a) = \\sum_{i=1}^m n_i a_i$. By multilinearity, $\\det \\widetilde{\\mathcal{M}}_H$ splits into determinants built from rows $v_{j_\\rho, a_\\rho, \\ell_\\rho}$, and any term with a repeated label $(j, a, \\ell)$ vanishes. Because at most $\\eta M$ labels have $w \\cdot a \\le A H$, at least $(1-\\eta)M$ rows in every surviving term carry weight $w \\cdot a_\\rho > AH$. Consequently, a large power of $b$ divides $\\det \\widetilde{\\mathcal{M}}_H$ in $\\Z[\\ii]$, even when $b$ is composite. Undoing the row rescalings cancels the row exponents $e(\\beta_\\rho)$ identically and upgrades the arithmetic lower bound to":
        "当所有分母 $q_i = b^{n_i}$ 均为\\emph{同一}底数 $b$ 的幂时，$\\widetilde{\\mathcal{M}}_H$ 的每一行 $\\rho = (j, s, \\beta)$ 都可展开为固定高斯整数行向量 $v_{j,a,\\ell}$ 乘以该单一整数 $b$ 的幂 $b^{e(a) - e(\\beta)}$ 的整系数线性组合，其中 $e(a) = \\sum_{i=1}^m n_i a_i$。由多重线性性，$\\det \\widetilde{\\mathcal{M}}_H$ 分解为若干由行向量 $v_{j_\\rho, a_\\rho, \\ell_\\rho}$ 构成的行列式之和，凡是出现重复标签 $(j, a, \\ell)$ 的项均恒为零。由于至多有 $\\eta M$ 个标签满足 $w \\cdot a \\le A H$，每个非零项中至少有 $(1-\\eta)M$ 行携带权重 $w \\cdot a_\\rho > AH$。因此，即便 $b$ 为合数，$b$ 的高次幂仍会在 $\\Z[\\ii]$ 中整除 $\\det \\widetilde{\\mathcal{M}}_H$。还原行缩放后，行指数 $e(\\beta_\\rho)$ 精确抵消，从而将算术下界提升为",

    "Contradicting the analytic bound now requires only $\\nu(A(1-\\eta) - \\theta) > 1 - A(1-\\eta)$. Near the upper boundary $A = \\sqrt{\\theta}$ of the admissible wedge as $\\theta$ approaches $1$,":
        "此时要与解析上界产生矛盾，只需满足 $\\nu(A(1-\\eta) - \\theta) > 1 - A(1-\\eta)$。在允许楔形区域的上边界 $A = \\sqrt{\\theta}$ 附近，当 $\\theta$ 趋近于 $1$ 时，",

    "so every $\\nu > 1$ enters the wedge (Figure~\\ref{fig:wedge}).":
        "因而每一个 $\\nu > 1$ 都能进入该楔形区域（见图~\\ref{fig:wedge}）。",

    "The admissible parameter wedge $A^2 < \\theta < A < 1$ near $(1,1)$. For general denominators, the condition $\\nu(A-\\theta) > 1-\\theta$ keeps the threshold line $A = (1+\\theta)/2$ (dashed) above $\\sqrt{\\theta}$ for all $\\theta < 1$. Common-base divisibility shifts the threshold to $\\nu(A-\\theta) > 1-A$, whose boundary lines $A = (1+\\nu\\theta)/(1+\\nu)$ slice across the interior of the wedge for every $\\nu > 1$.":
        "$(1,1)$ 附近的允许参数楔形区域 $A^2 < \\theta < A < 1$。对于一般分母，条件 $\\nu(A-\\theta) > 1-\\theta$ 使阈值直线 $A = (1+\\theta)/2$（虚线）对一切 $\\theta < 1$ 均位于 $\\sqrt{\\theta}$ 上方。公共底数整除性将阈值平移至 $\\nu(A-\\theta) > 1-A$，其边界直线 $A = (1+\\nu\\theta)/(1+\\nu)$ 对每个 $\\nu > 1$ 都横切穿过楔形区域的内部。",

    "Notation and conventions": "记号与约定",

    "Throughout the paper, $\\N = \\{0, 1, 2, \\dots\\}$ denotes the nonnegative integers, all logarithms are natural, and $\\log(1+t) = \\sum_{k=1}^{\\infty} (-1)^{k-1} t^k / k$ denotes the formal power series at $t = 0$. Multi-indices $\\alpha = (\\alpha_1, \\dots, \\alpha_m)$ lie in $\\N^m$, with length $|\\alpha| = \\sum_{i=1}^m \\alpha_i$, coordinatewise order $\\alpha \\le \\beta$ meaning $\\alpha_i \\le \\beta_i$ for all $1 \\le i \\le m$, and $\\binom{\\alpha}{\\beta} = \\prod_{i=1}^m \\binom{\\alpha_i}{\\beta_i}$, where $\\binom{u}{v} = 0$ if $v > u$. For a formal series $f$, $[t^s u^\\beta] f$ denotes the coefficient of $t^s u_1^{\\beta_1} \\cdots u_m^{\\beta_m}$ in $f$. Given a weight vector $w = (w_1, \\dots, w_m) \\in (0, \\infty)^m$, write $w \\cdot \\alpha = \\sum_{i=1}^m w_i \\alpha_i$.":
        "全文中，$\\N = \\{0, 1, 2, \\dots\\}$ 表示非负整数集，所有对数均指自然对数，$\\log(1+t) = \\sum_{k=1}^{\\infty} (-1)^{k-1} t^k / k$ 表示 $t = 0$ 处的形式幂级数。多重指标 $\\alpha = (\\alpha_1, \\dots, \\alpha_m)$ 属于 $\\N^m$，其长度为 $|\\alpha| = \\sum_{i=1}^m \\alpha_i$，逐坐标偏序 $\\alpha \\le \\beta$ 表示对所有 $1 \\le i \\le m$ 均有 $\\alpha_i \\le \\beta_i$，且 $\\binom{\\alpha}{\\beta} = \\prod_{i=1}^m \\binom{\\alpha_i}{\\beta_i}$，其中当 $v > u$ 时约定 $\\binom{u}{v} = 0$。对形式级数 $f$，$[t^s u^\\beta] f$ 表示 $t^s u_1^{\\beta_1} \\cdots u_m^{\\beta_m}$ 在 $f$ 中的系数。给定权重向量 $w = (w_1, \\dots, w_m) \\in (0, \\infty)^m$，记 $w \\cdot \\alpha = \\sum_{i=1}^m w_i \\alpha_i$。",

    "AI Declaration": "AI 贡献声明",

    "The author discloses the following contributions of artificial intelligence systems to this work. The initial derivation of the common-base divisibility argument and the companion Lean~4 formalization (adapting the upstream separated-weight interpolation library of~\\cite{openai2026}) were produced by OpenAI's GPT-6.2 Astra. Subsequent refinement of the derivation, bibliographic cross-checking, and the primary drafting of the manuscript were carried out by Google's Gemini~4 Neon, with pre-submission review assisted by ChatGPT. Yin-Kai Yu formulated the research problem, built the AI-automated research environment, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work. Rigorous verification of the core results is supported by the accompanying machine-checked Lean~4 formalization.":
        "作者在此说明人工智能系统在本研究中的具体贡献：公共底数整除论证的初步推导以及配套的 Lean~4 形式化（基于文献~\\cite{openai2026} 的分离权重插值库进行改编）由 OpenAI 的 GPT-6.2 Astra 完成；后续推导的完善、参考文献核查以及论文的主要撰稿由 Google 的 Gemini~4 Neon 完成，ChatGPT 辅助了文稿审校；Yin-Kai Yu 提出了研究选题、搭建了 AI 自动化研究环境，在部分理解技术细节的基础上审阅了全稿并承担作者责任。核心结论的严格正确性由随附的机器验证 Lean~4 形式化提供支撑。",

    "Interpolation input and the analytic upper bound": "插值输入与解析上界",

    "In this section we recall the separated-weight interpolation theorem from~\\cite{openai2026}, set up the minor associated with $m$ approximations to $\\pi$, and derive the analytic upper bound on its determinant.":
        "本节回顾文献~\\cite{openai2026} 中的分离权重插值定理，构造与 $\\pi$ 的 $m$ 组逼近相联系的插值矩阵子式，并推导出其行列式的解析上界。",

    "Separated-weight interpolation": "分离权重插值定理",

    "Let $m \\ge 1$ be an integer. For positive rational numbers $W = (w_0, w_1, \\dots, w_m)$, let $\\mathcal{P}_W(H)$ be the complex vector space of polynomials $P(Y, X_1, \\dots, X_m)$ supported on monomials $Y^h X^\\alpha$ with $w_0 h + w \\cdot \\alpha \\le H$, where $w = (w_1, \\dots, w_m)$. For positive rational numbers $V = (v_0, v_1, \\dots, v_m)$, let $\\mathcal{J}_V(H)$ be the quotient of $\\C[[t, u_1, \\dots, u_m]]$ by the ideal of series whose monomials $t^s u^\\beta$ all satisfy $v_0 s + v \\cdot \\beta \\ge H$, where $v = (v_1, \\dots, v_m)$. A basis of $\\mathcal{J}_V(H)$ is indexed by pairs $(s, \\beta) \\in \\N \\times \\N^m$ satisfying":
        "设 $m \\ge 1$ 为整数。对正有理数权重 $W = (w_0, w_1, \\dots, w_m)$，记 $\\mathcal{P}_W(H)$ 为支集落在满足 $w_0 h + w \\cdot \\alpha \\le H$ 的单项式 $Y^h X^\\alpha$ 上的复系数多项式空间，其中 $w = (w_1, \\dots, w_m)$。对正有理数权重 $V = (v_0, v_1, \\dots, v_m)$，记 $\\mathcal{J}_V(H)$ 为 $\\C[[t, u_1, \\dots, u_m]]$ 商去所有单项式 $t^s u^\\beta$ 均满足 $v_0 s + v \\cdot \\beta \\ge H$ 的级数理想所得的商空间，其中 $v = (v_1, \\dots, v_m)$。$\\mathcal{J}_V(H)$ 的一组基由所有满足下式的数对 $(s, \\beta) \\in \\N \\times \\N^m$ 指标化：",

    "Separated-weight interpolation {\\cite[Theorem~2.1]{openai2026}}":
        "分离权重插值 {\\cite[Theorem~2.1]{openai2026}}",

    "Fix integers $m, K \\ge 1$ and positive rational numbers $w_0, v_0, \\theta$ with $0 < \\theta < 1$ satisfying":
        "固定整数 $m, K \\ge 1$ 及正有理数 $w_0, v_0, \\theta$，满足 $0 < \\theta < 1$ 且",

    "There exist successive lower thresholds for positive rational numbers $w_1, \\dots, w_m$, each depending only on $(m, K, w_0, v_0, \\theta)$ and the previously chosen weights $w_1, \\dots, w_{i-1}$, with the following property. Set $W = (w_0, w_1, \\dots, w_m)$ and $V = (v_0, w_1/\\theta, \\dots, w_m/\\theta)$. For any complex numbers $c_{ji}$ ($0 \\le j < K$, $1 \\le i \\le m$) such that $c_{0i}, \\dots, c_{K-1,i}$ are pairwise distinct for each $i$, the linear map":
        "存在正有理数 $w_1, \\dots, w_m$ 的逐次下界阈值（每个阈值仅依赖于 $(m, K, w_0, v_0, \\theta)$ 及此前已选取的权重 $w_1, \\dots, w_{i-1}$），使得如下性质成立：令 $W = (w_0, w_1, \\dots, w_m)$ 与 $V = (v_0, w_1/\\theta, \\dots, w_m/\\theta)$。对任意复数 $c_{ji}$（$0 \\le j < K$，$1 \\le i \\le m$），只要对每个 $i$ 均有 $c_{0i}, \\dots, c_{K-1,i}$ 两两互异，线性映射",

    "with $G_i(t) = \\log(1+t)$ is surjective for all sufficiently large, sufficiently divisible integers $H$. The divisibility condition on $H$ depends only on $W$ and $V$, while the lower threshold on $H$ may also depend on the points $c_{ji}$.":
        "（其中 $G_i(t) = \\log(1+t)$）对所有充分大且充分可除的整数 $H$ 均为满射。关于 $H$ 的整除条件仅依赖于 $W$ 与 $V$，而 $H$ 的下界阈值还可依赖于中心点 $c_{ji}$。",

    "Crucially, the separation thresholds for the weights $w_1, \\dots, w_m$ are independent of the centers $c_{ji}$, which prevents circularity when choosing approximations in Section~\\ref{sec:proof}.":
        "关键在于，权重 $w_1, \\dots, w_m$ 的分离阈值不依赖于中心点 $c_{ji}$，这避免了在第~\\ref{sec:proof} 节中选取逼近时出现循环依赖。",

    "Setup of the interpolation matrix": "插值矩阵的构造",

    "Fix an integer base $b \\ge 2$ and a real exponent $\\nu > 1$. Assume towards a contradiction that there are arbitrarily large exponents $n \\in \\N$ and integers $p \\in \\Z$ satisfying":
        "固定整数底数 $b \\ge 2$ 与实指数 $\\nu > 1$。反设存在任意大的指数 $n \\in \\N$ 与整数 $p \\in \\Z$ 满足",

    "Throughout Sections~\\ref{sec:analytic} and~\\ref{sec:arith}, we fix parameters satisfying~\\eqref{eq:vol-hyp} and a tuple of $m$ approximations, and examine the limit $H \\to \\infty$.":
        "在第~\\ref{sec:analytic} 节与第~\\ref{sec:arith} 节中，我们固定满足~\\eqref{eq:vol-hyp} 的参数及一组 $m$ 个逼近，并考察 $H \\to \\infty$ 时的渐近行为。",

    "Let $m, K \\ge 1$ be integers, let $w_0, v_0, \\theta \\in \\Q \\cap (0,\\infty)$ satisfy $0 < \\theta < 1$ and~\\eqref{eq:vol-hyp}, and fix $F > 2/\\theta$. Choose $m$ pairs $(p_i, q_i)$ from the assumed family~\\eqref{eq:assumed-approx} so that":
        "设 $m, K \\ge 1$ 为整数，$w_0, v_0, \\theta \\in \\Q \\cap (0,\\infty)$ 满足 $0 < \\theta < 1$ 与~\\eqref{eq:vol-hyp}，并固定 $F > 2/\\theta$。从假设族~\\eqref{eq:assumed-approx} 中选取 $m$ 组数对 $(p_i, q_i)$，使得",

    "Since $\\nu > 1$ and $q_i \\ge 2$, we have $q_i^{-\\nu} < 1 < \\pi$, which forces $p_i \\ne 0$ for every $i$. Put":
        "由于 $\\nu > 1$ 且 $q_i \\ge 2$，有 $q_i^{-\\nu} < 1 < \\pi$，从而对每个 $i$ 必有 $p_i \\ne 0$。记",

    "and suppose $w_1, \\dots, w_m$ meet the successive lower thresholds of Theorem~\\ref{thm:interp}. Define the truncation orders and truncated logarithmic polynomials by":
        "并假设 $w_1, \\dots, w_m$ 满足定理~\\ref{thm:interp} 的逐次下界阈值。定义截断阶数与截断对数多项式为",

    "with an empty sum equal to zero. Since $F > 2/\\theta$, we have $v_0 T_i \\ge F w_i > 2 w_i / \\theta > w_i/\\theta$, so $\\log(1+t) - G_i(t)$ begins at $V$-weight $v_0 T_i > w_i/\\theta$. Substituting $u_i \\mapsto u_i + G_i(t) - \\log(1+t)$ is therefore an invertible filtered automorphism of $\\C[[t, u_1, \\dots, u_m]]$ preserving the ideal of series of $V$-weight at least $H$. Moreover, for each $1 \\le i \\le m$, the centers $c_{ji} = j r_i$ ($0 \\le j < K$) are pairwise distinct because $p_i \\ne 0$. Theorem~\\ref{thm:interp} ensures that the modified map~\\eqref{eq:interp-map}, with $G_i(t)$ in place of $\\log(1+t)$ and $c_{ji} = j r_i$, is surjective for arbitrarily large integers $H$.":
        "并约定空和为零。由 $F > 2/\\theta$ 可得 $v_0 T_i \\ge F w_i > 2 w_i / \\theta > w_i/\\theta$，因此 $\\log(1+t) - G_i(t)$ 的最低 $V$-权为 $v_0 T_i > w_i/\\theta$。于是替换 $u_i \\mapsto u_i + G_i(t) - \\log(1+t)$ 构成 $\\C[[t, u_1, \\dots, u_m]]$ 的一个保持 $V$-权至少为 $H$ 的级数理想不变的可逆过滤自同构。此外，对每个 $1 \\le i \\le m$，因 $p_i \\ne 0$，中心点 $c_{ji} = j r_i$（$0 \\le j < K$）两两互异。定理~\\ref{thm:interp} 保证将~\\eqref{eq:interp-map} 中的 $\\log(1+t)$ 替换为 $G_i(t)$ 且取 $c_{ji} = j r_i$ 后，修改后的映射对任意大的整数 $H$ 仍为满射。",

    "Represent this linear map in the monomial basis of $\\mathcal{P}_W(H)$ and the coefficient basis of $\\bigoplus_{j=0}^{K-1} \\mathcal{J}_V(H)$. The columns are indexed by $\\sigma = (h, \\alpha) \\in \\N \\times \\N^m$ with $w_0 h + w \\cdot \\alpha \\le H$, and the rows are indexed by $\\rho = (j, s, \\beta)$ with $0 \\le j < K$, $s \\in \\N$, $\\beta \\in \\N^m$, and $v_0 s + (w \\cdot \\beta)/\\theta < H$. The $(\\rho, \\sigma)$-entry is":
        "在 $\\mathcal{P}_W(H)$ 的单项式基与 $\\bigoplus_{j=0}^{K-1} \\mathcal{J}_V(H)$ 的系数基下写出该线性映射的矩阵。列由满足 $w_0 h + w \\cdot \\alpha \\le H$ 的 $\\sigma = (h, \\alpha) \\in \\N \\times \\N^m$ 指标化，行由满足 $0 \\le j < K$、$s \\in \\N$、$\\beta \\in \\N^m$ 且 $v_0 s + (w \\cdot \\beta)/\\theta < H$ 的 $\\rho = (j, s, \\beta)$ 指标化，其 $(\\rho, \\sigma)$-元为",

    "For each degree $H$ at which~\\eqref{eq:interp-map} is surjective, select a full-row $M \\times M$ submatrix $\\mathcal{M}_H$ with $\\Delta_H = \\det \\mathcal{M}_H \\ne 0$. Write":
        "对每一个使~\\eqref{eq:interp-map} 为满射的次数 $H$，选取一个满行秩 $M \\times M$ 子矩阵 $\\mathcal{M}_H$，使其行列式 $\\Delta_H = \\det \\mathcal{M}_H \\ne 0$。记",

    "where the sum runs over all $M$ rows $\\rho = (j_\\rho, s_\\rho, \\beta_\\rho)$ of $\\mathcal{M}_H$. For $0 < A < 1$, define the low-weight index count":
        "其中求和遍及 $\\mathcal{M}_H$ 的全部 $M$ 个行指标 $\\rho = (j_\\rho, s_\\rho, \\beta_\\rho)$。对 $0 < A < 1$，定义低权多重指标计数为",

    "With all parameters except $H$ fixed, as $H \\to \\infty$ we have":
        "当除 $H$ 外的所有参数固定且 $H \\to \\infty$ 时，有",

    "and $0 \\le \\bar{w}_H \\le \\theta$ for every $H > 0$.":
        "且对每个 $H > 0$ 均有 $0 \\le \\bar{w}_H \\le \\theta$。",

    "Each row satisfies $0 \\le w \\cdot \\beta_\\rho < \\theta(H - v_0 s_\\rho) \\le \\theta H$, so averaging over the $M$ rows yields $0 \\le \\bar{w}_H \\le \\theta$. Rescaling the defining inequalities $v_0 s + (w \\cdot \\beta)/\\theta < H$ and $w \\cdot a \\le AH$ by $H^{-1}$ identifies $M/H^{m+1}$ and $N_A(H)/H^m$ as Riemann sums for the simplices $\\{s \\ge 0,\\, \\beta \\in [0,\\infty)^m : v_0 s + (w \\cdot \\beta)/\\theta \\le 1\\}$ and $\\{a \\in [0,\\infty)^m : w \\cdot a \\le A\\}$. Since their boundaries have Lebesgue measure zero, both counts converge to $K$ times the first simplex volume and the second simplex volume, respectively.":
        "每一行都满足 $0 \\le w \\cdot \\beta_\\rho < \\theta(H - v_0 s_\\rho) \\le \\theta H$，对 $M$ 行求平均即得 $0 \\le \\bar{w}_H \\le \\theta$。将定义不等式 $v_0 s + (w \\cdot \\beta)/\\theta < H$ 与 $w \\cdot a \\le AH$ 同除以 $H$，便将 $M/H^{m+1}$ 与 $N_A(H)/H^m$ 识别为单纯形 $\\{s \\ge 0,\\, \\beta \\in [0,\\infty)^m : v_0 s + (w \\cdot \\beta)/\\theta \\le 1\\}$ 与 $\\{a \\in [0,\\infty)^m : w \\cdot a \\le A\\}$ 的黎曼和。由于两者的边界勒贝格测度均为零，两个比值分别收敛于第一个单纯形体积的 $K$ 倍与第二个单纯形的体积。",

    "The analytic upper bound": "解析上界",

    "Because~\\cite[\\S\\S3.2--3.4]{openai2026} states the analytic determinant bound under the hypothesis $\\nu > 2$, we include its derivation here to verify that every step uses only $\\nu > 0$.":
        "由于文献~\\cite[\\S\\S3.2--3.4]{openai2026} 在假设 $\\nu > 2$ 下陈述解析行列式上界，我们在此给出完整推导，以核实每一步都仅使用 $\\nu > 0$。",

    "Analytic upper bound": "解析上界",

    "Let $0 < A < 1$ and $0 < \\eta < 1$, and put $c = (\\log 2)/4$. For every degree $H > 0$ at which $\\mathcal{M}_H$ is defined,":
        "设 $0 < A < 1$ 且 $0 < \\eta < 1$，并令 $c = (\\log 2)/4$。对每一个使 $\\mathcal{M}_H$ 有定义的次数 $H > 0$，均有",

    "where": "其中",

    "and the $o(1)$ term tends to zero as $H \\to \\infty$, uniformly in the choice of the $M$ columns of $\\mathcal{M}_H$.":
        "且当 $H \\to \\infty$ 时，$o(1)$ 项关于 $\\mathcal{M}_H$ 的 $M$ 个列的选择一致趋于零。",

    "Put $\\omega = 2\\pi\\ii$. For each $a \\in \\N^m$ and each selected column monomial $P(Y, X) = Y^h X^\\alpha$, define the entire function":
        "令 $\\omega = 2\\pi\\ii$。对每个 $a \\in \\N^m$ 与每个所选列单项式 $P(Y, X) = Y^h X^\\alpha$，定义整函数",

    "which vanishes unless $a \\le \\alpha$ (in which case $w \\cdot a \\le w \\cdot \\alpha \\le H$).":
        "除非 $a \\le \\alpha$（此时必有 $w \\cdot a \\le w \\cdot \\alpha \\le H$），否则该函数恒为零。",

    "\\emph{Step 1: Exact row translation.} Set $\\epsilon_i = j(r_i - \\omega)$ and $\\tau_i(t) = G_i(t) - \\log(1+t)$. For $z = j\\omega + \\log(1+t)$, we have $e^z = e^{j\\omega}(1+t) = 1+t$ and $j r_i + G_i(t) + u_i = z + u_i + \\epsilon_i + \\tau_i(t)$. Expanding $P(e^z, z + u + \\epsilon + \\tau(t))$ first in powers of $u$ and then by the binomial theorem in $\\epsilon_i + \\tau_i(t)$ expresses every entry~\\eqref{eq:matrix-entry} as":
        "\\emph{第一步：精确行平移。} 令 $\\epsilon_i = j(r_i - \\omega)$ 与 $\\tau_i(t) = G_i(t) - \\log(1+t)$。取 $z = j\\omega + \\log(1+t)$，则有 $e^z = e^{j\\omega}(1+t) = 1+t$ 以及 $j r_i + G_i(t) + u_i = z + u_i + \\epsilon_i + \\tau_i(t)$。先将 $P(e^z, z + u + \\epsilon + \\tau(t))$ 按 $u$ 的幂次展开，再对 $\\epsilon_i + \\tau_i(t)$ 应用二项式定理，便将矩阵元~\\eqref{eq:matrix-entry} 写作",

    "where $\\tau(t)^\\gamma = \\prod_{i=1}^m \\tau_i(t)^{\\gamma_i}$ and the scalar":
        "其中 $\\tau(t)^\\gamma = \\prod_{i=1}^m \\tau_i(t)^{\\gamma_i}$，且标量",

    "is independent of the column $P$. Since $w_i \\ge 1$ for all $i$, every multi-index $a$ with $w \\cdot a \\le H$ satisfies $0 \\le a_i \\le \\lfloor H \\rfloor$, hence $0 \\le \\gamma_i \\le \\lfloor H \\rfloor$, while $0 \\le k \\le s < H/v_0$ implies $k \\le \\lfloor H/v_0 \\rfloor$. Thus each row $\\rho$ is a linear combination of at most":
        "与列 $P$ 无关。由于对所有 $i$ 均有 $w_i \\ge 1$，任何满足 $w \\cdot a \\le H$ 的多重指标 $a$ 必满足 $0 \\le a_i \\le \\lfloor H \\rfloor$，从而 $0 \\le \\gamma_i \\le \\lfloor H \\rfloor$；同时 $0 \\le k \\le s < H/v_0$ 蕴含 $k \\le \\lfloor H/v_0 \\rfloor$。因此每一行 $\\rho$ 至多是",

    "row vectors of the form $\\bigl([t^\\ell] f_{a,P}(j\\omega + \\log(1+t))\\bigr)_P$ with $a \\ge \\beta$, $w \\cdot a \\le H$, and $0 \\le \\ell \\le s$.":
        "个形如 $\\bigl([t^\\ell] f_{a,P}(j\\omega + \\log(1+t))\\bigr)_P$（其中 $a \\ge \\beta$，$w \\cdot a \\le H$，$0 \\le \\ell \\le s$）的行向量的线性组合。",

    "Suppose $\\xi_{\\rho;\\, a, \\gamma, k} \\ne 0$. Because $\\tau_i(t)$ vanishes at $t = 0$ to order at least $T_i$, the product $\\tau(t)^\\gamma$ vanishes to order at least $\\sum_{i=1}^m \\gamma_i T_i \\le k \\le s < H/v_0$. Since $T_i \\ge F w_i / v_0$, this gives $w \\cdot \\gamma < H/F$. On the circle $|t| = 1/2$, we have $|\\tau_i(t)| \\le \\sum_{n \\ge T_i} 2^{-n}/n \\le 1$, so Cauchy's estimate gives $|[t^k]\\tau(t)^\\gamma| \\le 2^k \\le 2^s \\le \\exp(H(\\log 2)/v_0)$. Furthermore, $w_i = \\lceil \\log q_i \\rceil < \\log q_i + 1$ and $\\nu > 0$ imply $q_i^{-\\nu} < e^{\\nu - \\nu w_i}$, whence":
        "设 $\\xi_{\\rho;\\, a, \\gamma, k} \\ne 0$。由于 $\\tau_i(t)$ 在 $t = 0$ 处的零点阶数至少为 $T_i$，乘积 $\\tau(t)^\\gamma$ 的零点阶数至少为 $\\sum_{i=1}^m \\gamma_i T_i \\le k \\le s < H/v_0$。又因为 $T_i \\ge F w_i / v_0$，故有 $w \\cdot \\gamma < H/F$。在圆周 $|t| = 1/2$ 上，有 $|\\tau_i(t)| \\le \\sum_{n \\ge T_i} 2^{-n}/n \\le 1$，从而柯西估计给出 $|[t^k]\\tau(t)^\\gamma| \\le 2^k \\le 2^s \\le \\exp(H(\\log 2)/v_0)$。此外，$w_i = \\lceil \\log q_i \\rceil < \\log q_i + 1$ 与 $\\nu > 0$ 蕴含 $q_i^{-\\nu} < e^{\\nu - \\nu w_i}$，因此",

    "Together with $\\binom{a}{\\beta}\\binom{a-\\beta}{\\gamma} \\le 4^{|a|}$ and $|a| \\le (w \\cdot a)/w_* \\le H/w_*$, we obtain":
        "结合 $\\binom{a}{\\beta}\\binom{a-\\beta}{\\gamma} \\le 4^{|a|}$ 与 $|a| \\le (w \\cdot a)/w_* \\le H/w_*$，可得",

    "\\emph{Step 2: Degree collisions inside each multi-index group.} By multilinearity, $\\Delta_H$ expands into at most $Q_H^M$ terms of the form $\\bigl(\\prod_\\rho \\xi_\\rho\\bigr) \\det \\mathcal{T}$, where each row $\\rho$ is assigned a multi-index $a_\\rho$ ($a_\\rho \\ge \\beta_\\rho$, $w \\cdot a_\\rho \\le H$) and an order $0 \\le \\ell_\\rho \\le s_\\rho$, and the $\\rho$-th row of $\\mathcal{T}$ is $\\bigl([t^{\\ell_\\rho}] f_{a_\\rho, P}(j_\\rho \\omega + \\log(1+t))\\bigr)_P$. Fix one such choice, and let $n_a$ count how many rows satisfy $a_\\rho = a$.":
        "\\emph{第二步：各多重指标组内的次数碰撞。} 由多重线性性，$\\Delta_H$ 展开为至多 $Q_H^M$ 个形如 $\\bigl(\\prod_\\rho \\xi_\\rho\\bigr) \\det \\mathcal{T}$ 的项，其中每行 $\\rho$ 被指派了一个多重指标 $a_\\rho$（$a_\\rho \\ge \\beta_\\rho$，$w \\cdot a_\\rho \\le H$）与阶数 $0 \\le \\ell_\\rho \\le s_\\rho$，且矩阵 $\\mathcal{T}$ 的第 $\\rho$ 行为 $\\bigl([t^{\\ell_\\rho}] f_{a_\\rho, P}(j_\\rho \\omega + \\log(1+t))\\bigr)_P$。固定这样一组选取，并记 $n_a$ 为满足 $a_\\rho = a$ 的行数。",

    "Put $R = 100K$ and $E_{\\mathrm{hol}} = 100K/w_0 + \\log(200K)/w_*$. On $|z| \\le R$, any selected column $P = Y^h X^\\alpha$ satisfies $h \\le H/w_0$, $|\\alpha| \\le H/w_*$, and $\\binom{\\alpha}{a} \\le 2^{|\\alpha|}$, so":
        "令 $R = 100K$ 且 $E_{\\mathrm{hol}} = 100K/w_0 + \\log(200K)/w_*$。在圆盘 $|z| \\le R$ 上，任意所选列 $P = Y^h X^\\alpha$ 满足 $h \\le H/w_0$、$|\\alpha| \\le H/w_*$ 与 $\\binom{\\alpha}{a} \\le 2^{|\\alpha|}$，因此",

    "Expand $f_{a,P}(z) = \\sum_{d=0}^{\\infty} c_{a,d,P} (z/R)^d$. By Cauchy's estimate on $|z| = R$, $|c_{a,d,P}| \\le e^{H E_{\\mathrm{hol}}}$ for every $d \\ge 0$. On $|t| = 1/2$, we have $|j_\\rho \\omega + \\log(1+t)| \\le 2\\pi(K-1) + \\log 2 < 50K = R/2$, so Cauchy's estimate on $|t| = 1/2$ gives":
        "展开 $f_{a,P}(z) = \\sum_{d=0}^{\\infty} c_{a,d,P} (z/R)^d$。由 $|z| = R$ 上的柯西估计，对每个 $d \\ge 0$ 均有 $|c_{a,d,P}| \\le e^{H E_{\\mathrm{hol}}}$。在 $|t| = 1/2$ 上有 $|j_\\rho \\omega + \\log(1+t)| \\le 2\\pi(K-1) + \\log 2 < 50K = R/2$，故 $|t| = 1/2$ 上的柯西估计给出",

    "Expanding $\\det \\mathcal{T}$ by row multilinearity over all degree tuples $(d_\\rho) \\in \\N^M$ yields an absolutely convergent series, since each coefficient matrix $(c_{a_\\rho, d_\\rho, P})_{\\rho, P}$ has determinant at most $M!\\, e^{M H E_{\\mathrm{hol}}}$ in modulus and $\\sum_{d \\ge 0} 2^{-d} = 2$. Whenever two distinct rows $\\rho$ and $\\rho'$ have $(a_\\rho, d_\\rho) = (a_{\\rho'}, d_{\\rho'})$, their rows in $(c_{a_\\rho, d_\\rho, P})$ are equal and the determinant vanishes. In every nonvanishing summand, the $n_a$ rows assigned to a given $a$ must receive pairwise distinct nonnegative integers $d_\\rho$, forcing":
        "按行多重线性性将 $\\det \\mathcal{T}$ 对所有次数元组 $(d_\\rho) \\in \\N^M$ 展开，所得级数绝对收敛，因为每个系数矩阵 $(c_{a_\\rho, d_\\rho, P})_{\\rho, P}$ 的行列式模长至多为 $M!\\, e^{M H E_{\\mathrm{hol}}}$ 且 $\\sum_{d \\ge 0} 2^{-d} = 2$。每当两行 $\\rho \\ne \\rho'$ 满足 $(a_\\rho, d_\\rho) = (a_{\\rho'}, d_{\\rho'})$ 时，它们在 $(c_{a_\\rho, d_\\rho, P})$ 中对应的行向量相等，行列式必为零。因此，在每个非零和项中，分配给同一 $a$ 的 $n_a$ 行必须取到两两不同的非负整数 $d_\\rho$，从而迫使",

    "Splitting $2^{-d_\\rho} = 2^{-d_\\rho/2} 2^{-d_\\rho/2}$, bounding the first factor by $2^{-\\frac{1}{4}\\sum_a n_a^2 + M/4}$, and summing $2^{-d_\\rho/2}$ freely over $d_\\rho \\ge 0$ gives":
        "将 $2^{-d_\\rho}$ 拆分为 $2^{-d_\\rho/2} 2^{-d_\\rho/2}$，把第一部分放缩为 $2^{-\\frac{1}{4}\\sum_a n_a^2 + M/4}$，再对 $d_\\rho \\ge 0$ 自由求和 $2^{-d_\\rho/2}$，得到",

    "where $c = (\\log 2)/4$.": "其中 $c = (\\log 2)/4$。",

    "\\emph{Step 3: Dichotomy between collisions and large weights.} Combining Steps 1 and 2 and using $\\sum_\\rho w \\cdot \\beta_\\rho = MH \\bar{w}_H$, each of the at most $Q_H^M$ terms has modulus at most":
        "\\emph{第三步：碰撞与大权重之间的二分。} 综合第一步与第二步，并利用 $\\sum_\\rho w \\cdot \\beta_\\rho = MH \\bar{w}_H$，可知这至多 $Q_H^M$ 个项中每一项的模长均不超过",

    "We compare the two cases for the indices $a_\\rho$:": "我们对指标 $a_\\rho$ 的分布分两种情形进行比较：",

    "If at least $\\eta M$ rows satisfy $w \\cdot a_\\rho \\le AH$, then $\\sum_{w \\cdot a \\le AH} n_a \\ge \\eta M$. Since there are at most $N_A(H)$ indices in this range, the Cauchy--Schwarz inequality gives $\\sum_a n_a^2 \\ge (\\eta M)^2 / N_A(H)$. Discarding $-\\nu\\sum_\\rho w \\cdot (a_\\rho - \\beta_\\rho) \\le 0$ (which holds since $a_\\rho \\ge \\beta_\\rho$ and $\\nu > 0$), the exponent contains $-c \\eta^2 M^2 / N_A(H)$.":
        "若至少有 $\\eta M$ 行满足 $w \\cdot a_\\rho \\le AH$，则 $\\sum_{w \\cdot a \\le AH} n_a \\ge \\eta M$。由于该范围内至多有 $N_A(H)$ 个多重指标，柯西–施瓦茨不等式给出 $\\sum_a n_a^2 \\ge (\\eta M)^2 / N_A(H)$。舍去非正项 $-\\nu\\sum_\\rho w \\cdot (a_\\rho - \\beta_\\rho) \\le 0$（因 $a_\\rho \\ge \\beta_\\rho$ 且 $\\nu > 0$），指数中包含 $-c \\eta^2 M^2 / N_A(H)$。",

    "Otherwise, more than $(1-\\eta)M$ rows satisfy $w \\cdot a_\\rho > AH$, so $\\sum_\\rho w \\cdot a_\\rho \\ge (1-\\eta) MAH$ and hence $\\sum_\\rho w \\cdot (a_\\rho - \\beta_\\rho) \\ge MH\\bigl(A(1-\\eta) - \\bar{w}_H\\bigr)$. Discarding $-c\\sum_a n_a^2 \\le 0$, the exponent contains $-\\nu M H\\bigl(A(1-\\eta) - \\bar{w}_H\\bigr)$.":
        "否则，多于 $(1-\\eta)M$ 行满足 $w \\cdot a_\\rho > AH$，故 $\\sum_\\rho w \\cdot a_\\rho \\ge (1-\\eta) MAH$，从而 $\\sum_\\rho w \\cdot (a_\\rho - \\beta_\\rho) \\ge MH\\bigl(A(1-\\eta) - \\bar{w}_H\\bigr)$。舍去非正项 $-c\\sum_a n_a^2 \\le 0$，指数中包含 $-\\nu M H\\bigl(A(1-\\eta) - \\bar{w}_H\\bigr)$。",

    "Summing over at most $Q_H^M$ terms, taking logarithms, and dividing by $MH$ adds to $E_{\\mathrm{an}} + \\max\\{\\dots\\}$ the remainder":
        "对至多 $Q_H^M$ 项求和、取对数并除以 $MH$，会在 $E_{\\mathrm{an}} + \\max\\{\\dots\\}$ 之外附加如下余项：",

    "Because $M = O(H^{m+1})$ and $Q_H = O(H^{2m+1})$ by Lemma~\\ref{lem:simplex}, this remainder tends to zero as $H \\to \\infty$, uniformly in the choice of columns, proving~\\eqref{eq:analytic-bound}.":
        "由引理~\\ref{lem:simplex} 知 $M = O(H^{m+1})$ 且 $Q_H = O(H^{2m+1})$，故当 $H \\to \\infty$ 时该余项关于列的选择一致趋于零，从而证得~\\eqref{eq:analytic-bound}。",

    "Common base divisibility and the arithmetic lower bound": "公共底数整除性与算术下界",

    "We now turn to the arithmetic side, which supplies the new ingredient needed to pass below exponent $2$. For general denominators $q_i$, clearing denominators produces a Gaussian-integer matrix $\\widetilde{\\mathcal{M}}_H$ whose nonzero determinant might be as small as $1$. When every $q_i = b^{n_i}$ is a power of the same integer $b$, each row of $\\widetilde{\\mathcal{M}}_H$ decomposes into fixed Gaussian-integer vectors weighted by powers of $b$, forcing a large common power of $b$ to divide $\\det \\widetilde{\\mathcal{M}}_H$.":
        "下面转向算术部分，这一部分提供了突破指数 $2$ 壁垒的新机制。对于一般分母 $q_i$，消去分母得到的高斯整数矩阵 $\\widetilde{\\mathcal{M}}_H$ 的非零行列式模长可能小至 $1$。然而当每个 $q_i = b^{n_i}$ 都是同一整数 $b$ 的幂时，$\\widetilde{\\mathcal{M}}_H$ 的每一行都会分解为带有 $b$ 的幂次权重的固定高斯整数向量，从而迫使 $b$ 的一个高次幂整除 $\\det \\widetilde{\\mathcal{M}}_H$。",

    "Multilinear divisibility by a common power": "公共幂次的多重线性整除性",

    "To see the mechanism in miniature, consider a $2 \\times 2$ integer matrix whose rows are $U_1 = c_{1,1} v_1 + b^{10} c_{1,2} v_2 + b^{10} c_{1,3} v_3$ and $U_2 = c_{2,1} v_1 + b^{10} c_{2,2} v_2 + b^{10} c_{2,3} v_3$, where $v_1, v_2, v_3 \\in \\Z^2$ are fixed vectors. Expanding $\\det(U_1, U_2)$ by linearity in each row produces nine determinants $\\det(v_{j_1}, v_{j_2})$. Whenever $j_1 = j_2$, the determinant vanishes. Since only $v_1$ lacks the factor $b^{10}$, every surviving pair $(j_1, j_2)$ with $j_1 \\ne j_2$ uses at least one of $v_2$ or $v_3$, so $b^{10}$ divides $\\det(U_1, U_2)$ even when $b$ is composite. Lemma~\\ref{lem:ring-dvd} generalizes this observation to an arbitrary matrix over any commutative ring $R$.":
        "为直观展示这一机制，考虑一个行向量为 $U_1 = c_{1,1} v_1 + b^{10} c_{1,2} v_2 + b^{10} c_{1,3} v_3$ 与 $U_2 = c_{2,1} v_1 + b^{10} c_{2,2} v_2 + b^{10} c_{2,3} v_3$ 的 $2 \\times 2$ 整数矩阵，其中 $v_1, v_2, v_3 \\in \\Z^2$ 为固定向量。按每行的线性性展开 $\\det(U_1, U_2)$，共得到九个行列式 $\\det(v_{j_1}, v_{j_2})$。凡是 $j_1 = j_2$ 的项均恒为零。由于仅有 $v_1$ 不含因子 $b^{10}$，每个满足 $j_1 \\ne j_2$ 的非零项至少用到 $v_2$ 或 $v_3$ 之一，从而即便 $b$ 是合数，$b^{10}$ 也必整除 $\\det(U_1, U_2)$。引理~\\ref{lem:ring-dvd} 将这一观察推广到任意交换环 $R$ 上的任意方阵。",

    "Let $R$ be a commutative ring, let $I$ and $J$ be finite index sets, and let $b \\in R$. Suppose a matrix $U = (U_{i,k})_{i,k \\in I}$ over $R$ admits a row decomposition":
        "设 $R$ 为交换环，$I$ 与 $J$ 为有限指标集，$b \\in R$。设 $R$ 上的矩阵 $U = (U_{i,k})_{i,k \\in I}$ 具有行分解",

    "where $c_{i, j} \\in R$, $v_j \\in R^I$, and $e(i, j) \\in \\N$. Suppose further that there exist integer functions $e_0 : I \\to \\N$ and $e_1 : J \\to \\N$, an integer $A_0 \\in \\N$, and a subset $J_{\\mathrm{low}} \\subseteq J$ satisfying two conditions:":
        "其中 $c_{i, j} \\in R$，$v_j \\in R^I$，$e(i, j) \\in \\N$。再设存在整数函数 $e_0 : I \\to \\N$ 与 $e_1 : J \\to \\N$、整数 $A_0 \\in \\N$ 以及子集 $J_{\\mathrm{low}} \\subseteq J$，满足以下两个条件：",

    "whenever $c_{i, j} \\ne 0$, we have $e(i, j) = e_1(j) - e_0(i) \\ge 0$, and":
        "每当 $c_{i, j} \\ne 0$ 时，均有 $e(i, j) = e_1(j) - e_0(i) \\ge 0$；并且",

    "for every $j \\in J \\setminus J_{\\mathrm{low}}$, we have $e_1(j) \\ge A_0$.":
        "对每个 $j \\in J \\setminus J_{\\mathrm{low}}$，均有 $e_1(j) \\ge A_0$。",

    "Then $b^{\\kappa}$ divides $\\det U$ in $R$, where":
        "则 $b^{\\kappa}$ 在 $R$ 中整除 $\\det U$，其中",

    "By multilinearity of the determinant in the rows of $U$,":
        "由行列式关于 $U$ 各行的多重线性性，",

    "If $\\tau : I \\to J$ is not injective, two rows $v_{\\tau(i)}$ and $v_{\\tau(i')}$ coincide, so $\\det(v_{\\tau(i)})_{i \\in I} = 0$. Likewise, if $c_{i, \\tau(i)} = 0$ for some $i \\in I$, that term vanishes. For every remaining map $\\tau$, the image $\\tau(I)$ has cardinality $|I|$, so at least $|I| - |J_{\\mathrm{low}}|$ indices $i \\in I$ satisfy $\\tau(i) \\notin J_{\\mathrm{low}}$, hence $e_1(\\tau(i)) \\ge A_0$ by~(ii). By~(i), each exponent $e(i, \\tau(i)) = e_1(\\tau(i)) - e_0(i)$ is nonnegative, and summing over $i \\in I$ gives":
        "若 $\\tau : I \\to J$ 不是单射，则存在两行 $v_{\\tau(i)}$ 与 $v_{\\tau(i')}$ 相同，故 $\\det(v_{\\tau(i)})_{i \\in I} = 0$。同样，若对某个 $i \\in I$ 有 $c_{i, \\tau(i)} = 0$，该项亦为零。对其余每个映射 $\\tau$，其像集 $\\tau(I)$ 的基数为 $|I|$，因此至少有 $|I| - |J_{\\mathrm{low}}|$ 个指标 $i \\in I$ 满足 $\\tau(i) \\notin J_{\\mathrm{low}}$，从而由~(ii) 知 $e_1(\\tau(i)) \\ge A_0$。由~(i)，每个指数 $e(i, \\tau(i)) = e_1(\\tau(i)) - e_0(i)$ 均非负，对 $i \\in I$ 求和可得",

    "Since the left-hand side is nonnegative, it is at least $\\kappa$, so $b^{\\kappa}$ divides every nonvanishing term in the sum and hence divides $\\det U$.":
        "由于左端非负，它至少等于 $\\kappa$，因此 $b^{\\kappa}$ 整除求和中的每一非零项，从而整除 $\\det U$。",

    "Row decomposition of the rescaled minor": "缩放子式的行分解",

    "Define the base-$b$ exponent of a multi-index $a \\in \\N^m$ by":
        "定义多重指标 $a \\in \\N^m$ 的 $b$ 进制指数为",

    "To clear the denominators of the Taylor polynomials $G_i(t)$, define":
        "为消去泰勒多项式 $G_i(t)$ 的分母，定义",

    "with the empty least common multiple equal to $1$ when $T_i = 1$. Construct the rescaled minor matrix $\\widetilde{\\mathcal{M}}_H$ by multiplying each column $\\sigma = (h, \\alpha)$ of $\\mathcal{M}_H$ by $b^{e(\\alpha)}$ and each row $\\rho = (j, s, \\beta)$ of $\\mathcal{M}_H$ by $D_H b^{-e(\\beta)}$:":
        "当 $T_i = 1$ 时约定空最小公倍数为 $1$。将 $\\mathcal{M}_H$ 的每一列 $\\sigma = (h, \\alpha)$ 乘以 $b^{e(\\alpha)}$、每一行 $\\rho = (j, s, \\beta)$ 乘以 $D_H b^{-e(\\beta)}$，构造缩放子式矩阵 $\\widetilde{\\mathcal{M}}_H$：",

    "Set $\\mathcal{A}_H = \\{a \\in \\N^m : w \\cdot a \\le H\\}$ and define the finite label set":
        "令 $\\mathcal{A}_H = \\{a \\in \\N^m : w \\cdot a \\le H\\}$，并定义有限标签集",

    "For each label $(j', a, \\ell) \\in \\mathcal{J}_H$, define a vector $v_{j', a, \\ell}$ indexed by the selected columns $\\sigma = (h, \\alpha)$ of $\\mathcal{M}_H$ by":
        "对每个标签 $(j', a, \\ell) \\in \\mathcal{J}_H$，定义以 $\\mathcal{M}_H$ 的所选列 $\\sigma = (h, \\alpha)$ 为指标的向量 $v_{j', a, \\ell}$：",

    "with the standard convention $0^0 = 1$ when $j' = 0$ and $\\alpha_i = a_i$. Since every exponent $\\alpha_i - a_i$ in the first branch is nonnegative, each coordinate $v_{j',a,\\ell}(\\sigma)$ is a well-defined element of $\\Z[\\ii]$. Crucially, $v_{j',a,\\ell}$ depends only on $(j', a, \\ell)$ and $\\sigma$, and not on $s$ or $\\beta$.":
        "其中当 $j' = 0$ 且 $\\alpha_i = a_i$ 时采用标准约定 $0^0 = 1$。由于第一分支中每个指数 $\\alpha_i - a_i$ 均非负，每个分量 $v_{j',a,\\ell}(\\sigma)$ 都是 $\\Z[\\ii]$ 中良定义的元素。关键在于，$v_{j',a,\\ell}$ 仅依赖于 $(j', a, \\ell)$ 与 $\\sigma$，而不依赖于 $s$ 或 $\\beta$。",

    "Row decomposition": "行分解",

    "For each row $\\rho = (j, s, \\beta)$ of $\\mathcal{M}_H$ and each label $(j', a, \\ell) \\in \\mathcal{J}_H$, define":
        "对 $\\mathcal{M}_H$ 的每一行 $\\rho = (j, s, \\beta)$ 与每个标签 $(j', a, \\ell) \\in \\mathcal{J}_H$，定义",

    "Then $c_{\\rho;\\, j', a, \\ell} \\in \\Z$ for all $\\rho$ and $(j', a, \\ell) \\in \\mathcal{J}_H$, and the $\\rho$-th row of $\\widetilde{\\mathcal{M}}_H$ satisfies":
        "则对所有 $\\rho$ 与 $(j', a, \\ell) \\in \\mathcal{J}_H$ 均有 $c_{\\rho;\\, j', a, \\ell} \\in \\Z$，且 $\\widetilde{\\mathcal{M}}_H$ 的第 $\\rho$ 行满足",

    "Fix a row $\\rho = (j, s, \\beta)$ and a selected column $\\sigma = (h, \\alpha)$. If $\\beta_i > \\alpha_i$ for some $i$, then both $\\mathcal{M}_H(\\rho, \\sigma) = 0$ (as $u^\\beta$ cannot appear in~\\eqref{eq:matrix-entry}) and every summand in~\\eqref{eq:row-decomp} vanishes (as $a \\ge \\beta$ and $a \\le \\alpha$ cannot hold simultaneously). Assume now that $\\beta \\le \\alpha$.":
        "固定行 $\\rho = (j, s, \\beta)$ 与所选列 $\\sigma = (h, \\alpha)$。若对某个 $i$ 有 $\\beta_i > \\alpha_i$，则 $\\mathcal{M}_H(\\rho, \\sigma) = 0$（因~\\eqref{eq:matrix-entry} 中不出现 $u^\\beta$），且~\\eqref{eq:row-decomp} 中的每个和项亦为零（因 $a \\ge \\beta$ 与 $a \\le \\alpha$ 不能同时成立）。以下设 $\\beta \\le \\alpha$。",

    "By~\\eqref{eq:matrix-entry}, expanding $[u^\\beta] \\prod_{i=1}^m (j r_i + G_i(t) + u_i)^{\\alpha_i}$ as $\\binom{\\alpha}{\\beta}\\prod_{i=1}^m (j r_i + G_i(t))^{\\alpha_i - \\beta_i}$ and multiplying by $D_H b^{e(\\alpha) - e(\\beta)} = D_H \\prod_{i=1}^m q_i^{\\alpha_i - \\beta_i}$ absorbs $q_i$ into each factor via $q_i r_i = 2\\ii p_i$ and yields":
        "由~\\eqref{eq:matrix-entry}，将 $[u^\\beta] \\prod_{i=1}^m (j r_i + G_i(t) + u_i)^{\\alpha_i}$ 展开为 $\\binom{\\alpha}{\\beta}\\prod_{i=1}^m (j r_i + G_i(t))^{\\alpha_i - \\beta_i}$ 并乘以 $D_H b^{e(\\alpha) - e(\\beta)} = D_H \\prod_{i=1}^m q_i^{\\alpha_i - \\beta_i}$，利用 $q_i r_i = 2\\ii p_i$ 将 $q_i$ 吸收进每个因子，得到",

    "Expand each factor $(2\\ii j p_i + q_i G_i(t))^{\\alpha_i - \\beta_i}$ by the binomial theorem, writing the power of $q_i G_i(t)$ as $a_i - \\beta_i$ with $\\beta_i \\le a_i \\le \\alpha_i$, and expand $(1+t)^h = \\sum_{\\ell=0}^h \\binom{h}{\\ell} t^\\ell$. Applying $\\binom{\\alpha}{\\beta}\\binom{\\alpha-\\beta}{a-\\beta} = \\binom{\\alpha}{a}\\binom{a}{\\beta}$ and $\\prod_{i=1}^m q_i^{a_i - \\beta_i} = b^{e(a) - e(\\beta)}$ gives":
        "对每个因子 $(2\\ii j p_i + q_i G_i(t))^{\\alpha_i - \\beta_i}$ 应用二项式定理，将 $q_i G_i(t)$ 的幂次记为 $a_i - \\beta_i$（其中 $\\beta_i \\le a_i \\le \\alpha_i$），并展开 $(1+t)^h = \\sum_{\\ell=0}^h \\binom{h}{\\ell} t^\\ell$。利用 $\\binom{\\alpha}{\\beta}\\binom{\\alpha-\\beta}{a-\\beta} = \\binom{\\alpha}{a}\\binom{a}{\\beta}$ 与 $\\prod_{i=1}^m q_i^{a_i - \\beta_i} = b^{e(a) - e(\\beta)}$，可得",

    "Every selected column satisfies $w_0 h + w \\cdot \\alpha \\le H$, so any $a \\le \\alpha$ satisfies $w \\cdot a \\le H$ ($a \\in \\mathcal{A}_H$), and any $\\ell \\le h$ satisfies $\\ell \\le \\lfloor H/w_0 \\rfloor$. Extending the sum to all $(j', a, \\ell) \\in \\mathcal{J}_H$ adds only zero terms and proves~\\eqref{eq:row-decomp}.":
        "每个所选列都满足 $w_0 h + w \\cdot \\alpha \\le H$，故任意 $a \\le \\alpha$ 都满足 $w \\cdot a \\le H$（即 $a \\in \\mathcal{A}_H$），且任意 $\\ell \\le h$ 都满足 $\\ell \\le \\lfloor H/w_0 \\rfloor$。将求和延拓至全部 $(j', a, \\ell) \\in \\mathcal{J}_H$ 仅增加零项，从而证得~\\eqref{eq:row-decomp}。",

    "Finally, for any $a \\in \\mathcal{A}_H$ with $a \\ge \\beta$, we have $a_i - \\beta_i \\le a_i \\le \\lfloor H/w_i \\rfloor$ for each $1 \\le i \\le m$. Because $\\lcm(1, \\dots, T_i - 1) G_i(t) \\in \\Z[t]$, the polynomial $\\lcm(1, \\dots, T_i - 1)^{\\lfloor H/w_i \\rfloor} G_i(t)^{a_i - \\beta_i}$ has integer coefficients. Multiplying over $1 \\le i \\le m$ shows that $D_H [t^{s-\\ell}] \\prod_{i=1}^m G_i(t)^{a_i - \\beta_i} \\in \\Z$, hence $c_{\\rho;\\, j', a, \\ell} \\in \\Z$.":
        "最后，对任意满足 $a \\ge \\beta$ 的 $a \\in \\mathcal{A}_H$，每个 $1 \\le i \\le m$ 均满足 $a_i - \\beta_i \\le a_i \\le \\lfloor H/w_i \\rfloor$。由于 $\\lcm(1, \\dots, T_i - 1) G_i(t) \\in \\Z[t]$，多项式 $\\lcm(1, \\dots, T_i - 1)^{\\lfloor H/w_i \\rfloor} G_i(t)^{a_i - \\beta_i}$ 具有整系数。对 $1 \\le i \\le m$ 连乘可知 $D_H [t^{s-\\ell}] \\prod_{i=1}^m G_i(t)^{a_i - \\beta_i} \\in \\Z$，因而 $c_{\\rho;\\, j', a, \\ell} \\in \\Z$。",

    "The improved arithmetic lower bound": "改进后的算术下界",

    "Combining Lemmas~\\ref{lem:ring-dvd} and~\\ref{lem:row-decomp} yields an arithmetic lower bound in which the cost $1 - \\bar{w}_H$ from~\\cite{openai2026} is replaced by $1 - A(1-\\eta)$.":
        "将引理~\\ref{lem:ring-dvd} 与引理~\\ref{lem:row-decomp} 结合，可得一个新的算术下界，其中文献~\\cite{openai2026} 中的代价 $1 - \\bar{w}_H$ 被替换为 $1 - A(1-\\eta)$。",

    "Arithmetic lower bound": "算术下界",

    "Let $0 < A < 1$ and $0 < \\eta < 1$, and set $\\Lambda = 4\\log 2$. For any degree $H > 0$ at which $\\mathcal{M}_H$ is defined and satisfies":
        "设 $0 < A < 1$ 且 $0 < \\eta < 1$，令 $\\Lambda = 4\\log 2$。对任意使 $\\mathcal{M}_H$ 有定义且满足",

    "we have": "的次数 $H > 0$，均有",

    "Define the subset of low-weight labels": "定义低权重标签子集为",

    "By definition of $N_A(H)$ and $\\mathcal{J}_H$, we have $|\\mathcal{J}_{\\mathrm{low}}| \\le K(1 + \\lfloor H/w_0 \\rfloor) N_A(H) \\le \\eta M$. Every label $(j', a, \\ell) \\in \\mathcal{J}_H \\setminus \\mathcal{J}_{\\mathrm{low}}$ satisfies $w \\cdot a > AH$. Since $w_i = \\lceil \\log q_i \\rceil < \\log q_i + 1$ and $\\log q_i = n_i \\log b$, we obtain":
        "由 $N_A(H)$ 与 $\\mathcal{J}_H$ 的定义，有 $|\\mathcal{J}_{\\mathrm{low}}| \\le K(1 + \\lfloor H/w_0 \\rfloor) N_A(H) \\le \\eta M$。每个标签 $(j', a, \\ell) \\in \\mathcal{J}_H \\setminus \\mathcal{J}_{\\mathrm{low}}$ 均满足 $w \\cdot a > AH$。由于 $w_i = \\lceil \\log q_i \\rceil < \\log q_i + 1$ 且 $\\log q_i = n_i \\log b$，可得",

    "because $w \\cdot a \\le H$. Putting $A_0 = \\max\\bigl\\{0,\\, \\lceil (A H - H/w_*)/\\log b \\rceil\\bigr\\} \\in \\N$, every $(j', a, \\ell) \\in \\mathcal{J}_H \\setminus \\mathcal{J}_{\\mathrm{low}}$ satisfies $e(a) \\ge A_0$, because $e(a) \\in \\N$ and $e(a) > (A H - H/w_*)/\\log b$.":
        "此处用到了 $w \\cdot a \\le H$。令 $A_0 = \\max\\bigl\\{0,\\, \\lceil (A H - H/w_*)/\\log b \\rceil\\bigr\\} \\in \\N$，因 $e(a) \\in \\N$ 且 $e(a) > (A H - H/w_*)/\\log b$，故每个 $(j', a, \\ell) \\in \\mathcal{J}_H \\setminus \\mathcal{J}_{\\mathrm{low}}$ 均满足 $e(a) \\ge A_0$。",

    "Apply Lemma~\\ref{lem:ring-dvd} in $R = \\Z[\\ii]$ to $U = \\widetilde{\\mathcal{M}}_H$ via Lemma~\\ref{lem:row-decomp}, with $e_0(\\rho) = e(\\beta_\\rho)$, $e_1(j', a, \\ell) = e(a)$, and $e(\\rho; j', a, \\ell) = \\max\\{0, e(a) - e(\\beta_\\rho)\\}$. Whenever $c_{\\rho;\\, j', a, \\ell} \\ne 0$, we have $a \\ge \\beta_\\rho$, so $e(a) - e(\\beta_\\rho) \\ge 0$ and condition~(i) holds. Thus $b^{\\kappa}$ divides $\\det \\widetilde{\\mathcal{M}}_H$ in $\\Z[\\ii]$, where":
        "借助引理~\\ref{lem:row-decomp}，在 $R = \\Z[\\ii]$ 中对 $U = \\widetilde{\\mathcal{M}}_H$ 应用引理~\\ref{lem:ring-dvd}，取 $e_0(\\rho) = e(\\beta_\\rho)$、$e_1(j', a, \\ell) = e(a)$ 与 $e(\\rho; j', a, \\ell) = \\max\\{0, e(a) - e(\\beta_\\rho)\\}$。每当 $c_{\\rho;\\, j', a, \\ell} \\ne 0$ 时必有 $a \\ge \\beta_\\rho$，从而 $e(a) - e(\\beta_\\rho) \\ge 0$，条件~(i) 成立。由此可知 $b^{\\kappa}$ 在 $\\Z[\\ii]$ 中整除 $\\det \\widetilde{\\mathcal{M}}_H$，其中",

    "Since $\\mathcal{M}_H$ is nonsingular and $D_H, b > 0$, we have $\\det \\widetilde{\\mathcal{M}}_H \\ne 0$. Every nonzero Gaussian integer has modulus at least $1$, so $|\\det \\widetilde{\\mathcal{M}}_H| \\ge b^{\\kappa}$, and therefore":
        "因为 $\\mathcal{M}_H$ 非奇异且 $D_H, b > 0$，所以 $\\det \\widetilde{\\mathcal{M}}_H \\ne 0$。每个非零高斯整数的模长至少为 $1$，故 $|\\det \\widetilde{\\mathcal{M}}_H| \\ge b^{\\kappa}$，于是",

    "On the other hand, undoing the row and column rescalings gives":
        "另一方面，还原行与列的缩放因子可得",

    "The row terms $\\sum_\\rho e(\\beta_\\rho)\\log b$ cancel identically. For each of the $M$ selected columns $\\sigma = (h_\\sigma, \\alpha_\\sigma)$, we have $e(\\alpha_\\sigma)\\log b = \\sum_{i=1}^m \\alpha_{\\sigma,i} \\log q_i \\le w \\cdot \\alpha_\\sigma \\le H$, so $\\sum_\\sigma e(\\alpha_\\sigma)\\log b \\le MH$. Moreover, $M - |\\mathcal{J}_{\\mathrm{low}}| \\ge (1-\\eta)M$, $A_0 \\ge 0$, and $A_0 \\log b \\ge A H - H/w_*$, whence":
        "行指标项 $\\sum_\\rho e(\\beta_\\rho)\\log b$ 精确抵消。对 $M$ 个所选列 $\\sigma = (h_\\sigma, \\alpha_\\sigma)$ 中的每一列，均有 $e(\\alpha_\\sigma)\\log b = \\sum_{i=1}^m \\alpha_{\\sigma,i} \\log q_i \\le w \\cdot \\alpha_\\sigma \\le H$，因此 $\\sum_\\sigma e(\\alpha_\\sigma)\\log b \\le MH$。又由 $M - |\\mathcal{J}_{\\mathrm{low}}| \\ge (1-\\eta)M$、$A_0 \\ge 0$ 与 $A_0 \\log b \\ge A H - H/w_*$，可得",

    "Combining these estimates yields": "综合以上估计即得",

    "To bound $\\log D_H$, recall the elementary estimate $\\log \\lcm(1,\\dots,N) \\le \\Lambda N$ for every integer $N \\ge 0$. For $N = 0$, $\\lcm(\\varnothing) = 1$ gives $0 \\le 0$. For $N \\ge 1$ and any $\\ell \\ge 1$, the $p$-adic valuation of $\\lcm(1,\\dots,2\\ell)/\\lcm(1,\\dots,\\ell)$ equals $1$ if a power $p^k$ lies in $(\\ell, 2\\ell]$ (at most one power of $p$ can lie in $(\\ell, 2\\ell]$ since $p \\ge 2$) and $0$ otherwise. Whenever $p^k \\in (\\ell, 2\\ell]$, the $k$-th term of Legendre's formula $v_p\\bigl(\\binom{2\\ell}{\\ell}\\bigr) = \\sum_{r \\ge 1} \\bigl(\\lfloor 2\\ell/p^r \\rfloor - 2\\lfloor \\ell/p^r \\rfloor\\bigr)$ equals $1 - 0 = 1$ and all other terms are nonnegative, so $\\lcm(1,\\dots,2\\ell)/\\lcm(1,\\dots,\\ell)$ divides $\\binom{2\\ell}{\\ell} \\le 4^\\ell$. Multiplying over $\\ell = 1, 2, 4, \\dots, 2^r$ with $2^r < N \\le 2^{r+1}$ gives":
        "为估计 $\\log D_H$，回忆初等界：对一切整数 $N \\ge 0$ 有 $\\log \\lcm(1,\\dots,N) \\le \\Lambda N$。当 $N = 0$ 时，$\\lcm(\\varnothing) = 1$ 给出 $0 \\le 0$。当 $N \\ge 1$ 且 $\\ell \\ge 1$ 时，$\\lcm(1,\\dots,2\\ell)/\\lcm(1,\\dots,\\ell)$ 的 $p$-adic 赋值在存在幂次 $p^k \\in (\\ell, 2\\ell]$ 时为 $1$（因 $p \\ge 2$，区间 $(\\ell, 2\\ell]$ 中至多含有一个 $p$ 的幂次），否则为 $0$。一旦 $p^k \\in (\\ell, 2\\ell]$，勒让德公式 $v_p\\bigl(\\binom{2\\ell}{\\ell}\\bigr) = \\sum_{r \\ge 1} \\bigl(\\lfloor 2\\ell/p^r \\rfloor - 2\\lfloor \\ell/p^r \\rfloor\\bigr)$ 的第 $k$ 项等于 $1 - 0 = 1$ 且其余各项非负，因此 $\\lcm(1,\\dots,2\\ell)/\\lcm(1,\\dots,\\ell)$ 整除 $\\binom{2\\ell}{\\ell} \\le 4^\\ell$。对满足 $2^r < N \\le 2^{r+1}$ 的 $\\ell = 1, 2, 4, \\dots, 2^r$ 连乘，有",

    "so $\\log \\lcm(1,\\dots,N) \\le (4\\log 2) N = \\Lambda N$. Applying this to $T_i - 1$ and noting that $T_i = \\lceil F w_i / v_0 \\rceil$ satisfies $T_i - 1 < F w_i / v_0$ strictly for every $i$ (so $\\log \\lcm(1,\\dots,T_i-1) < \\Lambda F w_i / v_0$, including when $T_i = 1$), we obtain":
        "于是 $\\log \\lcm(1,\\dots,N) \\le (4\\log 2) N = \\Lambda N$。将其应用于 $T_i - 1$，并注意对每个 $i$ 均有严格不等式 $T_i - 1 < F w_i / v_0$（其中 $T_i = \\lceil F w_i / v_0 \\rceil$，从而 $\\log \\lcm(1,\\dots,T_i-1) < \\Lambda F w_i / v_0$ 对 $T_i = 1$ 亦成立），便得",

    "Substituting this bound into~\\eqref{eq:arith-mid} proves~\\eqref{eq:arith-bound}.":
        "将该界代入~\\eqref{eq:arith-mid} 即证得~\\eqref{eq:arith-bound}。",

    "Choice of parameters and proof of Theorem~\\ref{thm:main}":
        "参数选取与定理~\\ref{thm:main} 的证明",

    "We now choose the parameters in strict order (Table~\\ref{tab:params}) so that the arithmetic lower bound of Proposition~\\ref{prop:arith} and the analytic upper bound of Proposition~\\ref{prop:analytic} become incompatible for every $\\nu > 1$.":
        "我们现在按严格顺序选取参数（见表~\\ref{tab:params}），使命题~\\ref{prop:arith} 的算术下界与命题~\\ref{prop:analytic} 的解析上界对每一个 $\\nu > 1$ 都互相矛盾。",

    "For every real $\\nu > 1$, there exist positive rational numbers $\\theta, A, B, C, \\eta$ with $\\theta, A, B, \\eta \\in (0, 1)$ and $C > 1$ such that":
        "对任意实数 $\\nu > 1$，存在正有理数 $\\theta, A, B, C, \\eta$，满足 $\\theta, A, B, \\eta \\in (0, 1)$ 与 $C > 1$，使得",

    "and": "且",

    "Choose a rational number $\\lambda$ strictly between $1/2$ and $\\nu/(\\nu+1)$, which is nonempty because $\\nu > 1$. For a sufficiently small positive rational $\\delta$, put $\\theta = 1 - \\delta$ and $A = 1 - \\lambda\\delta$. Then $0 < \\theta < A < 1$, and":
        "在开区间 $(1/2,\\, \\nu/(\\nu+1))$ 中任取一个有理数 $\\lambda$（因 $\\nu > 1$，该区间非空）。对充分小的正有理数 $\\delta$，令 $\\theta = 1 - \\delta$ 与 $A = 1 - \\lambda\\delta$。则 $0 < \\theta < A < 1$，且",

    "for $\\delta > 0$ sufficiently small. Since $A^2 < \\theta < A$, the interval $(A/\\theta, 1/A)$ is nonempty and satisfies $A/\\theta > 1$. Choose any rational $C \\in (A/\\theta, 1/A)$. Then $C\\theta < \\theta/A < 1$ and $A < \\min\\{1/C, C\\theta\\}$ because $CA < 1$ and $A < C\\theta$. Choose any rational $B \\in (A, \\min\\{1/C, C\\theta\\})$, verifying~\\eqref{eq:param-conds}. Finally, the strict inequality $\\nu(A - \\theta) - (1-A) > 0$ persists for a sufficiently small rational $\\eta \\in (0, 1)$, proving~\\eqref{eq:gap-pos}.":
        "当 $\\delta > 0$ 充分小时均严格大于零。由于 $A^2 < \\theta < A$，区间 $(A/\\theta, 1/A)$ 非空且满足 $A/\\theta > 1$。任取有理数 $C \\in (A/\\theta, 1/A)$，则 $C\\theta < \\theta/A < 1$，且因 $CA < 1$ 与 $A < C\\theta$ 而有 $A < \\min\\{1/C, C\\theta\\}$。再任取有理数 $B \\in (A, \\min\\{1/C, C\\theta\\})$，即验证了~\\eqref{eq:param-conds}。最后，严格不等式 $\\nu(A - \\theta) - (1-A) > 0$ 对充分小的正有理数 $\\eta \\in (0, 1)$ 依然成立，证得~\\eqref{eq:gap-pos}。",

    "Strict dependency order of parameter choices in the proof of Theorem~\\ref{thm:main}.":
        "定理~\\ref{thm:main} 证明中参数选取的严格依赖顺序。",

    "Stage": "阶段",
    "Parameters chosen": "所选参数",
    "Dependencies and governing constraints": "依赖关系与控制约束",
    "1": "1",
    "$\\theta, A, B, C, \\eta \\in \\Q$": "$\\theta, A, B, C, \\eta \\in \\Q$",
    "Depends only on $\\nu$, satisfying~\\eqref{eq:param-conds} and gap $g > 0$ in~\\eqref{eq:gap-pos}":
        "仅依赖于 $\\nu$，满足~\\eqref{eq:param-conds} 以及~\\eqref{eq:gap-pos} 中的间隙 $g > 0$",
    "2": "2",
    "$F > 2/\\theta$": "$F > 2/\\theta$",
    "Depends on $\\nu, \\theta, g$, making $\\nu/F < \\varepsilon_0/3$":
        "依赖于 $\\nu, \\theta, g$，使 $\\nu/F < \\varepsilon_0/3$",
    "3": "3",
    "$m, K, w_0, v_0$": "$m, K, w_0, v_0$",
    "Ensures $cL > 2$, $2(m+1)KA^m < \\eta/2$, and $v_0, w_0$ budget $< \\varepsilon_0/3$":
        "保证 $cL > 2$、$2(m+1)KA^m < \\eta/2$ 以及 $v_0, w_0$ 误差项 $< \\varepsilon_0/3$",
    "4": "4",
    "$(p_i, q_i)_{i=1}^m$, $w_i$": "$(p_i, q_i)_{i=1}^m$, $w_i$",
    "Meets Theorem~\\ref{thm:interp} thresholds and $w_*$ budget $< \\varepsilon_0/3$":
        "满足定理~\\ref{thm:interp} 阈值并使 $w_*$ 误差项 $< \\varepsilon_0/3$",
    "5": "5",
    "$H \\to \\infty$": "$H \\to \\infty$",
    "Full-row minor $\\Delta_H \\ne 0$ exists and remainder $o(1) \\to 0$":
        "满行秩子式 $\\Delta_H \\ne 0$ 存在且余项 $o(1) \\to 0$",

    "Proof of Theorem~\\ref{thm:main}": "定理~\\ref{thm:main} 的证明",

    "Taking $p = \\lfloor b^n\\pi \\rfloor$ gives $0 \\le b^n\\pi - p < 1$, hence $|\\pi - p/b^n| \\le b^{-n}$ for all $n \\in \\N$ and $\\mu_b(\\pi) \\ge 1$. Suppose towards a contradiction that $\\mu_b(\\pi) > 1$. Then there exist a real number $\\nu > 1$ and infinitely many pairs $(p, q)$ with $q = b^n$ satisfying~\\eqref{eq:assumed-approx}.":
        "取 $p = \\lfloor b^n\\pi \\rfloor$ 可得 $0 \\le b^n\\pi - p < 1$，从而对一切 $n \\in \\N$ 均有 $|\\pi - p/b^n| \\le b^{-n}$，故 $\\mu_b(\\pi) \\ge 1$。反设 $\\mu_b(\\pi) > 1$，则存在实数 $\\nu > 1$ 以及无穷多组满足 $q = b^n$ 与~\\eqref{eq:assumed-approx} 的数对 $(p, q)$。",

    "Let $\\theta, A, B, C, \\eta$ be the parameters given by Lemma~\\ref{lem:params}, and set $\\varepsilon_0 = \\min\\{g/2, 1/2\\} > 0$. Recall $c = (\\log 2)/4$ and $\\Lambda = 4\\log 2$. We fix the remaining data in five stages as summarized in Table~\\ref{tab:params}:":
        "设 $\\theta, A, B, C, \\eta$ 为引理~\\ref{lem:params} 所给出的参数，并令 $\\varepsilon_0 = \\min\\{g/2, 1/2\\} > 0$。回忆 $c = (\\log 2)/4$ 与 $\\Lambda = 4\\log 2$。我们按表~\\ref{tab:params} 概括的顺序分阶段固定其余参数：",

    "Choose $F > 2/\\theta$ sufficiently large that $\\nu/F < \\varepsilon_0/3$.":
        "选取充分大的 $F > 2/\\theta$，使得 $\\nu/F < \\varepsilon_0/3$。",

    "For each candidate dimension $m \\ge 1$, put":
        "对每个候选维数 $m \\ge 1$，令",

    "Since $C > 1$, we have $K \\ge 1$ once $m$ is large enough. Since $C\\theta < 1$ and $K \\le C^m$, we have $K\\theta^m < 1$ and $K w_0 \\theta^m / v_0 = 1/2 < 1$, so~\\eqref{eq:vol-hyp} holds. At fixed $m$, Lemma~\\ref{lem:simplex} evaluates the $H \\to \\infty$ limits of the collision ratio in~\\eqref{eq:analytic-bound} and the low-weight label ratio in~\\eqref{eq:label-cap}:":
        "由于 $C > 1$，当 $m$ 充分大时有 $K \\ge 1$。又因 $C\\theta < 1$ 且 $K \\le C^m$，有 $K\\theta^m < 1$ 与 $K w_0 \\theta^m / v_0 = 1/2 < 1$，故~\\eqref{eq:vol-hyp} 成立。固定 $m$，引理~\\ref{lem:simplex} 给出~\\eqref{eq:analytic-bound} 中的碰撞比与~\\eqref{eq:label-cap} 中的低权标签比在 $H \\to \\infty$ 时的极限：",

    "As $m \\to \\infty$, since $B > A$ and $CA < 1$ by~\\eqref{eq:param-conds}, we have $L \\to \\infty$ and $2(m+1)K A^m \\le 2(m+1)(CA)^m \\to 0$. Moreover, $K/w_0 \\le (CB)^m \\to 0$ (since $CB < 1$) and $v_0 = 2K(\\theta/B)^m \\sim 2(C\\theta/B)^m \\to \\infty$ (since $B < C\\theta$), so $(\\Lambda Fm + 2\\log 2)/v_0 \\to 0$ as well. Fix an integer $m \\ge 1$ sufficiently large that $K \\ge 1$,":
        "当 $m \\to \\infty$ 时，由~\\eqref{eq:param-conds} 知 $B > A$ 且 $CA < 1$，故 $L \\to \\infty$ 且 $2(m+1)K A^m \\le 2(m+1)(CA)^m \\to 0$。此外，$K/w_0 \\le (CB)^m \\to 0$（因 $CB < 1$）且 $v_0 = 2K(\\theta/B)^m \\sim 2(C\\theta/B)^m \\to \\infty$（因 $B < C\\theta$），从而 $(\\Lambda Fm + 2\\log 2)/v_0 \\to 0$。固定充分大的整数 $m \\ge 1$，使得 $K \\ge 1$ 且",

    "With $m, K, w_0, v_0, \\theta, F$ now fixed, the total error budget from Propositions~\\ref{prop:analytic} and~\\ref{prop:arith} is":
        "在 $m, K, w_0, v_0, \\theta, F$ 固定后，来自命题~\\ref{prop:analytic} 与命题~\\ref{prop:arith} 的总误差预算为",

    "Because~\\eqref{eq:assumed-approx} holds for arbitrarily large powers $q = b^n$, we can choose $m$ pairs $(p_i, q_i)$ with $q_i = b^{n_i} \\ge 2$ and $p_i \\ne 0$ successively so that $w_i = \\lceil \\log q_i \\rceil$ satisfy all successive thresholds of Theorem~\\ref{thm:interp}, and simultaneously $w_* = \\min_{1 \\le i \\le m} w_i$ is large enough that":
        "由于~\\eqref{eq:assumed-approx} 对任意大的幂 $q = b^n$ 均成立，我们可依次选取 $m$ 组满足 $q_i = b^{n_i} \\ge 2$ 与 $p_i \\ne 0$ 的数对 $(p_i, q_i)$，使 $w_i = \\lceil \\log q_i \\rceil$ 满足定理~\\ref{thm:interp} 的全部逐次阈值，同时使 $w_* = \\min_{1 \\le i \\le m} w_i$ 充分大，以保证",

    "Adding the three bounds gives $E_{\\mathrm{an}} + E_{\\mathrm{ar}} < \\varepsilon_0$.":
        "将三部分上界相加即得 $E_{\\mathrm{an}} + E_{\\mathrm{ar}} < \\varepsilon_0$。",

    "Now let $H \\to \\infty$ through the unbounded sequence of degrees supplied by Theorem~\\ref{thm:interp} for which the modified map~\\eqref{eq:interp-map} is surjective and the full-row minor $\\Delta_H \\ne 0$ exists. For all sufficiently large $H$, the label-count ratio in~\\eqref{eq:label-cap} is below $\\eta$ (since its limit is $2(m+1)KA^m < \\eta/2$), so Proposition~\\ref{prop:arith} gives":
        "现在让 $H \\to \\infty$ 沿着定理~\\ref{thm:interp} 所提供的无穷递增次数列趋于无穷（在这些 $H$ 处，修改后的映射~\\eqref{eq:interp-map} 为满射，且存在满行秩子式 $\\Delta_H \\ne 0$）。对所有充分大的 $H$，~\\eqref{eq:label-cap} 中的标签计数比小于 $\\eta$（因其极限为 $2(m+1)KA^m < \\eta/2$），于是命题~\\ref{prop:arith} 给出",

    "Comparing this with~\\eqref{eq:analytic-bound} from Proposition~\\ref{prop:analytic}, at least one of two inequalities must hold for arbitrarily large $H$:":
        "将其与命题~\\ref{prop:analytic} 中的~\\eqref{eq:analytic-bound} 比较，对任意大的 $H$，以下两个不等式至少有一个成立：",

    "If the first term in the maximum in~\\eqref{eq:analytic-bound} dominates, then":
        "若~\\eqref{eq:analytic-bound} 右侧最大值中的第一项占优，则",

    "contradicting $c(\\eta^2 M)/(H N_A(H)) \\to cL > 2$.":
        "这与 $c(\\eta^2 M)/(H N_A(H)) \\to cL > 2$ 矛盾。",

    "If the second term in the maximum dominates, then":
        "若最大值中的第二项占优，则",

    "whereas $\\bar{w}_H \\le \\theta$ by Lemma~\\ref{lem:simplex} forces the left-hand side to be at least $\\nu(A(1-\\eta) - \\theta) - (1 - A(1-\\eta)) = g > 0$, again a contradiction.":
        "然而由引理~\\ref{lem:simplex} 知 $\\bar{w}_H \\le \\theta$，这迫使左端至少为 $\\nu(A(1-\\eta) - \\theta) - (1 - A(1-\\eta)) = g > 0$，同样导致矛盾。",

    "Both alternatives fail for large $H$. Thus~\\eqref{eq:assumed-approx} has only finitely many solutions for every $\\nu > 1$, so $\\mu_b(\\pi) = 1$.":
        "当 $H$ 充分大时两种情形均不成立。因此对每个 $\\nu > 1$，~\\eqref{eq:assumed-approx} 至多只有有限组解，从而 $\\mu_b(\\pi) = 1$。",

    "Smooth denominators, continued fractions, and base-\\texorpdfstring{$b$}{b} digits":
        "光滑分母、连分数与 $b$ 进制数字",

    "In this section we deduce Theorem~\\ref{thm:smooth} and Corollaries~\\ref{cor:convergents} and~\\ref{cor:digits} from Theorem~\\ref{thm:main}.":
        "本节从定理~\\ref{thm:main} 推导出定理~\\ref{thm:smooth} 以及推论~\\ref{cor:convergents} 和~\\ref{cor:digits}。",

    "Covering smooth integers by bounded bases": "用有界底数覆盖光滑整数",

    "Let $S$ be a nonempty finite set of primes, put $P_S = \\prod_{r \\in S} r$, and let $J \\ge 1$ be an integer. For any integer $q = \\prod_{r \\in S} r^{e_r}$ with $e_r \\ge 0$, set $|e| = \\sum_{r \\in S} e_r$ and $k = \\lfloor |e|/J \\rfloor + 1$. Then there exists an integer $\\tilde{b}$ satisfying $1 \\le \\tilde{b} \\le P_S^J$, $q \\mid \\tilde{b}^k$, and $q \\le \\tilde{b}^k \\le q P_S^k$.":
        "设 $S$ 为非空有限素数集，记 $P_S = \\prod_{r \\in S} r$，并设 $J \\ge 1$ 为整数。对任意形如 $q = \\prod_{r \\in S} r^{e_r}$（$e_r \\ge 0$）的整数，令 $|e| = \\sum_{r \\in S} e_r$ 及 $k = \\lfloor |e|/J \\rfloor + 1$。则存在整数 $\\tilde{b}$ 满足 $1 \\le \\tilde{b} \\le P_S^J$、$q \\mid \\tilde{b}^k$ 以及 $q \\le \\tilde{b}^k \\le q P_S^k$。",

    "Define $\\tilde{b} = \\prod_{r \\in S} r^{\\lfloor e_r/k \\rfloor + 1}$. Because $e_r \\le |e| < J k$, we have $\\lfloor e_r/k \\rfloor + 1 \\le J$ for every $r \\in S$, and hence $1 \\le \\tilde{b} \\le P_S^J$. Moreover,":
        "定义 $\\tilde{b} = \\prod_{r \\in S} r^{\\lfloor e_r/k \\rfloor + 1}$。由于 $e_r \\le |e| < J k$，对每个 $r \\in S$ 均有 $\\lfloor e_r/k \\rfloor + 1 \\le J$，从而 $1 \\le \\tilde{b} \\le P_S^J$。此外，",

    "for every $r \\in S$, which gives $q \\mid \\tilde{b}^k$ and $q \\le \\tilde{b}^k \\le q P_S^k$.":
        "对每个 $r \\in S$ 成立，由此即得 $q \\mid \\tilde{b}^k$ 且 $q \\le \\tilde{b}^k \\le q P_S^k$。",

    "Proof of Theorem~\\ref{thm:smooth}": "定理~\\ref{thm:smooth} 的证明",

    "If $S = \\varnothing$, the only integer with all prime factors in $S$ is $q = 1$, so the statement holds vacuously for $q_0 = 2$. Assume $S \\ne \\varnothing$ and put $P_S = \\prod_{r \\in S} r \\ge 2$. Given $\\varepsilon > 0$, set $\\nu = 1 + \\varepsilon/2$ and choose $\\delta > 0$ small enough that $\\nu(1 + \\delta) < 1 + \\varepsilon$. Fix an integer $J \\ge 1$ such that":
        "若 $S = \\varnothing$，则全部素因子落在 $S$ 中的整数仅有 $q = 1$，取 $q_0 = 2$ 时结论平凡成立。下设 $S \\ne \\varnothing$，令 $P_S = \\prod_{r \\in S} r \\ge 2$。给定 $\\varepsilon > 0$，令 $\\nu = 1 + \\varepsilon/2$ 并选取充分小的 $\\delta > 0$ 使 $\\nu(1 + \\delta) < 1 + \\varepsilon$。固定整数 $J \\ge 1$ 使得",

    "Because Theorem~\\ref{thm:main} holds for each of the finitely many integer bases $2 \\le \\tilde{b} \\le P_S^J$, there exists a uniform threshold $k_0$ such that $|\\pi - m/\\tilde{b}^k| > (\\tilde{b}^k)^{-\\nu}$ for all $k \\ge k_0$, all $2 \\le \\tilde{b} \\le P_S^J$, and all $m \\in \\Z$.":
        "由于定理~\\ref{thm:main} 对有限个整数底数 $2 \\le \\tilde{b} \\le P_S^J$ 逐一成立，存在一致阈值 $k_0$，使得对所有 $k \\ge k_0$、所有 $2 \\le \\tilde{b} \\le P_S^J$ 以及所有 $m \\in \\Z$ 均有 $|\\pi - m/\\tilde{b}^k| > (\\tilde{b}^k)^{-\\nu}$。",

    "Now let $q = \\prod_{r \\in S} r^{e_r} \\ge 2$ have all prime factors in $S$, and let $|e| = \\sum_{r \\in S} e_r$ and $k = \\lfloor |e|/J \\rfloor + 1$ be as in Lemma~\\ref{lem:covering}, yielding $\\tilde{b}$ with $1 \\le \\tilde{b} \\le P_S^J$, $q \\mid \\tilde{b}^k$, and $q \\le \\tilde{b}^k \\le q P_S^k$. Since $q \\ge 2$, we necessarily have $\\tilde{b} \\ge 2$. Furthermore, $\\tilde{b}^k \\ge q$ implies $k \\ge (\\log q)/(J \\log P_S)$, so $k \\ge k_0$ for all sufficiently large $q$. Since every prime in $S$ is at least $2$, we have $2^{|e|} \\le q$, hence $|e| \\le (\\log q)/\\log 2$ and":
        "现设 $q = \\prod_{r \\in S} r^{e_r} \\ge 2$ 的素因子全部属于 $S$，并如引理~\\ref{lem:covering} 取 $|e| = \\sum_{r \\in S} e_r$ 与 $k = \\lfloor |e|/J \\rfloor + 1$，从而得到满足 $1 \\le \\tilde{b} \\le P_S^J$、$q \\mid \\tilde{b}^k$ 与 $q \\le \\tilde{b}^k \\le q P_S^k$ 的整数 $\\tilde{b}$。因 $q \\ge 2$，必有 $\\tilde{b} \\ge 2$。进而 $\\tilde{b}^k \\ge q$ 蕴含 $k \\ge (\\log q)/(J \\log P_S)$，故对所有充分大的 $q$ 都有 $k \\ge k_0$。由于 $S$ 中每个素数至少为 $2$，有 $2^{|e|} \\le q$，从而 $|e| \\le (\\log q)/\\log 2$ 且",

    "Using $\\tilde{b}^k \\le q P_S^k$, we deduce that for all sufficiently large $q$,":
        "利用 $\\tilde{b}^k \\le q P_S^k$，推得对所有充分大的 $q$ 有",

    "that is, $\\tilde{b}^k \\le q^{1+\\delta}$. Writing $p/q = (p \\tilde{b}^k / q) / \\tilde{b}^k$ with integer numerator $p \\tilde{b}^k / q$, Theorem~\\ref{thm:main} gives":
        "即 $\\tilde{b}^k \\le q^{1+\\delta}$。将 $p/q$ 写作 $(p \\tilde{b}^k / q) / \\tilde{b}^k$（其中分子 $p \\tilde{b}^k / q$ 为整数），定理~\\ref{thm:main} 给出",

    "for all $p \\in \\Z$ and all sufficiently large $S$-smooth integers $q$.":
        "对所有 $p \\in \\Z$ 以及所有充分大的 $S$-光滑整数 $q$ 成立。",

    "Prime factors of denominators and base-\\texorpdfstring{$b$}{b} digits":
        "分母的素因子与 $b$ 进制数字",

    "Proof of Corollary~\\ref{cor:convergents}": "推论~\\ref{cor:convergents} 的证明",

    "Suppose for contradiction that there exists a bound $P_0$ such that $P(q_k) \\le P_0$ along an infinite subsequence of indices $k$. Letting $S$ be the finite set of all primes at most $P_0$, every $q_k$ in this subsequence has all its prime factors in $S$. Since $q_k \\to \\infty$, applying Theorem~\\ref{thm:smooth} with $\\varepsilon = \\delta/2$ gives $|\\pi - p_k/q_k| > q_k^{-1-\\delta/2} > q_k^{-1-\\delta}$ for sufficiently large $q_k$ in the subsequence, contradicting the hypothesis.":
        "反设存在上界 $P_0$，使得沿某个无穷指标子列有 $P(q_k) \\le P_0$。记 $S$ 为所有不超过 $P_0$ 的素数构成的有限集，则该子列中的每个 $q_k$ 的素因子都属于 $S$。由于 $q_k \\to \\infty$，取 $\\varepsilon = \\delta/2$ 应用定理~\\ref{thm:smooth} 可知，对该子列中充分大的 $q_k$ 均有 $|\\pi - p_k/q_k| > q_k^{-1-\\delta/2} > q_k^{-1-\\delta}$，与假设矛盾。",

    "For the simple continued-fraction convergents $p_k/q_k$ of $\\pi$, it is classical~\\cite{khinchin1964} that $q_k \\to \\infty$ and $|\\pi - p_k/q_k| < 1/(q_k q_{k+1}) < q_k^{-2}$ for all $k \\ge 1$, so the first part applies with $\\delta = 1$.":
        "对于 $\\pi$ 的简单连分数渐近分数 $p_k/q_k$，经典结论~\\cite{khinchin1964} 给出 $q_k \\to \\infty$ 且对一切 $k \\ge 1$ 有 $|\\pi - p_k/q_k| < 1/(q_k q_{k+1}) < q_k^{-2}$，故取 $\\delta = 1$ 应用前半部分结论即可。",

    "Proof of Corollary~\\ref{cor:digits}": "推论~\\ref{cor:digits} 的证明",

    "Write $\\pi = d_0 + \\sum_{k=1}^{\\infty} d_k b^{-k}$ with $d_0 = \\lfloor \\pi \\rfloor$ and $d_k \\in \\{0, 1, \\dots, b-1\\}$. To prove~(a), suppose that for some integers $m > n \\ge 1$ and some digit $d \\in \\{0, \\dots, b-1\\}$, we have $d_{n+1} = d_{n+2} = \\dots = d_m = d$. Put":
        "将 $\\pi$ 写作 $\\pi = d_0 + \\sum_{k=1}^{\\infty} d_k b^{-k}$，其中 $d_0 = \\lfloor \\pi \\rfloor$ 且 $d_k \\in \\{0, 1, \\dots, b-1\\}$。为证明~(a)，设存在整数 $m > n \\ge 1$ 与某个数字 $d \\in \\{0, \\dots, b-1\\}$ 使得 $d_{n+1} = d_{n+2} = \\dots = d_m = d$。令",

    "Then $p/\\bigl((b-1)b^n\\bigr) = d_0 + \\sum_{k=1}^n d_k b^{-k} + \\sum_{k=n+1}^{\\infty} d\\, b^{-k}$, and therefore":
        "则 $p/\\bigl((b-1)b^n\\bigr) = d_0 + \\sum_{k=1}^n d_k b^{-k} + \\sum_{k=n+1}^{\\infty} d\\, b^{-k}$，因而",

    "Every denominator $(b-1)b^n$ has all its prime factors in the fixed finite set $S$ of prime divisors of $b(b-1)$. Applying Theorem~\\ref{thm:smooth} to $S$ with $\\varepsilon/4$ shows that for all sufficiently large $n$,":
        "每个分母 $(b-1)b^n$ 的素因子都落在由 $b(b-1)$ 的素因子构成的固定有限集 $S$ 内。对 $S$ 与 $\\varepsilon/4$ 应用定理~\\ref{thm:smooth} 可知，对所有充分大的 $n$，",

    "where the second inequality holds once $b^{\\varepsilon n / 4} \\ge (b-1)^{1+\\varepsilon/4}$. Comparing the upper and lower bounds yields $b^{-m} > b^{-(1+\\varepsilon/2)n}$, so $m < (1+\\varepsilon/2)n$. On the other hand, once $n > 2/\\varepsilon$, we have":
        "其中第二个不等式在 $b^{\\varepsilon n / 4} \\ge (b-1)^{1+\\varepsilon/4}$ 时成立。比较上下界可得 $b^{-m} > b^{-(1+\\varepsilon/2)n}$，故 $m < (1+\\varepsilon/2)n$。另一方面，一旦 $n > 2/\\varepsilon$，便有",

    "so $d_{n+1}, \\dots, d_{\\lfloor(1+\\varepsilon)n\\rfloor}$ cannot all be equal for large $n$, proving~(a).":
        "因此对充分大的 $n$，$d_{n+1}, \\dots, d_{\\lfloor(1+\\varepsilon)n\\rfloor}$ 不可能全部相等，这就证明了~(a)。",

    "For~(b), because $\\pi$ is irrational, its base-$b$ expansion is not eventually periodic, so the sequence $1 \\le m_1 < m_2 < \\dots$ of indices $m$ where $d_m \\ne d_{m+1}$ is infinite. Between two consecutive change indices $m_j$ and $m_{j+1}$, the digits $d_{m_j + 1}, d_{m_j + 2}, \\dots, d_{m_{j+1}}$ are all equal. Fix any $\\varepsilon > 0$. By part~(a), for all sufficiently large $j$ we must have $m_{j+1} < (1+\\varepsilon) m_j$. It follows that":
        "对于~(b)，由于 $\\pi$ 为无理数，其 $b$ 进制展开不是最终周期的，故满足 $d_m \\ne d_{m+1}$ 的指标列 $1 \\le m_1 < m_2 < \\dots$ 为无穷序列。在两个相邻的变化指标 $m_j$ 与 $m_{j+1}$ 之间，数字 $d_{m_j + 1}, d_{m_j + 2}, \\dots, d_{m_{j+1}}$ 全部相等。任取 $\\varepsilon > 0$，由~(a) 知对所有充分大的 $j$ 必有 $m_{j+1} < (1+\\varepsilon) m_j$，由此可得",

    "and letting $\\varepsilon \\to 0$ gives $(\\log m_j)/j \\to 0$ as $j \\to \\infty$. For any $N \\ge m_1$, let $j = C_b(N)$ so that $m_j \\le N < m_{j+1}$. As $N \\to \\infty$, we have $j \\to \\infty$ and":
        "令 $\\varepsilon \\to 0$ 得当 $j \\to \\infty$ 时 $(\\log m_j)/j \\to 0$。对任意 $N \\ge m_1$，令 $j = C_b(N)$，从而 $m_j \\le N < m_{j+1}$。当 $N \\to \\infty$ 时，有 $j \\to \\infty$ 且",

    "whence $C_b(N)/\\log N \\to \\infty$.":
        "从而 $C_b(N)/\\log N \\to \\infty$。",

    "Finally, fix any digit $d \\in \\{0, \\dots, b-1\\}$. For each change index $m_j \\le N - 1$, we have $\\{m_j, m_j + 1\\} \\subseteq \\{1, \\dots, N\\}$ and $d_{m_j} \\ne d_{m_j + 1}$, so at least one of $d_{m_j}$ and $d_{m_j + 1}$ is not equal to $d$. Every position $k \\in \\{1, \\dots, N\\}$ appears in at most two pairs $\\{k-1, k\\}$ and $\\{k, k+1\\}$, so":
        "最后，固定任意数字 $d \\in \\{0, \\dots, b-1\\}$。对每个满足 $m_j \\le N - 1$ 的变化指标，均有 $\\{m_j, m_j + 1\\} \\subseteq \\{1, \\dots, N\\}$ 且 $d_{m_j} \\ne d_{m_j + 1}$，因此 $d_{m_j}$ 与 $d_{m_j + 1}$ 中至少有一个不等于 $d$。又因为每个位置 $k \\in \\{1, \\dots, N\\}$ 至多出现在两个相邻对 $\\{k-1, k\\}$ 与 $\\{k, k+1\\}$ 中，故",

    "Dividing by $\\log N$ and letting $N \\to \\infty$ proves that the count of digits different from $d$ grows faster than any constant multiple of $\\log N$. In base $2$, taking $d = 1$ bounds the count of zeros and taking $d = 0$ bounds the count of ones.":
        "两边同除以 $\\log N$ 并令 $N \\to \\infty$，即证得不等于 $d$ 的数字个数快于 $\\log N$ 的任意常数倍增长。在二进制下，分别取 $d = 1$ 与 $d = 0$ 即给出 $0$ 与 $1$ 各自个数的下界。",

    "Taking Theorem~\\ref{thm:interp} from~\\cite{openai2026} as input, all remaining proofs above are complete on paper. Independently, every numbered result in this paper, together with the orbit-distance characterization in the Introduction, has been formalized and verified in Lean~4.36.0 (incorporating the upstream formalization of Theorem~\\ref{thm:interp} from~\\cite{openai2026}) using only Lean's standard axioms. The formalization and an online HTML edition are available at \\url{https://github.com/YinkaiYu/pi-base-b-irrationality-exponent} and \\url{https://www.yykspace.com/pi-base-b-irrationality-exponent/}.":
        "以文献~\\cite{openai2026} 中的定理~\\ref{thm:interp} 为输入，其余所有证明均已在纸面上完整给出。与此同时，正文中的全部编号结论连同引言中的轨道距离刻画均已在 Lean~4.36.0 中完成形式化并通过检验（包含对文献~\\cite{openai2026} 中定理~\\ref{thm:interp} 的上游形式化核验），且仅依赖 Lean 标准公理。形式化仓库与在线 HTML 版本分别位于 \\url{https://github.com/YinkaiYu/pi-base-b-irrationality-exponent} 与 \\url{https://www.yykspace.com/pi-base-b-irrationality-exponent/}。",
}
