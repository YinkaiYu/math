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
    r"": r"",
    r"\leavevmode": r"",

    r"""This paper investigates two complementary questions on the Borel normality of $\pi$: what the prime-power residues of a rational digit-extraction head determine, and which base $b$ digit omissions remain compatible with strong Diophantine approximation inequalities. On the positive side, we establish the complete multi-scale modulo $p$ Chinese remainder reciprocity law for the Euler--Beta partial sums $S_K = \sum_{k=0}^K 2^{k+1}/\bigl((2k+1)\binom{2k}{k}\bigr)$ across every odd prime $p > \sqrt{2K+1}$: writing $K = \ell p + d$ ($0 \le d < p$) and $m = (p-1)/2$, the $p$-primary residue stays constant at $p S_K \equiv \bigl(\frac{-1}{p}\bigr) S_{\ell-1} \pmod p$ throughout $0 \le d < m$ and steps across the active prime-crossing zone $m \le d < p$ via a partial binomial sum that closes onto $\bigl(\frac{-1}{p}\bigr) S_\ell$. Pairing this reciprocity law with an exact CRT unit lift across arbitrary tuples of integer bases $(b_1, \dots, b_r)$ and taking the composite exponential-sum estimate of Bourgain and Chang as an external analytic input yields unconditional all-base and cross-base finite-tuple prime-component equidistribution on $\T^r$ (including multiplicatively independent bases such as $2$ and $3$), together with explicit one-prime-deleted conditional cancellation for the Euler--Beta heads $b^n S_{K_b(n)}$ of $\pi$.""":
    r"""本文探讨关于 $\pi$ 的 Borel 正规性的两个互补问题：有理数字提取头部的素数幂余数究竟决定了什么，以及哪些 $b$ 进制数字遗漏仍与强丢番图逼近不等式相容。在正面结果方面，我们对任意奇素数 $p > \sqrt{2K+1}$ 建立了 Euler--Beta 部分和 $S_K = \sum_{k=0}^K 2^{k+1}/\bigl((2k+1)\binom{2k}{k}\bigr)$ 的完备多尺度模 $p$ 中国剩余互反律：记 $K = \ell p + d$（$0 \le d < p$）与 $m = (p-1)/2$，则 $p$-主部余数在整个区间 $0 \le d < m$ 上恒定于 $p S_K \equiv \bigl(\frac{-1}{p}\bigr) S_{\ell-1} \pmod p$，并在活跃跨素数区间 $m \le d < p$ 上经由部分二项和步进，最终精确闭合至 $\bigl(\frac{-1}{p}\bigr) S_\ell$。将该互反律与面向任意整数进制元组 $(b_1, \dots, b_r)$ 的精确 CRT 单位提升结合，并显式引用 Bourgain 与 Chang 的合数指数和估计作为外部分析输入，即可无条件得到 $\T^r$ 上全进制与跨进制有限元组素数分量的等分布性（包含 $2$ 与 $3$ 等乘法无关进制），以及 $\pi$ 的 Euler--Beta 头部 $b^n S_{K_b(n)}$ 删去单素数后的显式条件相消。""",

    r"""On the obstruction side, we pinpoint both the intact-product barrier in rational digit-extraction series and a simultaneous all-base dimension-one Diophantine barrier. Decomposing the hexadecimal BBP head modulo $8$ into four Dirichlet characters isolates an odd-denominator finite zero-relation $Z_n = 4 H_n^{\mathrm{even}}$ (a finite endpoint shift of Bailey's hexadecimal zero-relation) satisfying $Z_n = 16 Z_{n-1} + z(n)$ ($n \ge 1$) with a positive rational forcing term $z(n)$ of numerator degree $5$ and denominator degree $7$ and $-3/(32n^2) < Z_n < 0$: its top-band prime residues satisfy one-prime-deleted conditional cancellation while its intact Weyl average converges to $1$. Moving-cutoff $R$-band Euler--Beta differences $D_n^{(R)}$ (matching primes $p > 2K+1$) and all-band zero-heads $Z_n^{\mathrm{all}}$ (matching every prime $p \le 6K+1$, tight against an all-prime wall characterizing $x \in \Z[1/b]$) exhibit the same intact-product collapse, alongside companion obstructions for Gauss disk lattice sums, AGM towers, and the hypertranscendental paperfolding series. Finally, using a self-contained $(c, \beta)$-potential game, we prove that the set of transcendental badly approximable numbers satisfying every two-sided Ridout inequality while possessing non-dense base $b$ orbits in every integer base $b \ge 2$ simultaneously has Hausdorff dimension $1$ on every nontrivial closed interval (and admits a Mahler $S$-number refinement of type at most $3$). Fixing $m \ge 12$ and the single deterministic sequence $M_b = \lceil(\log 48 + (2m + 8b)\log 2)/\log b\rceil$, the subset omitting the exact word $0^{M_b-1}1$ simultaneously in every base $b \ge 2$ achieves Hausdorff dimension at least $1 - 1/m$ inside $[0, 1]$.""":
    r"""在障碍结果方面，我们同时精确刻画了有理数字提取级数中的完整乘积障碍以及同时跨越所有进制的满维丢番图障碍。将十六进制 BBP 头部按模 $8$ 分解为四个 Dirichlet 特征，可分离出一个奇分母有限零关系 $Z_n = 4 H_n^{\mathrm{even}}$（即 Bailey 十六进制零关系的有限端点移位），对一切 $n \ge 1$ 满足 $Z_n = 16 Z_{n-1} + z(n)$，其中正有理强迫项 $z(n)$ 分子为 $5$ 次、分母为 $7$ 次，且满足 $-3/(32n^2) < Z_n < 0$：其顶带素数余数满足删去单素数后的条件相消，而完整 Weyl 平均却收敛于 $1$。移动截断 $R$-频带 Euler--Beta 差分 $D_n^{(R)}$（匹配素数 $p > 2K+1$）以及全频带零头部 $Z_n^{\mathrm{all}}$（匹配一切素数 $p \le 6K+1$，紧抵刻画 $x \in \Z[1/b]$ 的全素数壁垒）呈现出同样的完整乘积坍塌；此外我们还给出 Gauss 圆盘格点求和、AGM 塔与超超越折纸级数的伴随障碍。最后，借助自洽的一维 $(c, \beta)$-势博弈，我们证明同时满足超越性、坏逼近性、一切双边 Ridout 不等式且在每个整数进制 $b \ge 2$ 中轨道均非稠密的实数集在任意非平凡闭区间上均具满 Hausdorff 维数 $1$（并允许限定为型不超过 $3$ 的 Mahler $S$-数）。固定任意 $m \ge 12$ 与单一确定性序列 $M_b = \lceil(\log 48 + (2m + 8b)\log 2)/\log b\rceil$，同时在每个进制 $b \ge 2$ 中遗漏精确字 $0^{M_b-1}1$ 的子集在 $[0, 1]$ 内达到至少 $1 - 1/m$ 的 Hausdorff 维数。""",

    r"""Introduction""":
    r"""引言""",

    r"""By Borel's theorem~\cite{borel1909} and Weyl's equidistribution criterion~\cite{weyl1916,kuipers-niederreiter1974}, Lebesgue-almost every real number $x$ is absolutely normal: for every integer base $b \ge 2$ and every nonzero integer $h$, the geometric Weyl averages $\frac{1}{N}\sum_{n=0}^{N-1} e(h b^n x)$ vanish as $N \to \infty$, where $e(t) = \exp(2\pi\ii t)$. Yet proving normality in even a single base for any classical mathematical constant such as $\pi$, $\sqrt{2}$, or $\log 2$ remains open. For an irrational real number $x$, recall its irrationality exponent $\mu(x) := \sup\{\tau > 0 : |x - p/q| < q^{-\tau} \text{ for infinitely many } (p, q) \in \Z \times \Z_{\ge 1}\}$ and, for each integer base $b \ge 2$, its base $b$ irrationality exponent $\mu_b(x) := \sup\{\tau > 0 : |x - p/b^n| < (b^n)^{-\tau} \text{ for infinitely many } (p, n) \in \Z \times \Z_{\ge 1}\}$ (always at least $1$ by nearest-integer approximation). Recent separated-weight interpolation methods have determined $\mu(\pi) = 2$~\cite{openai2026}, $\mu_b(\pi) = 1$~\cite{yu2026-baseb}, and the full two-sided Ridout inequality for $\pi$~\cite{yu2026-ridout}. Meanwhile, the hexadecimal Bailey--Borwein--Plouffe (BBP) formula~\cite{bailey-borwein-plouffe1997} and the Bailey--Crandall dynamical program~\cite{bailey-crandall2001,bailey-crandall2002} express the shifted fractional parts $\{16^n \pi\}$ through exact rational heads whose prime-power components decompose by the Chinese Remainder Theorem (CRT).""":
    r"""根据 Borel 定理~\cite{borel1909} 与 Weyl 等分布判别准则~\cite{weyl1916,kuipers-niederreiter1974}，Lebesgue 几乎每个实数 $x$ 都是绝对正规的：对任意整数进制 $b \ge 2$ 及任意非零整数 $h$，几何 Weyl 平均 $\frac{1}{N}\sum_{n=0}^{N-1} e(h b^n x)$ 在 $N \to \infty$ 时趋于 $0$，其中 $e(t) = \exp(2\pi\ii t)$。然而，对 $\pi$、$\sqrt{2}$ 或 $\log 2$ 等任何经典数学常数，即便在单一进制下证明正规性至今仍是公开难题。对无理数 $x$，回顾其无理指数 $\mu(x) := \sup\{\tau > 0 : |x - p/q| < q^{-\tau} \text{ 对无穷多 } (p, q) \in \Z \times \Z_{\ge 1}\}$，以及对每个整数进制 $b \ge 2$ 的 $b$ 进制无理指数 $\mu_b(x) := \sup\{\tau > 0 : |x - p/b^n| < (b^n)^{-\tau} \text{ 对无穷多 } (p, n) \in \Z \times \Z_{\ge 1}\}$ （由最近整数逼近恒至少为 $1$）。近期的分离权插值方法相继确定了 $\mu(\pi) = 2$~\cite{openai2026}、$\mu_b(\pi) = 1$~\cite{yu2026-baseb} 以及 $\pi$ 的完整双边 Ridout 不等式~\cite{yu2026-ridout}。与此同时，十六进制 Bailey--Borwein--Plouffe（BBP）公式~\cite{bailey-borwein-plouffe1997} 与 Bailey--Crandall 动力纲领~\cite{bailey-crandall2001,bailey-crandall2002} 通过精确有理头部表示移位小数部分 $\{16^n \pi\}$，其素数幂分量可按中国剩余定理（CRT）分解。""",

    r"""This paper addresses two complementary questions:""":
    r"""本文围绕两个互补问题展开研究：""",

    r"""\emph{What do the prime residues of a rational digit-extraction head determine?} Specifically, what unconditional equidistribution follows from the CRT prime-component structure across arbitrary integer bases $b \ge 2$, and why do prime-component methods stop strictly short of the intact Weyl average $\mathbb{E}_W e(h b^n \pi)$?""":
    r"""\emph{有理数字提取头部的素数余数究竟决定了什么？}具体而言，跨越任意整数进制 $b \ge 2$ 时，由 CRT 素数分量结构可以推出哪些无条件等分布结论？素数分量方法又为何必然严格止步于完整 Weyl 平均 $\mathbb{E}_W e(h b^n \pi)$ 之前？""",

    r"""\emph{Which base $b$ digit omissions remain compatible with strong Diophantine inequalities?} Specifically, once a transcendental number satisfies bounded continued-fraction partial quotients, every two-sided Ridout inequality, and all-degree polynomial transcendence measures, how large can the set of numbers omitting explicit finite words in every integer base $b \ge 2$ simultaneously still be?""":
    r"""\emph{哪些 $b$ 进制数字遗漏仍与强丢番图不等式相容？}具体而言，一旦超越数同时满足有界连分数部分商、全部双边 Ridout 不等式以及任意次多项式超越度量，在每个整数进制 $b \ge 2$ 中同时遗漏显式有限字的实数集合究竟还能有多大？""",

    r"""We resolve both questions concretely. On the prime-residue side, we analyze the Euler--Beta spigot series~\cite{rabinowitz-wagon1995}""":
    r"""我们对这两个问题给出具体解答。在素数余数一侧，我们分析 Euler--Beta 逐位提取（spigot）级数~\cite{rabinowitz-wagon1995}""",

    r"""which sums to $\pi$ with geometric tail $0 < \pi - S_K \le 2^{1-K}$ and odd reduced denominators supported on primes $p \le 2K + 1$. For any base $b \ge 2$, setting $K_b(n) := \lfloor n \log_2 b + 2 \log_2 n \rfloor$ ($n \ge 2$) produces rational heads $E_{b,n} := b^n S_{K_b(n)}$ satisfying $0 < b^n \pi - E_{b,n} = O_b(n^{-2})$, so base $b$ normality of $\pi$ is governed verbatim by the CRT prime components $X_{p,n}^{(b)} \in \Q/\Z$ of $E_{b,n} \bmod 1$. Our first theorem determines the exact modulo $p$ residue of $S_K$ across the full squarefree range $2K + 1 < p^2$.""":
    r"""它以几何余项 $0 < \pi - S_K \le 2^{1-K}$ 收敛于 $\pi$，且既约分母为仅支撑在奇素数 $p \le 2K + 1$ 上的奇数。对任意进制 $b \ge 2$，取 $K_b(n) := \lfloor n \log_2 b + 2 \log_2 n \rfloor$（$n \ge 2$）即得有理头部 $E_{b,n} := b^n S_{K_b(n)}$，满足 $0 < b^n \pi - E_{b,n} = O_b(n^{-2})$，因此 $\pi$ 的 $b$ 进制正规性完全由 $E_{b,n} \bmod 1$ 的 CRT 素数分量 $X_{p,n}^{(b)} \in \Q/\Z$ 所支配。本文第一条主定理确定了整个无平方因子范围 $2K + 1 < p^2$ 上 $S_K$ 的精确模 $p$ 余数。""",

    r"""Complete multi-scale Euler--Beta CRT reciprocity""":
    r"""完备多尺度 Euler--Beta CRT 互反律""",

    r"""Let $p$ be an odd prime, put $m := (p-1)/2$, and let $K \ge 0$ satisfy $2K + 1 < p^2$. Write $K = \ell p + d$ with $\ell = \lfloor K/p \rfloor$ and $d = K \bmod p \in \{0, \dots, p-1\}$. Then $S_{\ell - 1} \in \Z_{(p)}$, $p S_K \in \Z_{(p)}$, and:""":
    r"""设 $p$ 为奇素数，记 $m := (p-1)/2$，设 $K \ge 0$ 满足 $2K + 1 < p^2$。写 $K = \ell p + d$，其中 $\ell = \lfloor K/p \rfloor$ 且 $d = K \bmod p \in \{0, \dots, p-1\}$。则 $S_{\ell - 1} \in \Z_{(p)}$、$p S_K \in \Z_{(p)}$，且：""",

    r"""\textbf{Flat plateau ($0 \le d < m$).} The $p$-primary residue depends solely on the quotient $\ell$:""":
    r"""\textbf{平坦平台（$0 \le d < m$）。} $p$-主部余数仅依赖于商 $\ell$：""",

    r"""\textbf{Active prime-crossing transition ($m \le d \le p-1$).} Both $S_{\ell - 1}$ and $t_\ell$ lie in $\Z_{(p)}$, and""":
    r"""\textbf{活跃跨素数过渡（$m \le d \le p-1$）。} $S_{\ell - 1}$ 与 $t_\ell$ 均属于 $\Z_{(p)}$，且""",

    r"""At completion ($d = p-1$), the partial binomial sum evaluates to $(1 - 1/2)^m \equiv \bigl(\frac{2}{p}\bigr) \pmod p$, closing onto $\bigl(\frac{-1}{p}\bigr)(S_{\ell - 1} + t_\ell) = \bigl(\frac{-1}{p}\bigr) S_\ell$. In particular, throughout the first plateau $p - 1 \le K$ with $2K + 1 < 3p$, we have $p S_K \equiv 2\bigl(\frac{-1}{p}\bigr) \pmod p$.""":
    r"""在末端 $d = p-1$ 处，部分二项和计算为 $(1 - 1/2)^m \equiv \bigl(\frac{2}{p}\bigr) \pmod p$，从而精确闭合为 $\bigl(\frac{-1}{p}\bigr)(S_{\ell - 1} + t_\ell) = \bigl(\frac{-1}{p}\bigr) S_\ell$。特别地，在整个第一平台 $p - 1 \le K$ 且 $2K + 1 < 3p$ 上，恒有 $p S_K \equiv 2\bigl(\frac{-1}{p}\bigr) \pmod p$。""",

    r"""A small concrete case illustrates the residue dynamics in $\mathbb{F}_p$: for $p = 5$ ($m = 2$) and $\ell = 1$, we have $S_0 = 2$, $t_1 = 2/3 \equiv 4 \pmod 5$, and $\bigl(\frac{-1}{5}\bigr) = 1$, $\bigl(\frac{-2}{5}\bigr) = -1$. As $K = 5, 6, 7, 8, 9$ runs across the block $[5, 10)$, the residues $5 S_K \bmod 5$ take the exact sequence $(2, 2, 3, 2, 1)$: constant at $2 \equiv S_0$ for $d = 0, 1$, then stepping through $2 + 1 = 3$, $3 - 1 = 2$, and $2 + 4 \equiv 1 \equiv S_1 = 8/3 \pmod 5$ (see Figure~\ref{fig:euler-beta-crt}).""":
    r"""一个具体的小参数算例直观展示了 $\mathbb{F}_p$ 中的余数演化：取 $p = 5$（$m = 2$）与 $\ell = 1$，有 $S_0 = 2$、$t_1 = 2/3 \equiv 4 \pmod 5$，以及 $\bigl(\frac{-1}{5}\bigr) = 1$、$\bigl(\frac{-2}{5}\bigr) = -1$。当 $K = 5, 6, 7, 8, 9$ 遍历区间 $[5, 10)$ 时，余数 $5 S_K \bmod 5$ 精确取值序列为 $(2, 2, 3, 2, 1)$：在 $d = 0, 1$ 处恒定于 $2 \equiv S_0$，随后依次步进至 $2 + 1 = 3$、$3 - 1 = 2$ 与 $2 + 4 \equiv 1 \equiv S_1 = 8/3 \pmod 5$（见图~\ref{fig:euler-beta-crt}）。""",

    r"""When $\ell = 0$, the flat plateau~\eqref{eq:eb-flat} gives $S_{-1} = 0$, reflecting that $p$ has not yet entered the denominator of $S_K$. On every flat plateau with $\ell \ge 1$ and $p$ sufficiently large that $p \nmid \operatorname{num}(S_{\ell-1})\operatorname{den}(S_{\ell-1})$, the fixed rational $S_{\ell-1} \in [2, \pi)$ supplies a nonzero modulo $p$ multiplier, and the prime component of $E_{b,n} = b^n S_{K_b(n)}$ becomes a pure exponential phase $e_p\bigl(A_{p,\ell} b^n\bigr)$ with $e_Q(a) := \exp(2\pi\ii a / Q)$. For any $R \ge 1$, base $b \ge 2$, and $N \ge 2$, set $W_N^{(R)} := [N, (1 + \frac{1}{4R})N) \cap \Z$, $A_b := N\log_2 b$, and define the pairwise-disjoint plateau bands""":
    r"""当 $\ell = 0$ 时，平坦平台~\eqref{eq:eb-flat} 给出 $S_{-1} = 0$，反映出素数 $p$ 尚未进入 $S_K$ 的分母。而在每个满足 $\ell \ge 1$ 且 $p$ 充分大以致 $p \nmid \operatorname{num}(S_{\ell-1})\operatorname{den}(S_{\ell-1})$ 的平坦平台上，固定有理数 $S_{\ell-1} \in [2, \pi)$ 提供非零模 $p$ 乘子，使 $E_{b,n} = b^n S_{K_b(n)}$ 的素数分量退化为纯粹的指数相位 $e_p\bigl(A_{p,\ell} b^n\bigr)$，其中 $e_Q(a) := \exp(2\pi\ii a / Q)$。对任意 $R \ge 1$、进制 $b \ge 2$ 及 $N \ge 2$，记 $W_N^{(R)} := [N, (1 + \frac{1}{4R})N) \cap \Z$、$A_b := N\log_2 b$，并定义两两不交的平台频带""",

    r"""with $\mathcal{Q}_N^{(b,R)} := \bigsqcup_{\ell=1}^R \mathcal{Q}_{N,\ell}^{(b,R)}$ and $M_{b,R} := |\mathcal{Q}_N^{(b,R)}| \asymp_{b,R} N/\log N$. Write $\mathbb{E}_{n \in W}$ for the uniform average $|W|^{-1}\sum_{n \in W}$. Deleting a single prime $p \in \mathcal{Q}_N^{(b,R)}$ from $E_{b,n}$ leaves $E_{b,n} - X_{p,n}^{(b)}$; averaging the conditioned exponential sum of this deleted head over the choice of deleted prime $p$ decouples the large-prime phases via their pairwise correlations. Combining Theorem~\ref{thm:euler-beta-crt}, an exact CRT unit lift across distinct bases, and Bourgain--Chang's incomplete exponential-sum bound over composite squarefree moduli~\cite[Corollary~4.5]{bourgain-chang2006} (taken explicitly as an external analytic input) yields both this averaged one-prime-deleted conditional cancellation and simultaneous cross-base finite-tuple equidistribution.""":
    r"""记 $\mathcal{Q}_N^{(b,R)} := \bigsqcup_{\ell=1}^R \mathcal{Q}_{N,\ell}^{(b,R)}$ 与 $M_{b,R} := |\mathcal{Q}_N^{(b,R)}| \asymp_{b,R} N/\log N$，并以 $\mathbb{E}_{n \in W}$ 表示均匀平均 $|W|^{-1}\sum_{n \in W}$。从 $E_{b,n}$ 中删去单个素数 $p \in \mathcal{Q}_N^{(b,R)}$ 后得到 $E_{b,n} - X_{p,n}^{(b)}$；将该删去素数后头部的条件指数和对所删素数 $p$ 取平均，即可经由大素数相位间的两两相关性将其解耦。将定理~\ref{thm:euler-beta-crt}、跨不同进制的精确 CRT 单位提升以及 Bourgain--Chang 关于无平方因子合数模的不完全指数和估计~\cite[Corollary~4.5]{bourgain-chang2006}（作为显式外部分析输入）相结合，即同时得出这种平均化的删去单素数条件相消以及跨进制有限元组同时等分布。""",

    r"""All-base and cross-base prime-component equidistribution""":
    r"""全进制与跨进制素数分量等分布""",

    r"""Fix any integer $R \ge 1$ and let $X_{p,n}^{(b)} \in \Q/\Z$ denote the $p$-primary component of $E_{b,n} = b^n S_{K_b(n)} \bmod 1$. Taking Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} as an external input:""":
    r"""固定任意整数 $R \ge 1$，记 $X_{p,n}^{(b)} \in \Q/\Z$ 为 $E_{b,n} = b^n S_{K_b(n)} \bmod 1$ 的 $p$-主部分量。以 Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} 作为外部输入：""",

    r"""\textbf{All-base one-prime-deleted conditional cancellation.} Fix any base $b \ge 2$ and any nonzero integer $h \ne 0$. There exist an absolute exponent $\eta = \eta_{\mathrm{BC}}(2, 1/12) > 0$ (independent of $b, R, h, J$) and a threshold $N_0(b, R, |h|)$ such that for all $N \ge N_0(b, R, |h|)$ and every partition of $\T = \R/\Z$ into $J \ge 1$ arcs $I_1, \dots, I_J$, letting $U_n^{(b)} := \sum_{p \le \sqrt{3 A_b}} X_{p,n}^{(b)}$ be the small-prime component,""":
    r"""\textbf{全进制删去单素数后的条件相消。} 固定任意进制 $b \ge 2$ 及任意非零整数 $h \ne 0$。存在绝对指数 $\eta = \eta_{\mathrm{BC}}(2, 1/12) > 0$（与 $b, R, h, J$ 无关）及阈值 $N_0(b, R, |h|)$，使得对一切 $N \ge N_0(b, R, |h|)$ 以及 $\T = \R/\Z$ 的任意 $J \ge 1$ 段弧剖分 $I_1, \dots, I_J$，记小素数分量为 $U_n^{(b)} := \sum_{p \le \sqrt{3 A_b}} X_{p,n}^{(b)}$，均有""",

    r"""\textbf{Cross-base simultaneous $r$-tuple equidistribution.} Fix any $r$-tuple of bases $\mathbf{b} = (b_1, \dots, b_r) \in \Z_{\ge 2}^r$ (including multiplicatively independent bases such as $(2, 3)$), any plateau tuple $(\ell_1, \dots, \ell_r) \in \{1, \dots, R\}^r$, and any nonzero frequency vector $\mathbf{h} \in \Z^r \setminus \{\mathbf{0}\}$. There exist $\eta_r > 0$ (depending only on $r$) and a threshold $N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$ such that for all $N \ge N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$ and every $r$-tuple of pairwise distinct primes $(p_1, \dots, p_r) \in \prod_{i=1}^r \mathcal{Q}_{N,\ell_i}^{(b_i, R)}$,""":
    r"""\textbf{跨进制同时 $r$-元组等分布。} 固定任意进制 $r$-元组 $\mathbf{b} = (b_1, \dots, b_r) \in \Z_{\ge 2}^r$（包含 $(2, 3)$ 等乘法无关进制）、任意平台指标元组 $(\ell_1, \dots, \ell_r) \in \{1, \dots, R\}^r$ 以及任意非零频率向量 $\mathbf{h} \in \Z^r \setminus \{\mathbf{0}\}$。存在仅依赖于 $r$ 的 $\eta_r > 0$ 及阈值 $N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$，使得对一切 $N \ge N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$ 及任意两两不同素数元组 $(p_1, \dots, p_r) \in \prod_{i=1}^r \mathcal{Q}_{N,\ell_i}^{(b_i, R)}$，均有""",

    r"""For $(b_1, b_2) = (2, 3)$ at $R = 1$, the strict inequality $N < \frac{5}{6} N \log_2 3$ makes the two prime bands automatically disjoint, so~\eqref{eq:cross-base} holds for every pair $(p_1, p_2) \in \mathcal{Q}_{N,1}^{(2,1)} \times \mathcal{Q}_{N,1}^{(3,1)}$.""":
    r"""当 $(b_1, b_2) = (2, 3)$ 且 $R = 1$ 时，严格不等式 $N < \frac{5}{6} N \log_2 3$ 使两个素数频带自动不交，故~\eqref{eq:cross-base} 对每一对 $(p_1, p_2) \in \mathcal{Q}_{N,1}^{(2,1)} \times \mathcal{Q}_{N,1}^{(3,1)}$ 均成立。""",

    r"""Why can one-prime deletion~\eqref{eq:one-prime-del} and bounded-tuple equidistribution~\eqref{eq:cross-base} never cross to the intact Weyl average $\mathbb{E}_W e(h E_{b,n})$? Our third theorem demonstrates that the exact same deletion and multi-band equidistribution laws hold for explicit rational sequences converging to $0$ at rate $O(n^{-2})$ or $O(2^{-K})$ whose denominators remain supported on odd primes $O(n)$ (and whose intact Weyl average converges to $1$), and identifies $x \in \Z[1/b]$ as the exact threshold where prime-by-prime matching fails.""":
    r"""为何删去单素数后的相消~\eqref{eq:one-prime-del} 与有界元组等分布~\eqref{eq:cross-base} 永远无法跨越到完整 Weyl 平均 $\mathbb{E}_W e(h E_{b,n})$？本文第三条主定理表明，完全相同的单素数删除律与多频带等分布律对以速率 $O(n^{-2})$ 或 $O(2^{-K})$ 趋于 $0$、分母支撑在 $O(n)$ 级奇素数上的显式有理序列同样成立（而这些序列的完整 Weyl 平均收敛于 $1$），并将 $x \in \Z[1/b]$ 精确刻画为逐素数匹配失效的临界门槛。""",

    r"""Intact-product barriers and the all-prime wall""":
    r"""完整乘积障碍与全素数壁垒""",

    r"""\textbf{Odd-denominator hexadecimal BBP zero-relation.} The hexadecimal BBP head $H_n = \sum_{k=0}^n 16^{n-k} a(k)$ decomposes identically in $\Q$ into even-character and odd-character modulo $8$ heads $H_n = H_n^{\mathrm{even}} + H_n^{\mathrm{odd}}$. The rescaled even channel $Z_n := 4 H_n^{\mathrm{even}}$ satisfies $Z_0 = -1/15$, the recurrence $Z_n = 16 Z_{n-1} + z(n)$ for every $n \ge 1$ where $z(n)$ is a positive rational function of numerator degree $5$ and denominator degree $7$, odd reduced denominator for every $n \ge 0$, the finite shift identity $Z_n = G_n - 1/(8n+7)$ with the partial head $G_n$ of Bailey's hexadecimal zero-relation~\cite[Formula~(111)]{bailey2023}, and""":
    r"""\textbf{奇分母十六进制 BBP 零关系。} 十六进制 BBP 头部 $H_n = \sum_{k=0}^n 16^{n-k} a(k)$ 在 $\Q$ 上恒等分解为模 $8$ 偶特征与奇特征头部 $H_n = H_n^{\mathrm{even}} + H_n^{\mathrm{odd}}$。经缩放的偶通道 $Z_n := 4 H_n^{\mathrm{even}}$ 满足初值 $Z_0 = -1/15$，对一切 $n \ge 1$ 满足递推 $Z_n = 16 Z_{n-1} + z(n)$（其中 $z(n)$ 是分子为 $5$ 次、分母为 $7$ 次的正有理函数），对一切 $n \ge 0$ 既约分母为奇数，与 Bailey 十六进制零关系~\cite[Formula~(111)]{bailey2023} 的部分头部 $G_n$ 满足精确有限移位恒等式 $Z_n = G_n - 1/(8n+7)$，并且""",

    r"""On $W_N := [N, 9N/8) \cap \Z$, every odd prime $p \in (4N+3, 9N/2]$ satisfies $p Z_n \in \Z_{(p)}$ and $p Z_n \equiv 16^n c_p(n) \pmod p$ with $c_p(n) = 4$ for $p \le 4n+3$ and $c_p(n) = 8$ otherwise. Consequently, $Z_n$ satisfies one-prime-deleted conditional cancellation~\eqref{eq:one-prime-del} across all primes $p \in (4N+3, 9N/2]$ with $\ord_p(16) > N^{1/3}$ (via Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006}), while $\mathbb{E}_{n \in W_N} e(h Z_n) = 1 + O(|h| N^{-2}) \to 1$.""":
    r"""在窗口 $W_N := [N, 9N/8) \cap \Z$ 上，每个奇素数 $p \in (4N+3, 9N/2]$ 均满足 $p Z_n \in \Z_{(p)}$ 以及 $p Z_n \equiv 16^n c_p(n) \pmod p$，其中当 $p \le 4n+3$ 时 $c_p(n) = 4$，否则 $c_p(n) = 8$。因此（借助 Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006}），$Z_n$ 在一切满足 $\ord_p(16) > N^{1/3}$ 的素数 $p \in (4N+3, 9N/2]$ 上均满足删去单素数后的条件相消~\eqref{eq:one-prime-del}，而其完整 Weyl 平均却满足 $\mathbb{E}_{n \in W_N} e(h Z_n) = 1 + O(|h| N^{-2}) \to 1$。""",

    r"""\textbf{Moving-cutoff $R$-band and all-band Euler--Beta zero-heads.} For any $b \ge 2$, $R \ge 1$, and $K \ge 1$, the difference $D_n^{(R)} := b^n\bigl(S_{(2R+1)K} - S_K\bigr)$ satisfies $0 < D_n^{(R)} < 2 b^n / 2^K$, matches $b^n S_{(2R+1)K}$ identically at every prime $p > 2K + 1$, and obeys the flat-plateau reciprocity~\eqref{eq:eb-flat} at every admissible odd prime $p > 2K + 1$; for fixed $b, R$ and moving cutoff $K = K_b(n)$ on $W_N^{(R)}$ ($N$ sufficiently large), this populates $R$ nonempty pairwise-disjoint flat-plateau bands simultaneously. Moreover, for any $K \ge 1$, any prime $r > 6K + 1$, and any rational $U$ with $|U - b^n\pi| \le \delta$, the all-band zero-head $Z_n^{\mathrm{all}} := b^n S_{3K} - \lfloor r^2 U \rfloor / r^2$ satisfies $|Z_n^{\mathrm{all}}| \le 2 b^n/2^{3K} + \delta + r^{-2}$, matches $b^n S_{3K}$ at \emph{every} prime $p \le 6K + 1$ (including $p = 2$), and has $r$ as the only possible prime strictly above $6K + 1$ dividing its reduced denominator.""":
    r"""\textbf{移动截断 $R$-频带与全频带 Euler--Beta 零头部。} 对任意 $b \ge 2$、$R \ge 1$ 及 $K \ge 1$，差分 $D_n^{(R)} := b^n\bigl(S_{(2R+1)K} - S_K\bigr)$ 满足 $0 < D_n^{(R)} < 2 b^n / 2^K$，在每个素数 $p > 2K + 1$ 处与 $b^n S_{(2R+1)K}$ 恒等匹配，并在每个容许奇素数 $p > 2K + 1$ 处服从平坦平台互反律~\eqref{eq:eb-flat}；当固定 $b, R$ 并在 $W_N^{(R)}$（$N$ 充分大）上取移动截断 $K = K_b(n)$ 时，这同时填充 $R$ 个非空、两两不交的平坦平台频带。进一步地，对任意 $K \ge 1$、任意素数 $r > 6K + 1$ 及满足 $|U - b^n\pi| \le \delta$ 的有理数 $U$，全频带零头部 $Z_n^{\mathrm{all}} := b^n S_{3K} - \lfloor r^2 U \rfloor / r^2$ 满足 $|Z_n^{\mathrm{all}}| \le 2 b^n/2^{3K} + \delta + r^{-2}$，在\emph{每一个}素数 $p \le 6K + 1$（包括 $p = 2$）处均与 $b^n S_{3K}$ 精确匹配，且 $r$ 是唯一可能整除其既约分母并严格大于 $6K + 1$ 的素数。""",

    r"""\textbf{Exact all-prime wall.} Conversely, for a real number $x \in \R$ and an integer $b \ge 2$, rational sequences $B_n, Z_n \in \Q$ satisfying $B_n - b^n x \to 0$, $Z_n \to 0$, and $B_n - Z_n \in \Z_{(p)}$ for every prime $p$ and every $n \ge 0$ exist if and only if $x \in \Z[1/b]$; in particular, no such sequences exist for any irrational $x$.""":
    r"""\textbf{精确全素数壁垒。} 反之，对实数 $x \in \R$ 与整数 $b \ge 2$，存在有理序列 $B_n, Z_n \in \Q$ 同时满足 $B_n - b^n x \to 0$、$Z_n \to 0$ 以及对所有素数 $p$ 与所有 $n \ge 0$ 有 $B_n - Z_n \in \Z_{(p)}$，当且仅当 $x \in \Z[1/b]$；特别地，对任意无理数 $x$ 皆不存在此类序列。""",

    r"""Our fourth main theorem addresses question~(ii), turning from analytic series to Diophantine approximation and upgrading the Cantor-set barrier of~\cite[Theorem~1.6]{yu2026-ridout} across all integer bases simultaneously. Write $\Bad := \{x \in \R : \exists \kappa > 0,\; \forall p \in \Z, q \ge 1,\; |x - p/q| \ge \kappa/q^2\}$ for the badly approximable numbers (those with bounded continued-fraction partial quotients). For finite prime sets $P, D$ and $n \ge 1$, let $s_P(n) := \prod_{p \in P} p^{v_p(n)}$ be the $P$-smooth part of $n$, and define the two-sided Ridout set""":
    r"""本文第四条主定理回答问题~(ii)，从解析级数转向丢番图逼近，并将~\cite[Theorem~1.6]{yu2026-ridout} 中的 Cantor 集障碍同时提升至全体整数进制。记 $\Bad := \{x \in \R : \exists \kappa > 0,\; \forall p \in \Z, q \ge 1,\; |x - p/q| \ge \kappa/q^2\}$ 为坏逼近数集（即连分数部分商有界的实数）。对有限素数集 $P, D$ 与 $n \ge 1$，记 $s_P(n) := \prod_{p \in P} p^{v_p(n)}$ 为 $n$ 的 $P$-光滑部分，并定义双边 Ridout 集合""",

    r"""For every integer base $b \ge 2$ and word length $M \ge 2$, define the forbidden open interval $I_{b,M} := \bigl(\frac{3}{4} b^{-M}, \frac{9}{4} b^{-M}\bigr) \subset (0, 1)$, the fixed-word non-dense set""":
    r"""对每个整数进制 $b \ge 2$ 与字长 $M \ge 2$，定义禁用开区间 $I_{b,M} := \bigl(\frac{3}{4} b^{-M}, \frac{9}{4} b^{-M}\bigr) \subset (0, 1)$ 以及定字非稠密集""",

    r"""Because $[b^{-M}, 2 b^{-M}) \subset I_{b,M}$, every $x \in U_{b,M}$ omits the exact length $M$ base $b$ word $0^{M-1}1$ at every index $n \ge 0$ (and has non-dense orbit $\{\{b^n x\} : n \ge 0\}$ in $[0,1]$). Define the simultaneous all-base barrier set""":
    r"""由于 $[b^{-M}, 2 b^{-M}) \subset I_{b,M}$，每个 $x \in U_{b,M}$ 在任意下标 $n \ge 0$ 处均遗漏精确的长度 $M$ 的 $b$ 进制字 $0^{M-1}1$（从而轨道 $\{\{b^n x\} : n \ge 0\}$ 在 $[0,1]$ 中非稠密）。定义同时全进制障碍集""",

    r"""For $d \ge 1$ and $\varepsilon > 0$, let $\mathcal{S}_2(d, \varepsilon)$ denote the set of reals $x$ for which there exists $C = C(x, d, \varepsilon) > 0$ such that $|x - \alpha| \ge C H(\alpha)^{-2d-\varepsilon}$ for all algebraic numbers $\alpha$ of degree at most $d$ (with minimal-polynomial naive height $H(\alpha)$), and set $\mathcal{B}_{\mathrm{all}}^* := \mathcal{B}_{\mathrm{all}} \cap \bigcap_{d \ge 1,\, \varepsilon \in \Q_{>0}} \mathcal{S}_2(d, \varepsilon)$.""":
    r"""对 $d \ge 1$ 与 $\varepsilon > 0$，记 $\mathcal{S}_2(d, \varepsilon)$ 为满足如下条件的实数 $x$ 的集合：存在 $C = C(x, d, \varepsilon) > 0$，使得对一切次数不超过 $d$ 的代数数 $\alpha$（以极小多项式朴素高度 $H(\alpha)$ 衡量）皆有 $|x - \alpha| \ge C H(\alpha)^{-2d-\varepsilon}$；并令 $\mathcal{B}_{\mathrm{all}}^* := \mathcal{B}_{\mathrm{all}} \cap \bigcap_{d \ge 1,\, \varepsilon \in \Q_{>0}} \mathcal{S}_2(d, \varepsilon)$。""",

    r"""Simultaneous all-base dimension-one Diophantine barrier""":
    r"""同时全进制满维丢番图障碍""",

    r"""\textbf{Full Hausdorff dimension $1$ everywhere.} For every nontrivial closed interval $[u, v] \subset \R$,""":
    r"""\textbf{处处满 Hausdorff 维数 $1$。} 对任意非平凡闭区间 $[u, v] \subset \R$，均有""",

    r"""Every $x \in \mathcal{B}_{\mathrm{all}}$ is transcendental, has bounded partial quotients ($x \in \Bad$, hence $\mu(x) = 2$), satisfies $\mathrm{Ridout}(P, D, \varepsilon)$ for every pair of finite prime sets $P, D$ and every $\varepsilon > 0$ (hence $\mu_b(x) = 1$ for every integer base $b \ge 2$), and lies in $\mathrm{ND}_b$ for every integer base $b \ge 2$.""":
    r"""每个 $x \in \mathcal{B}_{\mathrm{all}}$ 皆为超越数，具有有界部分商（$x \in \Bad$，故 $\mu(x) = 2$），对任意有限素数集对 $P, D$ 及任意 $\varepsilon > 0$ 满足 $\mathrm{Ridout}(P, D, \varepsilon)$（故对每个整数进制 $b \ge 2$ 有 $\mu_b(x) = 1$），且对每个整数进制 $b \ge 2$ 均属于 $\mathrm{ND}_b$。""",

    r"""\textbf{Uniform deterministic omitted words across every base.} For every integer $m \ge 12$, define the single $x$-independent length sequence""":
    r"""\textbf{跨所有进制的一致确定性遗漏字。} 对任意整数 $m \ge 12$，定义与 $x$ 无关的单一字长序列""",

    r"""and set""":
    r"""并令""",

    r"""Then""":
    r"""则""",

    r"""and every $x \in \mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ simultaneously omits the exact finite word $0^{M_b(m)-1}1$ in every integer base $b \ge 2$.""":
    r"""且每个 $x \in \mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ 同时在每个整数进制 $b \ge 2$ 中遗漏精确有限字 $0^{M_b(m)-1}1$。""",

    r"""\textbf{Mahler $S$-number refinement.} Intersecting with $\bigcap_{d \ge 1, \varepsilon \in \Q_{>0}} \mathcal{S}_2(d, \varepsilon)$ preserves full dimension: $\dim_H(\mathcal{B}_{\mathrm{all}}^* \cap [u, v]) = 1$ for all $u < v$, and every $x \in \mathcal{B}_{\mathrm{all}}^*$ is a Mahler $S$-number of type at most $3$ obeying $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$ for every nonzero $P \in \Z[X]$ of degree at most $d$.""":
    r"""\textbf{Mahler $S$-数细化。} 与 $\bigcap_{d \ge 1, \varepsilon \in \Q_{>0}} \mathcal{S}_2(d, \varepsilon)$ 相交仍保持满维：对任意 $u < v$ 有 $\dim_H(\mathcal{B}_{\mathrm{all}}^* \cap [u, v]) = 1$，且每个 $x \in \mathcal{B}_{\mathrm{all}}^*$ 都是型不超过 $3$ 的 Mahler $S$-数，对任意次数不超过 $d$ 的非零多项式 $P \in \Z[X]$ 满足 $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$。""",

    r"""Notice that in Theorem~\ref{thm:all-base-barrier}(1), the base $b$ exponent $\mu_b(x) = 1$ comes from the two-sided Ridout property rather than from $\Bad$ alone: van der Poorten and Shallit's folded continued fraction $x = 2\sum_{j \ge 0} 2^{-2^j}$~\cite{vanderpoorten-shallit1992} has bounded partial quotients while obeying $\mu_2(x) = 2$. Theorem~\ref{thm:all-base-barrier} shows that no Diophantine property entailed by bounded partial quotients, two-sided Ridout inequalities, or type $3$ Mahler $S$-number transcendence measures can force normality---or even orbit density---in a single integer base.""":
    r"""注意到在定理~\ref{thm:all-base-barrier}(1) 中，$b$ 进制无理指数 $\mu_b(x) = 1$ 来自双边 Ridout 性质，仅凭 $\Bad$ 本身尚不足以推出：van der Poorten 与 Shallit 的折叠连分数 $x = 2\sum_{j \ge 0} 2^{-2^j}$~\cite{vanderpoorten-shallit1992} 具有有界部分商，却满足 $\mu_2(x) = 2$。定理~\ref{thm:all-base-barrier} 表明，任何由有界部分商、双边 Ridout 不等式或型 $3$ Mahler $S$-数超越度量所蕴含的丢番图性质，皆不足以在哪怕一个整数进制中迫使正规性——甚至无法迫使轨道稠密性。""",

    r"""We also catalog three companion analytic barriers---for Gauss circle lattice counts $C(q) = \#\{(u,v) \in \Z^2 : u^2 + v^2 \le q^2\}$, arithmetic-geometric mean (AGM) towers, and Mahler generating series---summarized below and proved in Section~\ref{sec:barriers}.""":
    r"""我们还系统整理了三类伴随解析障碍——分别针对 Gauss 圆盘格点计数 $C(q) = \#\{(u,v) \in \Z^2 : u^2 + v^2 \le q^2\}$、算术-几何平均（AGM）塔以及 Mahler 生成级数——概述如下，证明见第~\ref{sec:barriers} 节。""",

    r"""Disk-lattice, AGM, and Mahler barriers""":
    r"""圆盘格点、AGM 与 Mahler 障碍""",

    r"""For every integer $q \ge 1$, $D_4$ symmetry yields the exact congruence $C(q) \equiv 1 + 4q + 4\lfloor q/\sqrt{2}\rfloor \pmod 8$. Moreover, the integer-radius circle error $P(q) = C(q) - \pi q^2$ has exact negative mean drift $\lim_{Q\to\infty} Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} = -c_\square \approx -3.264617$, while for every real $x > 0$ the scaled disk $C_x(q) := C(\sqrt{x/\pi}\, q)$ reproduces the identical all-base Weyl transfer $\sum_{n < N} e(h b^n x) = \sum_{n < N} e(h C_x(b^n)/b^n) + O_{b,x}(|h|)$ and $D_4$ congruence.""":
    r"""对任意整数 $q \ge 1$，$D_4$ 对称性给出精确同余式 $C(q) \equiv 1 + 4q + 4\lfloor q/\sqrt{2}\rfloor \pmod 8$。此外，整数半径圆误差 $P(q) = C(q) - \pi q^2$ 具有精确负均值漂移 $\lim_{Q\to\infty} Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} = -c_\square \approx -3.264617$；同时对任意实数 $x > 0$，缩放圆盘 $C_x(q) := C(\sqrt{x/\pi}\, q)$ 复现完全相同的全进制 Weyl 转移 $\sum_{n < N} e(h b^n x) = \sum_{n < N} e(h C_x(b^n)/b^n) + O_{b,x}(|h|)$ 与 $D_4$ 同余式。""",

    r"""In the Gauss--Legendre / Salamin--Brent quadratic AGM tower $K_k = \Q(a_0, b_0, \dots, a_k, b_k)$ for $\pi$ ($\pi_k = (a_k+b_k)^2/(4t_k)$, $k \ge 1$), exact $2$-adic valuations force $[K_k : \Q] = 2^{k+1}$ with Weil height upper bound $h(\pi_k) \le C \cdot 2^k$, while varying $b_0 = \kappa' \in [0.6, 1]$ continuously maps the quadratic limit $\Pi(\kappa')$ onto an interval containing $[3, 4]$.""":
    r"""在面向 $\pi$ 的 Gauss--Legendre / Salamin--Brent 二次 AGM 塔 $K_k = \Q(a_0, b_0, \dots, a_k, b_k)$（$\pi_k = (a_k+b_k)^2/(4t_k)$，$k \ge 1$）中，精确 $2$-进赋值迫使 $[K_k : \Q] = 2^{k+1}$，且 Weil 高度满足上界 $h(\pi_k) \le C \cdot 2^k$；而连续改变 $b_0 = \kappa' \in [0.6, 1]$ 将二次极限 $\Pi(\kappa')$ 映至一个包含 $[3, 4]$ 的区间。""",

    r"""The regular paperfolding series $F_{\mathrm{PF}}(z) = \sum_{n=1}^\infty p_n z^n = \sum_{m=0}^\infty z^{2^m}/(1 - z^{4\cdot 2^m})$ is hypertranscendental over $\C(z)$ with natural boundary $|z| = 1$, and its value $F_{\mathrm{PF}}(1/2)$ obeys $\mu = 2$ and $\mu_2 = 1$; at $z = 1/2$, the ordinary power series diverges $p$-adically for every prime $p$ whereas the rational-function series converges $2$-adically (and diverges for odd $p$). Consequently, existing $D$-finite differential and Mahler value-independence frameworks lack a bridge relating $\pi$ and $F_{\mathrm{PF}}(1/2)$.""":
    r"""正则折纸生成级数 $F_{\mathrm{PF}}(z) = \sum_{n=1}^\infty p_n z^n = \sum_{m=0}^\infty z^{2^m}/(1 - z^{4\cdot 2^m})$ 在 $\C(z)$ 上是超超越的且以 $|z| = 1$ 为自然边界，其取值 $F_{\mathrm{PF}}(1/2)$ 满足 $\mu = 2$ 与 $\mu_2 = 1$；在 $z = 1/2$ 处，普通幂级数对每个素数 $p$ 均 $p$-进发散，而有理函数级数 $2$-进收敛（对奇素数 $p$ 仍发散）。因此，现有的 $D$-有限微分与 Mahler 值独立性框架均缺乏连接 $\pi$ 与 $F_{\mathrm{PF}}(1/2)$ 的桥梁。""",

    r"""Background and related work""":
    r"""背景与相关工作""",

    r"""Borel~\cite{borel1909} introduced normal numbers and proved that almost all real numbers are absolutely normal, while Weyl~\cite{weyl1916} characterized normality via exponential sums (see Kuipers and Niederreiter~\cite{kuipers-niederreiter1974} and Bugeaud~\cite{bugeaud2012} for modern treatments). On the Diophantine side, classical irrationality measures for $\pi$ progressed from Mahler~\cite{mahler1953} to Zeilberger and Zudilin~\cite{zeilberger-zudilin2020}, culminating in the 2026 separated-weight interpolation proofs of $\mu(\pi) = 2$~\cite{openai2026}, $\mu(\log r) = 2$ for rational $r > 0$ with $r \ne 1$~\cite{liu-jiang-zhang2026}, algebraic-logarithm irrationality exponents~\cite{chudnovsky2026a,chudnovsky2026b}, $\mu_b(\pi) = 1$~\cite{yu2026-baseb}, and the two-sided Ridout inequality for $\pi$~\cite{yu2026-ridout}, paralleling Roth's theorem~\cite{roth1955} and Ridout's $p$-adic extension~\cite{ridout1957,ridout1958} for algebraic irrationals (whose subword complexity was studied by Adamczewski and Bugeaud~\cite{adamczewski-bugeaud2007}). Normality nevertheless decouples orthogonally from rational approximation rates: Becher, Heiber, and Slaman~\cite{becher-heiber-slaman2014,becher-heiber-slaman2015} constructed a computable absolutely normal Liouville number and analyzed the Borel hierarchy of normality, while Olsen~\cite{olsen2004} constructed full-dimension extremely non-normal sets and Hochman~\cite{hochman2026} recently established dense $\times b$-orbits for typical points of non-atomic zero-entropy $\times a$-invariant measures when $a$ and $b$ are multiplicatively independent---contrasting measure-theoretic typicality with the pointwise all-base non-density of Theorem~\ref{thm:all-base-barrier}.""":
    r"""Borel~\cite{borel1909} 引入了正规数并证明几乎所有实数都是绝对正规的，Weyl~\cite{weyl1916} 则用指数和刻画了正规性（现代论述见 Kuipers 与 Niederreiter~\cite{kuipers-niederreiter1974} 以及 Bugeaud~\cite{bugeaud2012}）。在丢番图一侧，$\pi$ 的经典无理度量从 Mahler~\cite{mahler1953} 演进至 Zeilberger 与 Zudilin~\cite{zeilberger-zudilin2020}，并在 2026 年的分离权插值方法中达到顶点，相继证明了 $\mu(\pi) = 2$~\cite{openai2026}、满足 $r \ne 1$ 的正有理数 $r > 0$ 的 $\mu(\log r) = 2$~\cite{liu-jiang-zhang2026}、代数数对数的无理指数~\cite{chudnovsky2026a,chudnovsky2026b}、$\mu_b(\pi) = 1$~\cite{yu2026-baseb} 以及 $\pi$ 的双边 Ridout 不等式~\cite{yu2026-ridout}，与代数无理数上的 Roth 定理~\cite{roth1955} 和 Ridout 的 $p$-进推广~\cite{ridout1957,ridout1958} 遥相呼应（后者的子词复杂度由 Adamczewski 与 Bugeaud~\cite{adamczewski-bugeaud2007} 研究）。然而正规性与有理逼近速率呈正交解耦：Becher、Heiber 与 Slaman~\cite{becher-heiber-slaman2014,becher-heiber-slaman2015} 构造了可计算的绝对正规 Liouville 数并分析了正规性的 Borel 层次，Olsen~\cite{olsen2004} 构造了满维极端非正规集，而 Hochman~\cite{hochman2026} 近期证明当 $a$ 与 $b$ 乘法无关时，非原子零熵 $\times a$-不变测度的典型点具有稠密 $\times b$-轨道——这与定理~\ref{thm:all-base-barrier} 的逐点全进制非稠密性形成鲜明对照。""",

    r"""On the analytic digit-extraction side, Bailey, Borwein, and Plouffe~\cite{bailey-borwein-plouffe1997} discovered the hexadecimal BBP formula for $\pi$ (alongside hexadecimal zero-relations cataloged in Bailey~\cite{bailey2023}), and Bailey and Crandall~\cite{bailey-crandall2001,bailey-crandall2002} formulated Hypothesis~A linking normality to equidistribution of non-autonomous BBP orbits; Rabinowitz and Wagon~\cite{rabinowitz-wagon1995} popularized the Euler--Beta spigot series~\eqref{eq:euler-beta-def}. For prime-component exponential sums, Weil's curve bound~\cite{weil1948} handles regular arguments of rational functions whereas BBP prime phases arise solely at pole classes; Bourgain and Chang~\cite{bourgain-chang2006} proved power savings for incomplete exponential sums over multiplicative subgroups modulo composite numbers with few prime factors, which powers Theorem~\ref{thm:multibase-equidist}. Our companion analytic barriers draw on classical Gauss circle discrepancy estimates of Sierpi\'nski~\cite{sierpinski1906}, Hardy~\cite{hardy1915}, Tsang~\cite{tsang1992}, Huxley~\cite{huxley2003}, and Iwaniec--Kowalski~\cite{iwaniec-kowalski2004} (with Vaaler's trigonometric majorants~\cite{vaaler1985}), AGM theory of Borwein and Borwein~\cite{borwein-borwein1987} and Brent~\cite{brent2020}, and Mahler transcendence theory from Kempner~\cite{kempner1916}, Mahler~\cite{mahler1932}, Baker~\cite{baker1966,baker1967}, and Nishioka~\cite{nishioka1996} to Adamczewski and Rivoal~\cite{adamczewski-rivoal2009}, Guo, Wen, and Wu~\cite{guo-wen-wu2014}, Adamczewski and Faverjon~\cite{adamczewski-faverjon2017,adamczewski-faverjon2026}, Dreyfus, Hardouin, and Roques~\cite{dreyfus-hardouin-roques2018}, Adamczewski, Dreyfus, and Hardouin~\cite{adamczewski-dreyfus-hardouin2021}, and motivic period theory~\cite{brown2017}. Finally, our self-contained potential-game engine in Section~\ref{sec:potential-game} builds on Schmidt's game~\cite{schmidt1966}, winning non-dense orbits of toral endomorphisms~\cite{broderick-fishman-kleinbock2011}, hyperplane absolute winning~\cite{broderick-fishman-kleinbock-reich-weiss2012}, the potential function game of Fishman, Simmons, and Urba\'nski~\cite[Appendix~C]{fishman-simmons-urbanski2018}, and winning algebraic approximation on curves~\cite{beresnevich-nesharim-yang2022}.""":
    r"""在解析数字提取一侧，Bailey、Borwein 与 Plouffe~\cite{bailey-borwein-plouffe1997} 发现了 $\pi$ 的十六进制 BBP 公式（伴随 Bailey~\cite{bailey2023} 编目整理的多类十六进制零关系），Bailey 与 Crandall~\cite{bailey-crandall2001,bailey-crandall2002} 提出假设~A 将正规性与非自治 BBP 轨道的等分布联系起来；Rabinowitz 与 Wagon~\cite{rabinowitz-wagon1995} 推广了 Euler--Beta 逐位提取级数~\eqref{eq:euler-beta-def}。在素数分量指数和方面，Weil 曲线界~\cite{weil1948} 处理有理函数的正则自变量，而 BBP 素数相位完全源自极点类；Bourgain 与 Chang~\cite{bourgain-chang2006} 证明了少数素因子合数模下乘法子群不完全指数和的幂次节省，成为定理~\ref{thm:multibase-equidist} 的核心驱动。我们的伴随解析障碍借鉴了 Sierpi\'nski~\cite{sierpinski1906}、Hardy~\cite{hardy1915}、Tsang~\cite{tsang1992}、Huxley~\cite{huxley2003} 与 Iwaniec--Kowalski~\cite{iwaniec-kowalski2004} 的经典 Gauss 圆盘偏差估计（配合 Vaaler 三角优函数~\cite{vaaler1985}）、Borwein 与 Borwein~\cite{borwein-borwein1987} 及 Brent~\cite{brent2020} 的 AGM 理论，以及从 Kempner~\cite{kempner1916}、Mahler~\cite{mahler1932}、Baker~\cite{baker1966,baker1967}、Nishioka~\cite{nishioka1996} 延展至 Adamczewski 与 Rivoal~\cite{adamczewski-rivoal2009}、Guo、Wen 与 Wu~\cite{guo-wen-wu2014}、Adamczewski 与 Faverjon~\cite{adamczewski-faverjon2017,adamczewski-faverjon2026}、Dreyfus、Hardouin 与 Roques~\cite{dreyfus-hardouin-roques2018}、Adamczewski、Dreyfus 与 Hardouin~\cite{adamczewski-dreyfus-hardouin2021} 及动机周期理论~\cite{brown2017} 的 Mahler 超越理论。最后，第~\ref{sec:potential-game} 节的自洽势博弈引擎建立在 Schmidt 博弈~\cite{schmidt1966}、环面自同态非稠密轨道的必胜性~\cite{broderick-fishman-kleinbock2011}、超平面绝对必胜性~\cite{broderick-fishman-kleinbock-reich-weiss2012}、Fishman、Simmons 与 Urba\'nski~\cite[Appendix~C]{fishman-simmons-urbanski2018} 的势函数博弈以及曲线上代数逼近的必胜性~\cite{beresnevich-nesharim-yang2022} 基础之上。""",

    r"""Left: exact discrete residues $5 S_K \bmod 5 \in \mathbb{F}_5$ across the block $K \in [5, 10)$ ($p = 5$, $\ell = 1$, $m = 2$) from Theorem~\ref{thm:euler-beta-crt}, staying flat at $(2, 2)$ ($S_0 \equiv 2$) on $d \in \{0, 1\}$, stepping through $(3, 2, 1)$ on the active transition $d \in \{2, 3, 4\}$, and closing onto $S_1 \equiv 1$ at $K = 10$. Right: pairwise-disjoint flat-plateau prime bands $\mathcal{P}_{N,\ell}^{(R)}$ above $2 K_b(n)+1$ and automatic disjointness of the base $2$ and base $3$ first-plateau bands.""":
    r"""左图：由定理~\ref{thm:euler-beta-crt} 给出的区块 $K \in [5, 10)$（$p = 5$、$\ell = 1$、$m = 2$）上的精确离散余数 $5 S_K \bmod 5 \in \mathbb{F}_5$，在 $d \in \{0, 1\}$ 上平坦保持于 $(2, 2)$（$S_0 \equiv 2$），随后在活跃过渡区 $d \in \{2, 3, 4\}$ 依次步进 $(3, 2, 1)$，并在 $K = 10$ 处闭合至 $S_1 \equiv 1$。右图：位于 $2 K_b(n)+1$ 上方的两两不交平坦平台素数频带 $\mathcal{P}_{N,\ell}^{(R)}$，以及进制 $2$ 与进制 $3$ 第一平台频带的自动不交性。""",

    r"""AI Disclosure""":
    r"""人工智能辅助说明""",

    r"""The author discloses that artificial intelligence systems assisted in developing the companion formalization and preparing this manuscript. Specifically, Google Gemini (Neon) and OpenAI's GPT-6.2 Astra assisted in deriving the reciprocity and potential-game arguments, checking the analytic countermodels and bibliographic metadata, drafting the Lean~4.36.0 proofs, and preparing the LaTeX exposition. Yin-Kai Yu formulated the research problem, directed the automated verification workflow, reviewed the manuscript with partial understanding of the technical details, and takes authorial responsibility for the work.""":
    r"""作者声明人工智能系统辅助了伴随形式化开发与本文撰写。具体而言，Google Gemini（Neon）与 OpenAI 的 GPT-6.2 Astra 协助推导了互反律与势博弈论证、核验了解析反例模型与文献元数据、起草了 Lean~4.36.0 证明并整理了 LaTeX 文本。Yin-Kai Yu 提出了研究问题，统筹了自动化验证流程，在部分理解技术细节的基础上审阅了全稿并承担作者责任。""",

    r"""Complete Multi-Scale Euler--Beta CRT Reciprocity""":
    r"""完备多尺度 Euler--Beta CRT 互反律""",

    r"""We establish the analytic convergence, denominator support, and complete modulo $p$ reciprocity law for the Euler--Beta series~\eqref{eq:euler-beta-def}.""":
    r"""本节建立 Euler--Beta 级数~\eqref{eq:euler-beta-def} 的解析收敛性、分母素数支撑集与完备模 $p$ 互反律。""",

    r"""Beta integral, double-factorial identity, and geometric tail""":
    r"""Beta 积分、双阶乘恒等式与几何余项""",

    r"""Let $(2n-1)!! := \prod_{j=0}^{n-1} (2j+1)$ denote the odd double factorial (with $(-1)!! = 1$). Every term $t_k$ in~\eqref{eq:euler-beta-def} is positive with an odd denominator supported exclusively on odd primes at most $2k+1$, and $S_K$ approximates $\pi$ geometrically.""":
    r"""记 $(2n-1)!! := \prod_{j=0}^{n-1} (2j+1)$ 为奇数双阶乘（约定 $(-1)!! = 1$）。级数~\eqref{eq:euler-beta-def} 中的每一项 $t_k$ 皆为正数，其分母为仅由不超过 $2k+1$ 的奇素数支撑的奇数，且 $S_K$ 以几何速率逼近 $\pi$。""",

    r"""Analytic and arithmetic basics of the Euler--Beta series""":
    r"""Euler--Beta 级数的解析与算术基础""",

    r"""For every integer $k \ge 0$ and every $K \ge 0$:""":
    r"""对任意整数 $k \ge 0$ 与 $K \ge 0$：""",

    r"""$t_k = \dfrac{2\, k!}{(2k+1)!!}$, the reduced denominator of $t_k$ is odd, and every prime $p \mid \operatorname{den}(t_k)$ satisfies $p \ne 2$ and $p \le 2k + 1$.""":
    r"""$t_k = \dfrac{2\, k!}{(2k+1)!!}$，$t_k$ 的既约分母为奇数，且每个素因子 $p \mid \operatorname{den}(t_k)$ 均满足 $p \ne 2$ 与 $p \le 2k + 1$。""",

    r"""$t_k = 2 \int_0^1 \bigl(\frac{1 - t^2}{2}\bigr)^k \, dt$, and the remainder satisfies""":
    r"""$t_k = 2 \int_0^1 \bigl(\frac{1 - t^2}{2}\bigr)^k \, dt$，且余项满足""",

    r"""In particular, $\sum_{k=0}^\infty t_k = \pi$.""":
    r"""特别地，$\sum_{k=0}^\infty t_k = \pi$。""",

    r"""For~(1), induction on $k$ gives $(2k)! = 2^k k!\, (2k-1)!!$, so $\binom{2k}{k} = (2k)!/(k!)^2 = 2^k (2k-1)!! / k!$. Substituting into~\eqref{eq:euler-beta-def} cancels $2^k$ and yields $t_k = 2\, k! / (2k+1)!!$. Since $(2k+1)!!$ is an odd product of factors at most $2k+1$, the reduced denominator of $t_k$ divides $(2k+1)!!$, proving both oddness and $p \le 2k+1$.""":
    r"""对于~(1)，对 $k$ 归纳可得 $(2k)! = 2^k k!\, (2k-1)!!$，故 $\binom{2k}{k} = (2k)!/(k!)^2 = 2^k (2k-1)!! / k!$。代入~\eqref{eq:euler-beta-def} 约去 $2^k$ 即得 $t_k = 2\, k! / (2k+1)!!$。因 $(2k+1)!!$ 是不超过 $2k+1$ 的奇数乘积，故 $t_k$ 的既约分母整除 $(2k+1)!!$，从而同时证得奇数性与 $p \le 2k+1$。""",

    r"""For~(2), set $I_k := \int_0^1 (1 - t^2)^k \, dt$. Integration by parts on $I_{k+1} = \int_0^1 (1 - t^2)(1 - t^2)^k\, dt$ gives $(2k+3) I_{k+1} = (2k+2) I_k$ with $I_0 = 1$, whence $I_k = 2^k k! / (2k+1)!!$ and $2 \cdot 2^{-k} I_k = 2\, k! / (2k+1)!! = t_k$. Summing the finite geometric progression with ratio $r(t) = (1 - t^2)/2 \in [0, 1/2]$ uses $1 - r(t) = (1 + t^2)/2$:""":
    r"""对于~(2)，令 $I_k := \int_0^1 (1 - t^2)^k \, dt$。对 $I_{k+1} = \int_0^1 (1 - t^2)(1 - t^2)^k\, dt$ 分部积分得 $(2k+3) I_{k+1} = (2k+2) I_k$ 且 $I_0 = 1$，由此 $I_k = 2^k k! / (2k+1)!!$ 且 $2 \cdot 2^{-k} I_k = 2\, k! / (2k+1)!! = t_k$。对公比 $r(t) = (1 - t^2)/2 \in [0, 1/2]$ 的有限等比级数求和并利用 $1 - r(t) = (1 + t^2)/2$ 得：""",

    r"""Integrating over $t \in [0, 1]$ and using $\int_0^1 \frac{4}{1 + t^2}\, dt = 4 \arctan 1 = \pi$ gives the integral identity in~\eqref{eq:eb-remainder}. The integrand is continuous, nonnegative on $[0, 1]$, and strictly positive at $t = 0$, giving $\pi - S_K > 0$; meanwhile $r(t) \le 1/2$ and $1 + t^2 \ge 1$ yield $\pi - S_K \le 4 (1/2)^{K+1} = 2 / 2^K$, whence $\sum_{k=0}^\infty t_k = \pi$.""":
    r"""在 $t \in [0, 1]$ 上积分并利用 $\int_0^1 \frac{4}{1 + t^2}\, dt = 4 \arctan 1 = \pi$ 即得~\eqref{eq:eb-remainder} 中的积分恒等式。被积函数在 $[0, 1]$ 上连续非负且在 $t = 0$ 处严格为正，故 $\pi - S_K > 0$；同时 $r(t) \le 1/2$ 与 $1 + t^2 \ge 1$ 给出 $\pi - S_K \le 4 (1/2)^{K+1} = 2 / 2^K$，从而 $\sum_{k=0}^\infty t_k = \pi$。""",

    r"""Complete modulo \texorpdfstring{$p$}{p} reciprocity and prime-crossing transitions""":
    r"""完备模 $p$ 互反律与跨素数过渡""",

    r"""Fix an odd prime $p$ and write $m = (p-1)/2$. For a rational number $x \in \Z_{(p)}$ (meaning $p \nmid \operatorname{den}(x)$), its reduction modulo $p$ in $\Z/p\Z$ respects addition and multiplication. The key mechanism behind Theorem~\ref{thm:euler-beta-crt} is that within each length $p$ block $k = u p + r$ ($0 \le r < p$) with $2u + 1 < p$, the prime $p$ first enters the denominator of $t_k$ at the midpoint $r = m$ and thereafter propagates by an elementary rational recurrence.""":
    r"""固定奇素数 $p$ 并记 $m = (p-1)/2$。对有理数 $x \in \Z_{(p)}$（即 $p \nmid \operatorname{den}(x)$），它在 $\Z/p\Z$ 中的模 $p$ 约化保持加法与乘法。定理~\ref{thm:euler-beta-crt} 背后的核心机制在于：在满足 $2u + 1 < p$ 的每个长度 $p$ 块 $k = u p + r$（$0 \le r < p$）内，素数 $p$ 恰好在中点 $r = m$ 处首次进入 $t_k$ 的分母，随后按一条初等有理递推式向前传播。""",

    r"""Block structure of $t_{u p + r}$ modulo $p$""":
    r"""$t_{u p + r}$ 模 $p$ 的块结构""",

    r"""Let $p$ be an odd prime and $m = (p-1)/2$.""":
    r"""设 $p$ 为奇素数，$m = (p-1)/2$。""",

    r"""\textbf{Flat half.} If $2u < p$ and $0 \le r < m$, then $t_{up + r} \in \Z_{(p)}$.""":
    r"""\textbf{平坦半区。} 若 $2u < p$ 且 $0 \le r < m$，则 $t_{up + r} \in \Z_{(p)}$。""",

    r"""\textbf{Pole birth.} If $2u + 1 < p$, then $p\, t_{up + m} \in \Z_{(p)}$ and""":
    r"""\textbf{极点诞生。} 若 $2u + 1 < p$，则 $p\, t_{up + m} \in \Z_{(p)}$ 且""",

    r"""\textbf{Active transition.} If $2u + 1 < p$ and $0 \le j \le m$, then $p\, t_{up + m + j} \in \Z_{(p)}$ and""":
    r"""\textbf{活跃过渡。} 若 $2u + 1 < p$ 且 $0 \le j \le m$，则 $p\, t_{up + m + j} \in \Z_{(p)}$ 且""",

    r"""\textbf{Block closure.} If $2u + 1 < p$, then $p \sum_{r=0}^{p-1} t_{up+r} \in \Z_{(p)}$ and""":
    r"""\textbf{整块闭合。} 若 $2u + 1 < p$，则 $p \sum_{r=0}^{p-1} t_{up+r} \in \Z_{(p)}$ 且""",

    r"""Write $k = u p + r$ ($0 \le r < p$). By Lemma~\ref{lem:eb-basics}(1), $t_k = 2\, k! / (2k+1)!!$ and $(2k+1)!!$ is the product of all odd integers up to $2k+1$.""":
    r"""记 $k = u p + r$（$0 \le r < p$）。由引理~\ref{lem:eb-basics}(1)，$t_k = 2\, k! / (2k+1)!!$ 且 $(2k+1)!!$ 是不超过 $2k+1$ 的所有奇数之积。""",

    r"""For~(1), if $2u < p$ and $r < m$, then $2k+1 = 2up + (2r+1)$ with $2r+1 < p$. Every odd multiple of $p$ in $[1, 2k+1]$ has the form $(2a+1)p$ with $0 \le a < u$, and there are exactly $u$ such odd multiples (each strictly less than $p^2$ since $2u < p$), so $v_p((2k+1)!!) = u$. On the other hand, $k! = (up + r)!$ contains the $u$ multiples $p, 2p, \dots, up$ ($u < p$), giving $v_p(k!) = u$. Thus $v_p(t_k) = v_p(k!) - v_p((2k+1)!!) = 0$, proving $t_{up+r} \in \Z_{(p)}$.""":
    r"""对于~(1)，若 $2u < p$ 且 $r < m$，则 $2k+1 = 2up + (2r+1)$ 且 $2r+1 < p$。区间 $[1, 2k+1]$ 中 $p$ 的所有奇数倍均形如 $(2a+1)p$（$0 \le a < u$），恰有 $u$ 个（且因 $2u < p$ 皆严格小于 $p^2$），故 $v_p((2k+1)!!) = u$。另一方面，$k! = (up + r)!$ 含 $p, 2p, \dots, up$ 这 $u$ 个倍数（$u < p$），故 $v_p(k!) = u$。于是 $v_p(t_k) = v_p(k!) - v_p((2k+1)!!) = 0$，证得 $t_{up+r} \in \Z_{(p)}$。""",

    r"""For~(2), suppose $2u + 1 < p$, so $u < m$ and $t_u \in \Z_{(p)}$ by Lemma~\ref{lem:eb-basics}(1). At $k = u p + m$, we have $2k + 1 = (2u+1)p$ and $k < (u+1)p < p^2$. Counting multiples of $p$ in $k!$ gives $v_p(k!) = u$, while the odd multiples of $p$ in $[1, (2u+1)p]$ are $p, 3p, \dots, (2u+1)p$, giving $v_p((2k+1)!!) = u + 1$ (none divisible by $p^2$ since $2u+1 < p$). Thus $p\, t_{up+m} \in \Z_{(p)}$. To evaluate its residue modulo $p$, write""":
    r"""对于~(2)，设 $2u + 1 < p$，则 $u < m$，从而由引理~\ref{lem:eb-basics}(1) 知 $t_u \in \Z_{(p)}$。当 $k = u p + m$ 时，有 $2k + 1 = (2u+1)p$ 且 $k < (u+1)p < p^2$。统计 $k!$ 中 $p$ 的倍数得 $v_p(k!) = u$，而 $[1, (2u+1)p]$ 中 $p$ 的奇数倍为 $p, 3p, \dots, (2u+1)p$，得 $v_p((2k+1)!!) = u + 1$（因 $2u+1 < p$ 均不被 $p^2$ 整除）。故 $p\, t_{up+m} \in \Z_{(p)}$。为求其模 $p$ 余数，写""",

    r"""By Wilson's theorem $(p-1)! \equiv -1 \pmod p$, for every $q < p$ we have $\frac{(qp)!}{p^q q!} = \prod_{a=0}^{q-1}\prod_{b=1}^{p-1}(ap + b) \equiv (-1)^q \pmod p$. Therefore""":
    r"""由 Wilson 定理 $(p-1)! \equiv -1 \pmod p$，对任意 $q < p$ 均有 $\frac{(qp)!}{p^q q!} = \prod_{a=0}^{q-1}\prod_{b=1}^{p-1}(ap + b) \equiv (-1)^q \pmod p$。因此""",

    r"""Using Fermat's theorem $2^{up+m+1} \equiv 2^{u+1}\cdot 2^m \pmod p$ and Euler's criterion $2^m \equiv \bigl(\frac{2}{p}\bigr) \pmod p$, together with $(p-1)! = \prod_{b=1}^m b(p-b) \equiv (-1)^m (m!)^2 \equiv -1 \pmod p$ (so $-(m!)^2 \equiv (-1)^m = \bigl(\frac{-1}{p}\bigr) \pmod p$), we obtain""":
    r"""利用 Fermat 小定理 $2^{up+m+1} \equiv 2^{u+1}\cdot 2^m \pmod p$、Euler 判别法 $2^m \equiv \bigl(\frac{2}{p}\bigr) \pmod p$，以及 $(p-1)! = \prod_{b=1}^m b(p-b) \equiv (-1)^m (m!)^2 \equiv -1 \pmod p$（故 $-(m!)^2 \equiv (-1)^m = \bigl(\frac{-1}{p}\bigr) \pmod p$），即得""",

    r"""establishing~\eqref{eq:pole-birth}.""":
    r"""这就证得了~\eqref{eq:pole-birth}。""",

    r"""For~(3), proceed by induction on $0 \le j \le m$. The base case $j = 0$ is~\eqref{eq:pole-birth}. For $1 \le j \le m$, Lemma~\ref{lem:eb-basics}(1) gives the exact one-step ratio $t_{k+1}/t_k = (k+1)/(2k+3)$. Applying this at $k = u p + m + j - 1$ gives $2k + 3 = (2u+1)p + 2j$, which is coprime to $p$ because $1 \le j \le m < p/2$. Hence $p\, t_{up+m+j} \in \Z_{(p)}$ and, modulo $p$, using $2m = p - 1 \equiv -1 \pmod p$,""":
    r"""对于~(3)，对 $0 \le j \le m$ 施归纳法。奠基情形 $j = 0$ 即为~\eqref{eq:pole-birth}。当 $1 \le j \le m$ 时，引理~\ref{lem:eb-basics}(1) 给出精确单步比 $t_{k+1}/t_k = (k+1)/(2k+3)$。代入 $k = u p + m + j - 1$ 得 $2k + 3 = (2u+1)p + 2j$，因 $1 \le j \le m < p/2$ 故与 $p$ 互素。由此 $p\, t_{up+m+j} \in \Z_{(p)}$，且在模 $p$ 下利用 $2m = p - 1 \equiv -1 \pmod p$ 有""",

    r"""Multiplying this factor against $\binom{m}{j-1}(-1/2)^{j-1}$ yields $\binom{m}{j}(-1/2)^j$, proving~\eqref{eq:active-step}.""":
    r"""将此因子乘以 $\binom{m}{j-1}(-1/2)^{j-1}$ 即得 $\binom{m}{j}(-1/2)^j$，从而证得~\eqref{eq:active-step}。""",

    r"""For~(4), split $\sum_{r=0}^{p-1} t_{up+r}$ into $0 \le r < m$ and $r = m + j$ ($0 \le j \le m$). Every flat term $t_{up+r}$ ($0 \le r < m$) lies in $\Z_{(p)}$ by~(1), so $p\, t_{up+r} \equiv 0 \pmod p$. Summing~\eqref{eq:active-step} over $0 \le j \le m$ by the binomial theorem and Euler's criterion yields""":
    r"""对于~(4)，将 $\sum_{r=0}^{p-1} t_{up+r}$ 拆为 $0 \le r < m$ 与 $r = m + j$（$0 \le j \le m$）两部分。由~(1)，每个平坦项 $t_{up+r}$（$0 \le r < m$）均在 $\Z_{(p)}$ 中，故 $p\, t_{up+r} \equiv 0 \pmod p$。由二项式定理与 Euler 判别法对~\eqref{eq:active-step} 关于 $0 \le j \le m$ 求和得""",

    r"""completing the proof.""":
    r"""证明完毕。""",

    r"""Proof of Theorem~\ref{thm:euler-beta-crt}""":
    r"""定理~\ref{thm:euler-beta-crt} 的证明""",

    r"""Write $K = \ell p + d$ with $0 \le d < p$. Because $2K + 1 < p^2$, every completed block index $0 \le u < \ell$ satisfies $2u + 1 \le 2(\ell - 1) + 1 < 2K/p < p$, so $t_u \in \Z_{(p)}$ and Lemma~\ref{lem:eb-block}(4) applies to every completed block $0 \le u < \ell$. Summing~\eqref{eq:block-closure} over $0 \le u < \ell$ gives $S_{\ell-1} \in \Z_{(p)}$ and""":
    r"""写 $K = \ell p + d$（$0 \le d < p$）。因为 $2K + 1 < p^2$，每个已完成块的下标 $0 \le u < \ell$ 满足 $2u + 1 \le 2(\ell - 1) + 1 < 2K/p < p$，故 $t_u \in \Z_{(p)}$ 且引理~\ref{lem:eb-block}(4) 适用于每个 $0 \le u < \ell$。对~\eqref{eq:block-closure} 关于 $0 \le u < \ell$ 求和得 $S_{\ell-1} \in \Z_{(p)}$ 且""",

    r"""If $0 \le d < m$ (flat plateau), we still have $2\ell \le 2K/p < p$, so Lemma~\ref{lem:eb-block}(1) gives $t_{\ell p + r} \in \Z_{(p)}$ and $p\, t_{\ell p + r} \equiv 0 \pmod p$ for all $0 \le r \le d$, proving~\eqref{eq:eb-flat}. If $m \le d \le p-1$ (active transition), then $2\ell p + p = 2(\ell p + m) + 1 \le 2K + 1 < p^2$, which forces $2\ell + 1 < p$ strictly. Hence $t_\ell \in \Z_{(p)}$ and Lemma~\ref{lem:eb-block}(1), (3) apply at $u = \ell$: the flat terms $0 \le r < m$ vanish modulo $p$ after multiplication by $p$, and summing~\eqref{eq:active-step} over $0 \le j \le d - m$ establishes~\eqref{eq:eb-active}. Finally, for $p - 1 \le K$ with $2K + 1 < 3p$: if $K = p - 1$, then $\ell = 0$, $d = p-1$, and~\eqref{eq:eb-active} evaluates at $t_0 = 2$ to $\bigl(\frac{-1}{p}\bigr)\cdot 2$; if $p \le K$ and $2K + 1 < 3p$, then $\ell = 1$ and $d < m$, so~\eqref{eq:eb-flat} gives $\bigl(\frac{-1}{p}\bigr) S_0 = 2\bigl(\frac{-1}{p}\bigr)$.""":
    r"""若 $0 \le d < m$（平坦平台），仍有 $2\ell \le 2K/p < p$，故由引理~\ref{lem:eb-block}(1) 对一切 $0 \le r \le d$ 有 $t_{\ell p + r} \in \Z_{(p)}$ 与 $p\, t_{\ell p + r} \equiv 0 \pmod p$，证得~\eqref{eq:eb-flat}。若 $m \le d \le p-1$（活跃过渡），则 $2\ell p + p = 2(\ell p + m) + 1 \le 2K + 1 < p^2$，严格迫使 $2\ell + 1 < p$。于是 $t_\ell \in \Z_{(p)}$ 且引理~\ref{lem:eb-block}(1)、(3) 适用于 $u = \ell$：平坦项 $0 \le r < m$ 乘以 $p$ 后模 $p$ 消失，而对~\eqref{eq:active-step} 关于 $0 \le j \le d - m$ 求和即建立~\eqref{eq:eb-active}。最后，对 $p - 1 \le K$ 且 $2K + 1 < 3p$：若 $K = p - 1$，则 $\ell = 0$、$d = p-1$，式~\eqref{eq:eb-active} 在 $t_0 = 2$ 处给出 $\bigl(\frac{-1}{p}\bigr)\cdot 2$；若 $p \le K$ 且 $2K + 1 < 3p$，则 $\ell = 1$ 且 $d < m$，由~\eqref{eq:eb-flat} 同样得到 $\bigl(\frac{-1}{p}\bigr) S_0 = 2\bigl(\frac{-1}{p}\bigr)$。""",

    r"""Boundary comparison with $\log 2$""":
    r"""与 $\log 2$ 的边界对比""",

    r"""At the $p \approx \sqrt{n}$ square-prime boundary ($M = p - 1$), the binary BBP head $H_n(\log 2) = \sum_{k=1}^n 2^{n-k}/k$ obeys $p H_{p^2-1}(\log 2) \equiv \sum_{k=1}^{p-1} 2^{-k}/k \equiv q_p(2) := (2^{p-1}-1)/p \pmod p$ (by expanding $(1 - 1/2)^p = 2^{-p}$ modulo $p^2$), vanishing precisely at Wieferich primes ($p = 1093, 3511, \dots$). By contrast, Theorem~\ref{thm:euler-beta-crt}(1) at the boundary $\ell = (p-1)/2$ gives $p S_K \equiv \bigl(\frac{-1}{p}\bigr) S_{(p-3)/2} \pmod p$, which vanishes already at $p = 13$ and $p = 31$ (where $q_p(2) \not\equiv 0 \pmod p$). Because this boundary zone contributes only $O(\sqrt{n})$ to the log-denominator, neither boundary invariant couples distinct large primes.""":
    r"""在 $p \approx \sqrt{n}$ 的平方素数边界（$M = p - 1$）处，$\log 2$ 的二进制 BBP 头部 $H_n(\log 2) = \sum_{k=1}^n 2^{n-k}/k$ 满足 $p H_{p^2-1}(\log 2) \equiv \sum_{k=1}^{p-1} 2^{-k}/k \equiv q_p(2) := (2^{p-1}-1)/p \pmod p$（由模 $p^2$ 展开 $(1 - 1/2)^p = 2^{-p}$ 得到），恰好在 Wieferich 素数（$p = 1093, 3511, \dots$）处消失。相比之下，定理~\ref{thm:euler-beta-crt}(1) 在边界 $\ell = (p-1)/2$ 处给出 $p S_K \equiv \bigl(\frac{-1}{p}\bigr) S_{(p-3)/2} \pmod p$，早在 $p = 13$ 与 $p = 31$ 处即已为零（而此处 $q_p(2) \not\equiv 0 \pmod p$）。由于这一边界带对对数分母的贡献仅为 $O(\sqrt{n})$，两种边界不变量均不能耦合不同的大素数。""",

    r"""CRT Unit-Lift Factorization and Multi-Base Equidistribution""":
    r"""CRT 单位提升分解与多进制等分布""",

    r"""We now build the exact algebraic bridge from Theorem~\ref{thm:euler-beta-crt} to Theorem~\ref{thm:multibase-equidist}: a cross-base CRT unit lift, disjointness of multi-scale and cross-base prime bands, a block-splitting bound, and a Hilbert--Gram conditional cancellation inequality.""":
    r"""本节构建从定理~\ref{thm:euler-beta-crt} 通向定理~\ref{thm:multibase-equidist} 的精确代数桥梁：跨进制 CRT 单位提升、多尺度与跨进制素数频带的不交性、分块平均界以及 Hilbert--Gram 条件相消不等式。""",

    r"""Cross-base CRT unit lift and disjoint plateau bands""":
    r"""跨进制 CRT 单位提升与不交平台频带""",

    r"""To apply a single composite exponential-sum estimate across prime components drawn from \emph{different} bases $b_1, \dots, b_s$ (such as $b_1 = 2$ and $b_2 = 3$), we lift the local base powers $b_i^n \bmod p_i$ simultaneously into a single unit $\gamma \in (\Z/Q\Z)^\times$.""":
    r"""为对取自\emph{不同}进制 $b_1, \dots, b_s$（例如 $b_1 = 2$ 与 $b_2 = 3$）的素数分量同时应用单个合数指数和估计，我们将局部进制幂 $b_i^n \bmod p_i$ 同步提升为单一单位 $\gamma \in (\Z/Q\Z)^\times$。""",

    r"""Cross-base CRT unit lift""":
    r"""跨进制 CRT 单位提升""",

    r"""Let $p_1, \dots, p_s$ be pairwise distinct primes, let $b_1, \dots, b_s \in \N$ satisfy $\gcd(b_i, p_i) = 1$, and let $A_1, \dots, A_s \in \Z$ satisfy $\gcd(A_i, p_i) = 1$. Set $Q := \prod_{i=1}^s p_i$. Then there exist integers $\gamma$ and $A$, both coprime to $Q$, such that for every $1 \le i \le s$:""":
    r"""设 $p_1, \dots, p_s$ 为两两不同的素数，$b_1, \dots, b_s \in \N$ 满足 $\gcd(b_i, p_i) = 1$，$A_1, \dots, A_s \in \Z$ 满足 $\gcd(A_i, p_i) = 1$。记 $Q := \prod_{i=1}^s p_i$。则存在均与 $Q$ 互素的整数 $\gamma$ 与 $A$，使得对每个 $1 \le i \le s$：""",

    r"""$\gamma \equiv b_i \pmod{p_i}$ and $\ord_{p_i}(\gamma) = \ord_{p_i}(b_i)$;""":
    r"""$\gamma \equiv b_i \pmod{p_i}$ 且 $\ord_{p_i}(\gamma) = \ord_{p_i}(b_i)$；""",

    r"""for every integer $n \ge 0$,""":
    r"""对任意整数 $n \ge 0$，""",

    r"""Put $M_i := Q / p_i = \prod_{j \ne i} p_j$. Since the primes $p_i$ are pairwise distinct, $\gcd(M_i, p_i) = 1$, so there exist integers $u_i$ with $M_i u_i \equiv 1 \pmod{p_i}$. Define""":
    r"""记 $M_i := Q / p_i = \prod_{j \ne i} p_j$。因素数 $p_i$ 两两不同，故 $\gcd(M_i, p_i) = 1$，存在整数 $u_i$ 满足 $M_i u_i \equiv 1 \pmod{p_i}$。定义""",

    r"""Modulo each $p_i$, every term $j \ne i$ has $p_i \mid M_j$, so $\gamma \equiv M_i u_i b_i \equiv b_i \pmod{p_i}$ and $A \equiv M_i A_i \pmod{p_i}$. Since $\gcd(b_i, p_i) = \gcd(M_i, p_i) = \gcd(A_i, p_i) = 1$, both $\gamma$ and $A$ are coprime to every prime divisor $p_i$ of $Q$, hence coprime to $Q$. The equality $\gamma \equiv b_i \pmod{p_i}$ yields $\ord_{p_i}(\gamma) = \ord_{p_i}(b_i)$ immediately. Finally, for every $n \ge 0$,""":
    r"""对每个模 $p_i$，凡 $j \ne i$ 皆有 $p_i \mid M_j$，故 $\gamma \equiv M_i u_i b_i \equiv b_i \pmod{p_i}$ 且 $A \equiv M_i A_i \pmod{p_i}$。由 $\gcd(b_i, p_i) = \gcd(M_i, p_i) = \gcd(A_i, p_i) = 1$ 知 $\gamma$ 与 $A$ 均与 $Q$ 的每个素因子 $p_i$ 互素，因而与 $Q$ 互素。同余式 $\gamma \equiv b_i \pmod{p_i}$ 直接推出 $\ord_{p_i}(\gamma) = \ord_{p_i}(b_i)$。最后，对每个 $n \ge 0$，""",

    r"""because $p_i \mid (\gamma^n - b_i^n)$. Exponentiating $2\pi\ii(\cdot)$ gives~\eqref{eq:crt-collapse}.""":
    r"""因为 $p_i \mid (\gamma^n - b_i^n)$。取指数 $2\pi\ii(\cdot)$ 即得~\eqref{eq:crt-collapse}。""",

    r"""Disjointness of multi-scale and cross-base plateau bands""":
    r"""多尺度与跨进制平台频带的不交性""",

    r"""For every integer $R \ge 1$ and every $1 \le \ell \le R$,""":
    r"""对任意整数 $R \ge 1$ 与任意 $1 \le \ell \le R$，""",

    r"""For every $N > 0$, $N < \frac{5}{6} N \frac{\log 3}{\log 2}$.""":
    r"""对任意 $N > 0$，有 $N < \frac{5}{6} N \frac{\log 3}{\log 2}$。""",

    r"""In~(1), cross-multiplying the first inequality reduces to $\ell/(4R) < 1/2$, which holds since $\ell \le R$ gives $\ell/(4R) \le 1/4$. The second holds because $\ell + 1/2 \le R + 1/2 = (2R+1)/2$. For the third, $\ell + 1/2 < (\ell + 1)(1 + \frac{1}{4R})$ holds already since $\ell + 1/2 < \ell + 1$. In~(2), $2^6 = 64 < 243 = 3^5$ gives $6\log 2 < 5\log 3$, i.e., $1 < \frac{5}{6}\frac{\log 3}{\log 2}$.""":
    r"""在~(1) 中，第一个不等式交叉相乘等价于 $\ell/(4R) < 1/2$，由 $\ell \le R$ 得 $\ell/(4R) \le 1/4$ 故成立。第二个不等式源于 $\ell + 1/2 \le R + 1/2 = (2R+1)/2$。至于第三个，因已有 $\ell + 1/2 < \ell + 1$，故 $\ell + 1/2 < (\ell + 1)(1 + \frac{1}{4R})$ 自然成立。在~(2) 中，$2^6 = 64 < 243 = 3^5$ 给出 $6\log 2 < 5\log 3$，即 $1 < \frac{5}{6}\frac{\log 3}{\log 2}$。""",

    r"""Block splitting, Gram cancellation, and proof of Theorem~\ref{thm:multibase-equidist}""":
    r"""分块剖分、Gram 相消与定理~\ref{thm:multibase-equidist} 的证明""",

    r"""We isolate the two elementary harmonic-analysis lemmas that turn blockwise exponential-sum savings into window-averaged and bin-conditioned cancellation.""":
    r"""我们先分离出两条初等调和分析引理，将逐块指数和节省转化为窗口平均与分箱条件相消。""",

    r"""Block-splitting window average""":
    r"""分块剖分窗口平均""",

    r"""Let $g : \N \to \C$ satisfy $|g(n)| \le 1$ for all $n$. Let $N, L, t \in \N$ with $L, t \ge 1$, and suppose $C \ge 0$ and $\varepsilon \in \R$ satisfy $\bigl|\sum_{n=a}^{a+t-1} g(n)\bigr| \le C t^{1-\varepsilon}$ for every $a$ with $N \le a$ and $a + t \le N + L$. Then""":
    r"""设 $g : \N \to \C$ 对所有 $n$ 满足 $|g(n)| \le 1$。设 $N, L, t \in \N$ 且 $L, t \ge 1$，又设 $C \ge 0$ 与 $\varepsilon \in \R$ 满足：对所有满足 $N \le a$ 且 $a + t \le N + L$ 的 $a$，均有 $\bigl|\sum_{n=a}^{a+t-1} g(n)\bigr| \le C t^{1-\varepsilon}$。则""",

    r"""Write $L = q t + r$ with $0 \le r < t$. Partition $[N, N + L)$ into $q$ consecutive blocks $[N + j t, N + (j+1)t)$ ($0 \le j < q$) plus a final tail of length $r < t$. By the triangle inequality,""":
    r"""写 $L = q t + r$（$0 \le r < t$）。将 $[N, N + L)$ 剖分为 $q$ 个连续块 $[N + j t, N + (j+1)t)$（$0 \le j < q$）及一段长度 $r < t$ 的尾部。由三角不等式得""",

    r"""Dividing by $L$ gives~\eqref{eq:block-split}.""":
    r"""两边同除以 $L$ 即得~\eqref{eq:block-split}。""",

    r"""Hilbert--Gram conditional cancellation""":
    r"""Hilbert--Gram 条件相消""",

    r"""Let $W \subset \N$ be a finite nonempty window, let $M \ge 1$, and let $f_1, \dots, f_M : \N \to \C$ satisfy $|f_p(n)| = 1$ for all $p, n$ and $\bigl|\mathbb{E}_{n \in W} f_p(n)\overline{f_q(n)}\bigr| \le \delta$ for all $p \ne q$ ($\delta \ge 0$).""":
    r"""设 $W \subset \N$ 为有限非空窗口，$M \ge 1$，并设 $f_1, \dots, f_M : \N \to \C$ 对所有 $p, n$ 满足 $|f_p(n)| = 1$ 且对一切 $p \ne q$ 满足 $\bigl|\mathbb{E}_{n \in W} f_p(n)\overline{f_q(n)}\bigr| \le \delta$（$\delta \ge 0$）。""",

    r"""For every weight $w : \N \to \C$,""":
    r"""对任意权函数 $w : \N \to \C$，""",

    r"""For every $J \ge 1$, every partition map $\mathrm{bin} : \N \to \{1, \dots, J\}$, and every $v : \N \to \C$ with $|v(n)| \le 1$,""":
    r"""对任意 $J \ge 1$、任意分箱映射 $\mathrm{bin} : \N \to \{1, \dots, J\}$ 及任意满足 $|v(n)| \le 1$ 的 $v : \N \to \C$，""",

    r"""For~(1), put $c_p := \mathbb{E}_{n \in W} w(n)\overline{f_p(n)}$ and $S := \sum_{p=1}^M |c_p|^2$. By Cauchy--Schwarz on $W$,""":
    r"""对于~(1)，令 $c_p := \mathbb{E}_{n \in W} w(n)\overline{f_p(n)}$ 与 $S := \sum_{p=1}^M |c_p|^2$。在 $W$ 上应用 Cauchy--Schwarz 不等式得""",

    r"""Expanding the second factor via $|f_p(n)| = 1$ and the pairwise bound $|\mathbb{E}_W f_p\overline{f_q}| \le \delta$ ($p \ne q$), and applying $\sum_{p \ne q} |c_p||c_q| \le (\sum_p |c_p|)^2 \le M S$, we obtain""":
    r"""利用 $|f_p(n)| = 1$ 与两两相关性界 $|\mathbb{E}_W f_p\overline{f_q}| \le \delta$（$p \ne q$）展开第二个因子，并结合 $\sum_{p \ne q} |c_p||c_q| \le (\sum_p |c_p|)^2 \le M S$，得到""",

    r"""Hence $S^2 \le (1 + M\delta) S \,\mathbb{E}_W |w|^2$, and dividing by $M S$ (trivial when $S = 0$) yields~\eqref{eq:gram-basic}.""":
    r"""从而 $S^2 \le (1 + M\delta) S \,\mathbb{E}_W |w|^2$，除以 $M S$（$S = 0$ 时平凡成立）即得~\eqref{eq:gram-basic}。""",

    r"""For~(2), apply Cauchy--Schwarz over $1 \le j \le J$ to bound $\bigl(\sum_{j=1}^J |u_{p,j}|\bigr)^2 \le J \sum_{j=1}^J |u_{p,j}|^2$, swap the sums over $p$ and $j$, and apply~\eqref{eq:gram-basic} to each $w_j(n) = \mathbf{1}_{\{\mathrm{bin}(n)=j\}} v(n)$:""":
    r"""对于~(2)，先对 $1 \le j \le J$ 用 Cauchy--Schwarz 估计 $\bigl(\sum_{j=1}^J |u_{p,j}|\bigr)^2 \le J \sum_{j=1}^J |u_{p,j}|^2$，交换 $p$ 与 $j$ 的求和次序，并对每个 $w_j(n) = \mathbf{1}_{\{\mathrm{bin}(n)=j\}} v(n)$ 应用~\eqref{eq:gram-basic}：""",

    r"""because the indicator functions partition $W$ and $|v(n)| \le 1$.""":
    r"""因指示函数构成 $W$ 的剖分且 $|v(n)| \le 1$。""",

    r"""Proof of Theorem~\ref{thm:multibase-equidist}""":
    r"""定理~\ref{thm:multibase-equidist} 的证明""",

    r"""First verify the zero-jump plateau formula on $W_N^{(R)} = [N, (1 + \frac{1}{4R})N) \cap \Z$. Fix any base $b \ge 2$, $1 \le \ell \le R$, and $p \in \mathcal{Q}_{N,\ell}^{(b,R)}$ as in~\eqref{eq:q-bands}. For $n \in W_N^{(R)}$ and large $N$, we have $A_b + 2\log_2 N - 1 \le K_b(n) \le (1 + \frac{1}{4R})A_b + 2\log_2(2N)$. Thus $\ell p \le A_b \le K_b(n)$, while""":
    r"""首先验证 $W_N^{(R)} = [N, (1 + \frac{1}{4R})N) \cap \Z$ 上的无跳变平台公式。固定任意进制 $b \ge 2$、$1 \le \ell \le R$ 及如~\eqref{eq:q-bands} 所述的 $p \in \mathcal{Q}_{N,\ell}^{(b,R)}$。当 $n \in W_N^{(R)}$ 且 $N$ 充分大时，有 $A_b + 2\log_2 N - 1 \le K_b(n) \le (1 + \frac{1}{4R})A_b + 2\log_2(2N)$。于是 $\ell p \le A_b \le K_b(n)$，同时""",

    r"""so $K_b(n) \in [\ell p, \ell p + (p-1)/2 - 1]$ throughout $n \in W_N^{(R)}$ (with $2K_b(n) + 1 < p^2$ for large $N$). By Lemma~\ref{lem:band-disjoint}(1), the bands $\mathcal{Q}_{N,\ell}^{(b,R)}$ ($1 \le \ell \le R$) are pairwise disjoint of positive width; discarding primes with $\ord_p(b) \le N^{1/3}$ removes only prime divisors of $\prod_{d \le N^{1/3}}(b^d - 1) = \exp(O_b(N^{2/3}))$, leaving $M_{b,R} \asymp_{b,R} N/\log N$ primes by the Prime Number Theorem. Since $S_{\ell-1} \in [2, \pi)$ is a fixed positive rational, choosing $N \ge N_0(b, R, |h|)$ guarantees $p \nmid b h\,\mathrm{num}(S_{\ell-1})\mathrm{den}(S_{\ell-1})$, so Theorem~\ref{thm:euler-beta-crt}(1) yields""":
    r"""故在整个窗口 $n \in W_N^{(R)}$ 上恒有 $K_b(n) \in [\ell p, \ell p + (p-1)/2 - 1]$（且当 $N$ 充分大时 $2K_b(n) + 1 < p^2$）。由引理~\ref{lem:band-disjoint}(1)，频带 $\mathcal{Q}_{N,\ell}^{(b,R)}$（$1 \le \ell \le R$）两两不交且宽度为正；剔除 $\ord_p(b) \le N^{1/3}$ 的素数仅移去 $\prod_{d \le N^{1/3}}(b^d - 1) = \exp(O_b(N^{2/3}))$ 的素因子，由素数定理仍保留 $M_{b,R} \asymp_{b,R} N/\log N$ 个素数。因 $S_{\ell-1} \in [2, \pi)$ 为固定正有理数，取 $N \ge N_0(b, R, |h|)$ 可保证 $p \nmid b h\,\mathrm{num}(S_{\ell-1})\mathrm{den}(S_{\ell-1})$，故定理~\ref{thm:euler-beta-crt}(1) 给出""",

    r"""We now prove~(2) directly. Given $(p_1, \dots, p_r)$ pairwise distinct with $p_i \in \mathcal{Q}_{N,\ell_i}^{(b_i, R)}$ and $\mathbf{h} \ne \mathbf{0}$, discard all indices with $h_i = 0$, leaving $1 \le s \le r$ active distinct primes $p_{i_1}, \dots, p_{i_s}$. By~\eqref{eq:zero-jump-phase} and Lemma~\ref{lem:crt-lift}, for $N \ge N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$,""":
    r"""现在直接证明~(2)。给定两两不同的素数 $(p_1, \dots, p_r)$（$p_i \in \mathcal{Q}_{N,\ell_i}^{(b_i, R)}$）及 $\mathbf{h} \ne \mathbf{0}$，舍去所有 $h_i = 0$ 的下标，剩下 $1 \le s \le r$ 个活跃互异素数 $p_{i_1}, \dots, p_{i_s}$。由~\eqref{eq:zero-jump-phase} 与引理~\ref{lem:crt-lift}，对 $N \ge N_0(\mathbf{b}, R, \|\mathbf{h}\|_\infty)$ 有""",

    r"""with $\gcd(A, Q) = \gcd(\gamma, Q) = 1$ and $\ord_{p_{i_a}}(\gamma) = \ord_{p_{i_a}}(b_{i_a}) > N^{1/3}$. Since $Q \ll_{\mathbf{b}} N^s \le N^r$, setting $\delta_r = 1/(5r)$ and block length $t = \lfloor N^{1/4}\rfloor$ satisfies $t > Q^{\delta_r}$ and $\ord_{p_{i_a}}(\gamma) > Q^{\delta_r}$ for large $N$. Applying Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} on each length $t$ subblock of $W_N^{(R)}$ (noting that shifting $n \mapsto n + a$ multiplies $A$ by the unit $\gamma^a \bmod Q$) yields $\bigl|\sum_{n=a}^{a+t-1} e_Q(A\gamma^n)\bigr| \ll t^{1 - \varepsilon_{\mathrm{BC}}(s, \delta_r)}$. Lemma~\ref{lem:block-split} on $W_N^{(R)}$ (length $L \asymp N/R$) then yields~\eqref{eq:cross-base} with $\eta_r := \min\bigl(1/2,\, \min_{1 \le s \le r} \frac{1}{4}\varepsilon_{\mathrm{BC}}(s, \frac{1}{5r})\bigr) > 0$. For $(b_1, b_2) = (2, 3)$ and $R = 1$, Lemma~\ref{lem:band-disjoint}(2) confirms $\mathcal{Q}_{N,1}^{(2,1)} \subset (\frac{5}{6}N, N]$ and $\mathcal{Q}_{N,1}^{(3,1)} \subset (\frac{5}{6}N\log_2 3, N\log_2 3]$ are disjoint.""":
    r"""其中 $\gcd(A, Q) = \gcd(\gamma, Q) = 1$ 且 $\ord_{p_{i_a}}(\gamma) = \ord_{p_{i_a}}(b_{i_a}) > N^{1/3}$。因 $Q \ll_{\mathbf{b}} N^s \le N^r$，取 $\delta_r = 1/(5r)$ 及块长 $t = \lfloor N^{1/4}\rfloor$ 即可在 $N$ 充分大时保证 $t > Q^{\delta_r}$ 与 $\ord_{p_{i_a}}(\gamma) > Q^{\delta_r}$。在 $W_N^{(R)}$ 的每个长度 $t$ 子块上应用 Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006}（注意平移 $n \mapsto n + a$ 仅将 $A$ 乘以单位 $\gamma^a \bmod Q$）得 $\bigl|\sum_{n=a}^{a+t-1} e_Q(A\gamma^n)\bigr| \ll t^{1 - \varepsilon_{\mathrm{BC}}(s, \delta_r)}$。再对 $W_N^{(R)}$（长度 $L \asymp N/R$）应用引理~\ref{lem:block-split} 即得~\eqref{eq:cross-base}，其中 $\eta_r := \min\bigl(1/2,\, \min_{1 \le s \le r} \frac{1}{4}\varepsilon_{\mathrm{BC}}(s, \frac{1}{5r})\bigr) > 0$。当 $(b_1, b_2) = (2, 3)$ 且 $R = 1$ 时，引理~\ref{lem:band-disjoint}(2) 确认 $\mathcal{Q}_{N,1}^{(2,1)} \subset (\frac{5}{6}N, N]$ 与 $\mathcal{Q}_{N,1}^{(3,1)} \subset (\frac{5}{6}N\log_2 3, N\log_2 3]$ 不交。""",

    r"""For~(1), put $f_p(n) := e(h X_{p,n}^{(b)})$ for $p \in \mathcal{Q}_N^{(b,R)}$. For distinct $p, q \in \mathcal{Q}_N^{(b,R)}$, $Q = pq \le A_b^2 = (\log_2 b)^2 N^2$, so for $N \ge N_0(b, R, |h|)$ we have $Q^{1/12} < t = \lfloor N^{1/4}\rfloor < N^{1/3} < \min(\ord_p(b), \ord_q(b))$. Applying Lemma~\ref{lem:crt-lift} (with $s = 2$, $b_1 = b_2 = b$), Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} at $(2, 1/12)$, and Lemma~\ref{lem:block-split} (with $L \asymp N/R$) gives $|\mathbb{E}_{W_N^{(R)}} f_p \overline{f_q}| \ll N^{-\eta} + R N^{-3/4} \ll R N^{-\eta}$ where $\eta := \min(3/4, \frac{1}{4}\varepsilon_{\mathrm{BC}}(2, 1/12)) > 0$ is absolute. Applying Lemma~\ref{lem:gram}(2) with $v(n) = e(h E_{b,n})$ and $\mathrm{bin}(n) = j \iff U_n^{(b)} \in I_j$ proves~\eqref{eq:one-prime-del}.""":
    r"""对于~(1)，对 $p \in \mathcal{Q}_N^{(b,R)}$ 令 $f_p(n) := e(h X_{p,n}^{(b)})$。对任意互异 $p, q \in \mathcal{Q}_N^{(b,R)}$，有 $Q = pq \le A_b^2 = (\log_2 b)^2 N^2$，故对 $N \ge N_0(b, R, |h|)$ 有 $Q^{1/12} < t = \lfloor N^{1/4}\rfloor < N^{1/3} < \min(\ord_p(b), \ord_q(b))$。结合引理~\ref{lem:crt-lift}（$s = 2$，$b_1 = b_2 = b$）、参数 $(2, 1/12)$ 下的 Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} 以及引理~\ref{lem:block-split}（$L \asymp N/R$），得 $|\mathbb{E}_{W_N^{(R)}} f_p \overline{f_q}| \ll N^{-\eta} + R N^{-3/4} \ll R N^{-\eta}$，其中 $\eta := \min(3/4, \frac{1}{4}\varepsilon_{\mathrm{BC}}(2, 1/12)) > 0$ 为绝对常数。取 $v(n) = e(h E_{b,n})$ 与 $\mathrm{bin}(n) = j \iff U_n^{(b)} \in I_j$ 应用引理~\ref{lem:gram}(2) 即证得~\eqref{eq:one-prime-del}。""",

    r"""Hexadecimal BBP Structure and the Odd-Denominator Zero-Relation""":
    r"""十六进制 BBP 结构与奇分母零关系""",

    r"""We now turn to the classical hexadecimal BBP series~\cite{bailey-borwein-plouffe1997}, establishing its integral identity, resultant coprimality, exact non-autonomous shift conjugacy, and modulo $8$ four-character splitting, which produces the odd-denominator finite zero-relation $Z_n$ of Theorem~\ref{thm:intact-barriers}(1).""":
    r"""本节转向经典的十六进制 BBP 级数~\cite{bailey-borwein-plouffe1997}，建立其积分恒等式、结式互素性、精确非自治移位共轭以及模 $8$ 四特征分解，由此构造定理~\ref{thm:intact-barriers}(1) 中的奇分母有限零关系 $Z_n$。""",

    r"""BBP integral, resultant coprimality, and shift conjugacy""":
    r"""BBP 积分、结式互素性与移位共轭""",

    r"""Define the rational BBP summand, partial head, and analytic tail for $k, n \ge 0$ by""":
    r"""对 $k, n \ge 0$ 定义有理 BBP 通项、部分头部与解析尾部为""",

    r"""Define also the Bailey--Crandall~\cite{bailey-crandall2001} non-autonomous orbit $x_0(y) := \{y\}$, $x_{n+1}(y) := \{16 x_n(y) + a(n)\}$ ($n \ge 0$).""":
    r"""同时定义 Bailey--Crandall~\cite{bailey-crandall2001} 非自治轨道 $x_0(y) := \{y\}$、$x_{n+1}(y) := \{16 x_n(y) + a(n)\}$（$n \ge 0$）。""",

    r"""Hexadecimal BBP formula, resultant coprimality, and shift conjugacy""":
    r"""十六进制 BBP 公式、结式互素性与移位共轭""",

    r"""For all integers $k, n \ge 0$ and every real $y \in \R$:""":
    r"""对一切整数 $k, n \ge 0$ 及任意实数 $y \in \R$：""",

    r"""Writing $P(k) := 120 k^2 + 151 k + 47$ and $V(k) := (8k+1)(2k+1)(8k+5)(4k+3)$, we have $a(k) = P(k)/V(k)$, $0 < a(k) < 15/(8k+1)^2$, and odd reduced denominators for $a(k)$ and $H_n$. Moreover, for every prime $p \ge 7$, $\gcd(P(k), V(k))$ is coprime to $p$.""":
    r"""记 $P(k) := 120 k^2 + 151 k + 47$ 与 $V(k) := (8k+1)(2k+1)(8k+5)(4k+3)$，则 $a(k) = P(k)/V(k)$、$0 < a(k) < 15/(8k+1)^2$，且 $a(k)$ 与 $H_n$ 的既约分母均为奇数。此外，对每个素数 $p \ge 7$，$\gcd(P(k), V(k))$ 均与 $p$ 互素。""",

    r"""Setting $B(u) := 4 - 2 u^3 - u^4 - u^5$, we have $a(k)/16^k = \int_0^1 B(u)(u^8/16)^k\, du$,""":
    r"""记 $B(u) := 4 - 2 u^3 - u^4 - u^5$，则 $a(k)/16^k = \int_0^1 B(u)(u^8/16)^k\, du$，""",

    r"""$H_n + \tau_n = 16^n \pi$, with $0 < \tau_n < 1/(8n+9)^2$, and the non-autonomous BBP orbit obeys the exact shift conjugacy""":
    r"""$H_n + \tau_n = 16^n \pi$，其中 $0 < \tau_n < 1/(8n+9)^2$，且非自治 BBP 轨道服从精确移位共轭""",

    r"""For~(1), clearing common denominators in~\eqref{eq:bbp-def} using $2/(8k+4) = 1/(4k+2)$ and factoring $1/2$ out of $8k+4$ and $8k+6$ yields $a(k) = P(k)/V(k)$ with odd denominator $V(k)$, so $\operatorname{den}(a(k))$ is odd; since $H_{n+1} = 16 H_n + a(n+1)$, $\operatorname{den}(H_n)$ is odd by induction. Because $P(k), V(k) > 0$ and direct expansion gives the polynomial identity""":
    r"""对于~(1)，在~\eqref{eq:bbp-def} 中用 $2/(8k+4) = 1/(4k+2)$ 通分并从 $8k+4$ 与 $8k+6$ 中提取因子 $1/2$，即得 $a(k) = P(k)/V(k)$，其中分母 $V(k)$ 为奇数，故 $\operatorname{den}(a(k))$ 为奇数；由递推 $H_{n+1} = 16 H_n + a(n+1)$ 归纳知 $\operatorname{den}(H_n)$ 亦为奇数。因 $P(k), V(k) > 0$ 且直接展开给出多项式恒等式""",

    r"""dividing by $V(k)(8k+1)^2$ yields $0 < a(k) < 15/(8k+1)^2$ for every $k \ge 0$. For any linear factor $c k + d$ of $V(k)$, eliminating $k$ gives $\Res(P, ck+d) = 120 d^2 - 151 c d + 47 c^2$, which evaluates at $(8,1), (2,1), (8,5), (4,3)$ to $1920 = 2^7\cdot 3\cdot 5$, $6$, $-32$, and $20$. Every resultant is $\{2, 3, 5\}$-smooth, so no prime $p \ge 7$ divides both $P(k)$ and $V(k)$.""":
    r"""两端除以 $V(k)(8k+1)^2$ 即得对一切 $k \ge 0$ 有 $0 < a(k) < 15/(8k+1)^2$。对 $V(k)$ 的任一线性因子 $c k + d$，消去 $k$ 得结式 $\Res(P, ck+d) = 120 d^2 - 151 c d + 47 c^2$，在 $(8,1), (2,1), (8,5), (4,3)$ 处分别取值为 $1920 = 2^7\cdot 3\cdot 5$、$6$、$-32$ 与 $20$。所有结式均为 $\{2, 3, 5\}$-光滑数，故不存在素数 $p \ge 7$ 同时整除 $P(k)$ 与 $V(k)$。""",

    r"""For~(2), integrating $\int_0^1 u^m\, du = 1/(m+1)$ termwise on $B(u)(u^8/16)^k$ reproduces $a(k)/16^k$. Factoring""":
    r"""对于~(2)，对 $B(u)(u^8/16)^k$ 逐项积分 $\int_0^1 u^m\, du = 1/(m+1)$ 即还原 $a(k)/16^k$。因式分解""",

    r"""reduces the integrand cleanly to""":
    r"""将被积函数简洁地化简为""",

    r"""An explicit antiderivative on $[0, 1]$ is $4\arctan(u - 1) - 2\log(u^2 - 2u + 2) + 2\log(2 - u^2)$, whose difference between $u = 1$ and $u = 0$ equals $(0 - 0 + 0) - (-\pi - 2\log 2 + 2\log 2) = \pi$. Subtracting the geometric partial sum leaves $\int_0^1 \frac{B(u)}{1 - u^8/16}(u^8/16)^n\, du$, bounded in magnitude by $(16/15)\cdot 4 \cdot 16^{-n} < 5/16^n$, proving $\sum_{k=0}^\infty a(k)/16^k = \pi$.""":
    r"""它在 $[0, 1]$ 上的显式原函数为 $4\arctan(u - 1) - 2\log(u^2 - 2u + 2) + 2\log(2 - u^2)$，在 $u = 1$ 与 $u = 0$ 处之差为 $(0 - 0 + 0) - (-\pi - 2\log 2 + 2\log 2) = \pi$。减去等比部分和后余项为 $\int_0^1 \frac{B(u)}{1 - u^8/16}(u^8/16)^n\, du$，其绝对值不超过 $(16/15)\cdot 4 \cdot 16^{-n} < 5/16^n$，从而证得 $\sum_{k=0}^\infty a(k)/16^k = \pi$。""",

    r"""For~(3), multiplying $\pi = \sum_{k=0}^n a(k)/16^k + 16^{-n}\tau_n$ by $16^n$ gives $H_n + \tau_n = 16^n\pi$. By~(1), $a(n+1+j) < 15/(8n+9)^2$ for all $j \ge 0$, so $0 < \tau_n < \frac{15}{(8n+9)^2}\sum_{j=0}^\infty 16^{-(j+1)} = \frac{1}{(8n+9)^2}$. Finally, induction on $n$ gives $x_{n+1}(y) = \{16^{n+1} y + H_n\}$ because $\{16\{z\} + r\} = \{16 z + r\}$ for $z, r \in \R$ and $H_{n+1} = 16 H_n + a(n+1)$; substituting $H_n = 16^n\pi - \tau_n = 16^{n+1}(\pi/16) - \tau_n$ yields~\eqref{eq:bbp-conj}.""":
    r"""对于~(3)，将 $\pi = \sum_{k=0}^n a(k)/16^k + 16^{-n}\tau_n$ 乘以 $16^n$ 得 $H_n + \tau_n = 16^n\pi$。由~(1) 知对一切 $j \ge 0$ 有 $a(n+1+j) < 15/(8n+9)^2$，故 $0 < \tau_n < \frac{15}{(8n+9)^2}\sum_{j=0}^\infty 16^{-(j+1)} = \frac{1}{(8n+9)^2}$。最后，利用对 $z, r \in \R$ 成立的 $\{16\{z\} + r\} = \{16 z + r\}$ 与 $H_{n+1} = 16 H_n + a(n+1)$ 对 $n$ 归纳得 $x_{n+1}(y) = \{16^{n+1} y + H_n\}$；代入 $H_n = 16^n\pi - \tau_n = 16^{n+1}(\pi/16) - \tau_n$ 即得~\eqref{eq:bbp-conj}。""",

    r"""Algebraic invariants and four-pole linear independence""":
    r"""代数不变量与四极点线性无关性""",

    r"""The numerator $P(k) = 120k^2 + 151k + 47$ has prime discriminant $241$ (hence is irreducible over $\Q$). Note that Weil's bound~\cite{weil1948} on $\sum_k e_p(h a(k))$ sums over regular arguments where $a(k)$ has zero $p$-primary component, whereas the BBP prime phase comes entirely from the omitted pole classes. On the $4$-pole space $\{8k+1, 8k+4, 8k+5, 8k+6\}$, put $J_r := \sum_{k=0}^\infty 16^{-k}/(8k+r) = \int_0^1 u^{r-1}(1 - u^8/16)^{-1}\, du$ ($r \in \{1, 4, 5, 6\}$). Elementary partial fractions evaluate $J_4 = \frac{1}{2}\log(5/3)$, $J_6 = \log 3 - \pi + 2\arctan 2$, $J_1 + \frac{1}{4}J_5 = \frac{1}{\sqrt{2}}\bigl(\log(1+\sqrt{2}) + \arctan(1/\sqrt{2})\bigr)$, and $J_1 - \frac{1}{4}J_5 = \frac{1}{4}\log 5 + \frac{1}{2}\arctan 2$. Thus any rational combination $L = c_1 J_1 + c_4 J_4 + c_5 J_5 + c_6 J_6$ becomes an algebraic linear form in the six logarithms $\log 3$, $\log 5$, $\log(1+\sqrt{2})$, $\log(-1) = \ii\pi$, $\log\frac{1+2\ii}{1-2\ii} = 2\ii\arctan 2$, and $\log\frac{\sqrt{2}+\ii}{\sqrt{2}-\ii} = 2\ii\arctan(1/\sqrt{2})$. These six logarithms are $\Q$-linearly independent: separating real and imaginary parts, $3^{a_1} 5^{a_2} (1+\sqrt{2})^{a_3} = 1$ forces $a_1 = a_2 = a_3 = 0$ via the norm $N_{\Q(\sqrt{2})/\Q}$, while in $\mathcal{O}_{\Q(\sqrt{2},\ii)}$ the ideals $(1+2\ii)$ and $(1-2\ii)$ are coprime above $5$ (coprime to $3$) and $(\sqrt{2}+\ii)$ and $(\sqrt{2}-\ii)$ are coprime above $3$, forcing $a_5 = a_6 = a_4 = 0$. Setting $u = (c_1 + 4c_5)/2$ and $v = (c_1 - 4c_5)/2$, the six algebraic coefficients of $L$ vanish simultaneously only when $u = c_6 = c_6 - c_4/2 = v/4 + c_4/2 = 0$, i.e., $c_1 = c_4 = c_5 = c_6 = 0$. By Baker's theorem on linear forms in logarithms~\cite{baker1966,baker1967}, every nonzero rational combination of $J_1, J_4, J_5, J_6$ is transcendental and in particular nonzero, precluding any $4$-pole zero-relation; passing to the modulo $8$ splitting below introduces the odd-denominator zero-relation $Z_n$ directly.""":
    r"""分子 $P(k) = 120k^2 + 151k + 47$ 的判别式为素数 $241$（因而在 $\Q$ 上不可约）。注意到 Weil 界~\cite{weil1948} 对 $\sum_k e_p(h a(k))$ 求和的对象是 $a(k)$ 的 $p$-主部分量为零的正则点，而 BBP 的素数相位完全来源于被略去的极点类。在 $4$-极点空间 $\{8k+1, 8k+4, 8k+5, 8k+6\}$ 上，令 $J_r := \sum_{k=0}^\infty 16^{-k}/(8k+r) = \int_0^1 u^{r-1}(1 - u^8/16)^{-1}\, du$（$r \in \{1, 4, 5, 6\}$）。初等部分分式计算给出 $J_4 = \frac{1}{2}\log(5/3)$、$J_6 = \log 3 - \pi + 2\arctan 2$、$J_1 + \frac{1}{4}J_5 = \frac{1}{\sqrt{2}}\bigl(\log(1+\sqrt{2}) + \arctan(1/\sqrt{2})\bigr)$ 以及 $J_1 - \frac{1}{4}J_5 = \frac{1}{4}\log 5 + \frac{1}{2}\arctan 2$。因此任意有理线性组合 $L = c_1 J_1 + c_4 J_4 + c_5 J_5 + c_6 J_6$ 化为六个对数 $\log 3$、$\log 5$、$\log(1+\sqrt{2})$、$\log(-1) = \ii\pi$、$\log\frac{1+2\ii}{1-2\ii} = 2\ii\arctan 2$ 与 $\log\frac{\sqrt{2}+\ii}{\sqrt{2}-\ii} = 2\ii\arctan(1/\sqrt{2})$ 的代数系数线性型。这六个对数在 $\Q$ 上线性无关：分离实部与虚部，利用范数 $N_{\Q(\sqrt{2})/\Q}$ 由 $3^{a_1} 5^{a_2} (1+\sqrt{2})^{a_3} = 1$ 迫使 $a_1 = a_2 = a_3 = 0$；而在整数环 $\mathcal{O}_{\Q(\sqrt{2},\ii)}$ 中，理想 $(1+2\ii)$ 与 $(1-2\ii)$ 位于 $5$ 上且互素（与 $3$ 互素），$(\sqrt{2}+\ii)$ 与 $(\sqrt{2}-\ii)$ 位于 $3$ 上且互素，迫使 $a_5 = a_6 = a_4 = 0$。令 $u = (c_1 + 4c_5)/2$ 与 $v = (c_1 - 4c_5)/2$，$L$ 的六个代数系数同时为零当且仅当 $u = c_6 = c_6 - c_4/2 = v/4 + c_4/2 = 0$，即 $c_1 = c_4 = c_5 = c_6 = 0$。由 Baker 关于对数线性型的定理~\cite{baker1966,baker1967}，任意 $J_1, J_4, J_5, J_6$ 的非零有理线性组合皆为超越数，从而必非零，排除了任何 $4$-极点零关系；而转入下文的模 $8$ 分解立即直接引出奇分母零关系 $Z_n$。""",

    r"""Mod \texorpdfstring{$8$}{8} four-character splitting and the zero-relation \texorpdfstring{$Z_n$}{Zn}""":
    r"""模 $8$ 四特征分解与零关系 $Z_n$""",

    r"""Let $\chi_0, \chi_{-4}, \chi_8, \chi_{-8}$ be the four Dirichlet characters modulo $8$, vanishing on even integers and taking values on $(1, 3, 5, 7) \bmod 8$ given respectively by $(1, 1, 1, 1)$, $(1, -1, 1, -1)$, $(1, -1, -1, 1)$, and $(1, 1, -1, -1)$ (so $\chi_8(p) = \bigl(\frac{2}{p}\bigr)$ for odd $p$). For $n \ge 0$, define the even-character and odd-character partial heads""":
    r"""设 $\chi_0, \chi_{-4}, \chi_8, \chi_{-8}$ 为模 $8$ 的四个 Dirichlet 特征，在偶数上为零，在 $(1, 3, 5, 7) \bmod 8$ 上分别取值 $(1, 1, 1, 1)$、$(1, -1, 1, -1)$、$(1, -1, -1, 1)$ 与 $(1, 1, -1, -1)$（故对奇素数 $p$ 有 $\chi_8(p) = \bigl(\frac{2}{p}\bigr)$）。对 $n \ge 0$ 定义偶特征与奇特征部分头部为""",

    r"""and define the rescaled zero-relation $Z_n := 4 H_n^{\mathrm{even}}$ together with the one-step increments""":
    r"""并定义经缩放的零关系 $Z_n := 4 H_n^{\mathrm{even}}$ 以及单步增量""",

    r"""and $z(n) := 4 a^{\mathrm{even}}(n)$ ($n \ge 1$). For comparison with Bailey's compendium of BBP-type zero-relations~\cite[Formula~(111)]{bailey2023}, put $c := (8, -8, -4, -8, -2, -2, 1, 0)$ (the negative of Bailey's coefficient vector) and define the corresponding partial head""":
    r"""与 $z(n) := 4 a^{\mathrm{even}}(n)$（$n \ge 1$）。为与 Bailey 编目的 BBP 型零关系汇编~\cite[Formula~(111)]{bailey2023} 对照，令 $c := (8, -8, -4, -8, -2, -2, 1, 0)$（Bailey 系数向量的相反数）并定义相应的部分头部""",

    r"""Exact four-character splitting, Bailey shift identity, and $O(n^{-2})$ decay of $Z_n$""":
    r"""精确四特征分解、Bailey 移位恒等式与 $Z_n$ 的 $O(n^{-2})$ 衰减""",

    r"""For every $n \ge 0$, $a^{\mathrm{even}}(n) + a^{\mathrm{odd}}(n) = a(n)$ and $H_n = H_n^{\mathrm{even}} + H_n^{\mathrm{odd}}$ identically in $\Q$.""":
    r"""对任意 $n \ge 0$，在 $\Q$ 中恒有 $a^{\mathrm{even}}(n) + a^{\mathrm{odd}}(n) = a(n)$ 与 $H_n = H_n^{\mathrm{even}} + H_n^{\mathrm{odd}}$。""",

    r"""With $Z_0 = -1/15$, every $n \ge 1$ satisfies $Z_n = 16 Z_{n-1} + z(n)$, where""":
    r"""初值 $Z_0 = -1/15$，对每个 $n \ge 1$ 有 $Z_n = 16 Z_{n-1} + z(n)$，其中""",

    r"""the reduced denominator of $Z_n$ is odd for all $n \ge 0$, and $Z_n$ satisfies the exact finite shift identity""":
    r"""对一切 $n \ge 0$，$Z_n$ 的既约分母皆为奇数，且 $Z_n$ 满足精确有限移位恒等式""",

    r"""For every $n \ge 1$, $0 < a^{\mathrm{even}}(n) < 45/(128 n^2)$. Moreover, $\lim_{n\to\infty} H_n^{\mathrm{even}}/16^n = 0$, and for every $n \ge 1$,""":
    r"""对任意 $n \ge 1$，有 $0 < a^{\mathrm{even}}(n) < 45/(128 n^2)$。此外，$\lim_{n\to\infty} H_n^{\mathrm{even}}/16^n = 0$，且对任意 $n \ge 1$，""",

    r"""For~(1), direct addition of the partial fractions gives $a^{\mathrm{even}}(n) + a^{\mathrm{odd}}(n) = a(n)$. At $n = 0$, direct arithmetic checks $H_0^{\mathrm{even}} = -1/60$ and $H_0^{\mathrm{odd}} = 63/20$, summing to $47/15 = H_0$. Comparing the upper limits of $H_{n+1}^{\mathrm{even}} - 16 H_n^{\mathrm{even}}$ isolates the four new indices $j \in \{4n+3, 4n+4, 4n+5, 4n+6\}$ in the first sum (with $2j+1 = 8n+7, 8n+9, 8n+11, 8n+13$ and $\chi_8 = 1, 1, -1, -1$), the two indices $j \in \{2n+2, 2n+3\}$ in the second sum, and $j = n+1$ in the third sum, yielding $H_{n+1}^{\mathrm{even}} = 16 H_n^{\mathrm{even}} + a^{\mathrm{even}}(n+1)$; the same check yields $H_{n+1}^{\mathrm{odd}} = 16 H_n^{\mathrm{odd}} + a^{\mathrm{odd}}(n+1)$. Induction on $n$ proves $H_n^{\mathrm{even}} + H_n^{\mathrm{odd}} = H_n$.""":
    r"""对于~(1)，直接相加部分分式即得 $a^{\mathrm{even}}(n) + a^{\mathrm{odd}}(n) = a(n)$。当 $n = 0$ 时直接算得 $H_0^{\mathrm{even}} = -1/60$ 与 $H_0^{\mathrm{odd}} = 63/20$，其和为 $47/15 = H_0$。比较 $H_{n+1}^{\mathrm{even}} - 16 H_n^{\mathrm{even}}$ 的求和上限，分离出第一项中的四个新增指标 $j \in \{4n+3, 4n+4, 4n+5, 4n+6\}$（对应 $2j+1 = 8n+7, 8n+9, 8n+11, 8n+13$ 与 $\chi_8 = 1, 1, -1, -1$）、第二项中的两个指标 $j \in \{2n+2, 2n+3\}$ 以及第三项中的 $j = n+1$，从而得到 $H_{n+1}^{\mathrm{even}} = 16 H_n^{\mathrm{even}} + a^{\mathrm{even}}(n+1)$；同理得 $H_{n+1}^{\mathrm{odd}} = 16 H_n^{\mathrm{odd}} + a^{\mathrm{odd}}(n+1)$。对 $n$ 归纳证得 $H_n^{\mathrm{even}} + H_n^{\mathrm{odd}} = H_n$。""",

    r"""For~(2), multiplying $a^{\mathrm{even}}(n)$ by $4$ clears all powers of $2$ in the denominators, and combining the seven fractions gives~\eqref{eq:z-poly} with odd denominator. Since $Z_0 = -1/15$ also has odd denominator, $Z_n = 16 Z_{n-1} + z(n)$ preserves oddness of $\operatorname{den}(Z_n)$ for all $n \ge 0$. For~\eqref{eq:bailey-shift}, at $n = 0$ we have $G_0 - 1/7 = 8 - 4 - 4/3 - 2 - 2/5 - 1/3 = -1/15 = Z_0$, and for $n \ge 1$, since $G_n - 16 G_{n-1} = \sum_{j=1}^8 c_j/(8n+j)$, shifting the $1/(8k+7)$ term by one index gives""":
    r"""对于~(2)，将 $a^{\mathrm{even}}(n)$ 乘以 $4$ 消去分母中所有 $2$ 的幂次，合并七个分式即得奇分母表达式~\eqref{eq:z-poly}。因 $Z_0 = -1/15$ 的分母同样为奇数，递推 $Z_n = 16 Z_{n-1} + z(n)$ 对所有 $n \ge 0$ 保持 $\operatorname{den}(Z_n)$ 为奇数。至于~\eqref{eq:bailey-shift}，当 $n = 0$ 时直接算得 $G_0 - 1/7 = 8 - 4 - 4/3 - 2 - 2/5 - 1/3 = -1/15 = Z_0$；而对 $n \ge 1$，由 $G_n - 16 G_{n-1} = \sum_{j=1}^8 c_j/(8n+j)$ 将 $1/(8k+7)$ 项平移一个指标给出""",

    r"""proving~\eqref{eq:bailey-shift} by induction. Thus $Z_n$ is the exact endpoint-shifted finite head of Bailey's infinite zero-relation~\cite[Formula~(111)]{bailey2023}; the shift eliminates the $1/(8n+7)$ pole from $H_n^{\mathrm{even}}$ and produces the explicit $O(n^{-2})$ decay and $4/8$ top-band residues below.""":
    r"""由归纳法证得~\eqref{eq:bailey-shift}。由此可见，$Z_n$ 正是 Bailey 无穷零关系~\cite[Formula~(111)]{bailey2023} 的精确端点移位有限头部；该移位从 $H_n^{\mathrm{even}}$ 中消去了 $1/(8n+7)$ 极点，并导出下文的显式 $O(n^{-2})$ 衰减与 $4/8$ 顶带余数。""",

    r"""For~(3), rewrite $a^{\mathrm{even}}(n)$ by pairing $\frac{2}{8n+1} - \frac{1}{4n+1} = \frac{2}{(8n+1)(8n+2)}$ and splitting $\frac{4}{8n-1}$ with weights $1, 2, 1/2, 1/2$ against the four remaining negative terms:""":
    r"""对于~(3)，将 $\frac{2}{8n+1} - \frac{1}{4n+1} = \frac{2}{(8n+1)(8n+2)}$ 配对，并把 $\frac{4}{8n-1}$ 按权重 $1, 2, 1/2, 1/2$ 拆分以抵消其余四个负项，从而把 $a^{\mathrm{even}}(n)$ 改写为：""",

    r"""For every $n \ge 1$, every denominator product strictly exceeds $64 n^2$ (the smallest being $(8n-1)(8n+3) = 64 n^2 + 16n - 3 > 64 n^2$), while the five numerators sum to $45/2$; hence $0 < a^{\mathrm{even}}(n) < 45/(128 n^2)$.""":
    r"""对任意 $n \ge 1$，每个分母乘积均严格大于 $64 n^2$（最小者为 $(8n-1)(8n+3) = 64 n^2 + 16n - 3 > 64 n^2$），而五个分子之和为 $45/2$；故 $0 < a^{\mathrm{even}}(n) < 45/(128 n^2)$。""",

    r"""To prove $H_n^{\mathrm{even}}/16^n \to 0$, note that for any $r \in (0, 1)$, $\sum_{j=0}^\infty r^j/(2j+1) = \int_0^1 \frac{du}{1 - r u^2} = \frac{1}{2\sqrt{r}}\log\frac{1+\sqrt{r}}{1-\sqrt{r}}$, giving $\sum_{j=0}^\infty 4^{-j}/(2j+1) = \log 3$ and $\frac{1}{2}\sum_{j=0}^\infty 16^{-j}/(2j+1) = \log\frac{5}{3}$. Grouping the first sum of $H_n^{\mathrm{even}}/16^n$ in blocks of four terms ($j = 4k + r$, $r \in \{0, 1, 2, 3\}$) uses the polynomial $2 - u^2 - u^4/2 + u^6/4$ and geometric ratio $u^8/16$:""":
    r"""为证 $H_n^{\mathrm{even}}/16^n \to 0$，注意到对任意 $r \in (0, 1)$ 有 $\sum_{j=0}^\infty r^j/(2j+1) = \int_0^1 \frac{du}{1 - r u^2} = \frac{1}{2\sqrt{r}}\log\frac{1+\sqrt{r}}{1-\sqrt{r}}$，由此得 $\sum_{j=0}^\infty 4^{-j}/(2j+1) = \log 3$ 及 $\frac{1}{2}\sum_{j=0}^\infty 16^{-j}/(2j+1) = \log\frac{5}{3}$。将 $H_n^{\mathrm{even}}/16^n$ 的第一项按每四项成组（$j = 4k + r$，$r \in \{0, 1, 2, 3\}$），利用多项式 $2 - u^2 - u^4/2 + u^6/4$ 与公比 $u^8/16$ 得：""",

    r"""using the factorization $4 + u^4 = (u^2 - 2u + 2)(u^2 + 2u + 2)$ and antiderivative $\log\frac{u^2 + 2u + 2}{u^2 - 2u + 2}$ on $[0, 1]$. Thus $H_n^{\mathrm{even}}/16^n \to \log 5 - \log 3 - \log\frac{5}{3} = 0$. Telescoping $H_{n+M}^{\mathrm{even}}/16^{n+M} - H_n^{\mathrm{even}}/16^n = \sum_{\ell=1}^M 16^{-\ell} a^{\mathrm{even}}(n+\ell)$ and letting $M \to \infty$ gives $H_n^{\mathrm{even}} = -\sum_{\ell=1}^\infty 16^{-\ell} a^{\mathrm{even}}(n+\ell)$. Since $0 < a^{\mathrm{even}}(n+\ell) < 45/(128 n^2)$ and $\sum_{\ell=1}^\infty 16^{-\ell} = 1/15$, multiplying by $4$ yields""":
    r"""此处使用了分解 $4 + u^4 = (u^2 - 2u + 2)(u^2 + 2u + 2)$ 与 $[0, 1]$ 上的原函数 $\log\frac{u^2 + 2u + 2}{u^2 - 2u + 2}$。于是 $H_n^{\mathrm{even}}/16^n \to \log 5 - \log 3 - \log\frac{5}{3} = 0$。对 $H_{n+M}^{\mathrm{even}}/16^{n+M} - H_n^{\mathrm{even}}/16^n = \sum_{\ell=1}^M 16^{-\ell} a^{\mathrm{even}}(n+\ell)$ 裂项并令 $M \to \infty$ 得 $H_n^{\mathrm{even}} = -\sum_{\ell=1}^\infty 16^{-\ell} a^{\mathrm{even}}(n+\ell)$。由 $0 < a^{\mathrm{even}}(n+\ell) < 45/(128 n^2)$ 与 $\sum_{\ell=1}^\infty 16^{-\ell} = 1/15$，两边乘以 $4$ 即得""",

    r"""proving~\eqref{eq:zn-tight}.""":
    r"""证得~\eqref{eq:zn-tight}。""",

    r"""Top-band residue, exact CRT numerator, and proof of Theorem~\ref{thm:intact-barriers}(1)""":
    r"""顶带余数、精确 CRT 分子与定理~\ref{thm:intact-barriers}(1) 的证明""",

    r"""We determine the exact top-band modulo $p$ residue of $Z_n$ on $W_N = [N, 9N/8) \cap \Z$ and prove coprimality of the combined two-prime CRT numerator.""":
    r"""我们确定窗口 $W_N = [N, 9N/8) \cap \Z$ 上 $Z_n$ 的精确顶带模 $p$ 余数，并证明合成双素数 CRT 分子的互素性。""",

    r"""Top-band residue and CRT numerator coprimality for $Z_n$""":
    r"""$Z_n$ 的顶带余数与 CRT 分子互素性""",

    r"""Let $p$ be an odd prime and $N, n \in \N$ satisfy $4N + 3 < p \le \frac{9}{2} N$ and $N \le n < \frac{9}{8} N$. Then $p Z_n \in \Z_{(p)}$ and""":
    r"""设 $p$ 为奇素数，且 $N, n \in \N$ 满足 $4N + 3 < p \le \frac{9}{2} N$ 与 $N \le n < \frac{9}{8} N$。则 $p Z_n \in \Z_{(p)}$ 且""",

    r"""Let $p \ne q$ be distinct odd primes, let $h \in \Z \setminus \{0\}$ satisfy $|h| < \min(p, q)$, and let $c_p, c_q \in \{4, 8\}$. Then $A := h(c_p q - c_q p)$ satisfies $\gcd(A, pq) = 1$, and for every $n \ge 0$,""":
    r"""设 $p \ne q$ 为互异奇素数，$h \in \Z \setminus \{0\}$ 满足 $|h| < \min(p, q)$，且 $c_p, c_q \in \{4, 8\}$。则 $A := h(c_p q - c_q p)$ 满足 $\gcd(A, pq) = 1$，且对任意 $n \ge 0$，""",

    r"""For~(1), examine the three finite sums in $Z_n = 4 H_n^{\mathrm{even}}$, where each odd denominator $m = 2j + 1$ appears with power $2$ controlled by Fermat's theorem and Euler's criterion:""":
    r"""对于~(1)，考察 $Z_n = 4 H_n^{\mathrm{even}}$ 中的三个有限和，其中每个奇分母 $m = 2j + 1$ 对应的 $2$ 的幂次由 Fermat 小定理与 Euler 判别法精确控制：""",

    r"""First sum ($m = 2j+1 \le 8n+5$): since $p \le \frac{9}{2}N < 8N + 5 \le 8n + 5 < 9N + 5 < 12N + 9 < 3p$, the index $j = (p-1)/2$ ($m = p$) is the unique multiple of $p$ in this sum. Its contribution to $p Z_n$ is $4 \cdot 16^n \cdot 2\chi_8(p) \cdot 2^{-(p-1)/2} \equiv 8 \cdot 16^n \chi_8(p)^2 = 8 \cdot 16^n \pmod p$ because $2^{(p-1)/2} \equiv \chi_8(p) \pmod p$ and $\chi_8(p)^2 = 1$.""":
    r"""第一个和式（$m = 2j+1 \le 8n+5$）：由于 $p \le \frac{9}{2}N < 8N + 5 \le 8n + 5 < 9N + 5 < 12N + 9 < 3p$，指标 $j = (p-1)/2$（即 $m = p$）是该和式中唯一的 $p$ 的倍数。因 $2^{(p-1)/2} \equiv \chi_8(p) \pmod p$ 且 $\chi_8(p)^2 = 1$，它对 $p Z_n$ 的贡献为 $4 \cdot 16^n \cdot 2\chi_8(p) \cdot 2^{-(p-1)/2} \equiv 8 \cdot 16^n \chi_8(p)^2 = 8 \cdot 16^n \pmod p$。""",

    r"""Second sum ($m = 2j+1 \le 4n+3$): we have $4n + 3 < \frac{9}{2}N + 3 < 3p$, so $m = p$ appears if and only if $p \le 4n+3$, in which case $j = (p-1)/2$ contributes $-4 \cdot 16^n \cdot 4^{-(p-1)/2} \equiv -4 \cdot 16^n \pmod p$ by Fermat's theorem $2^{p-1} \equiv 1 \pmod p$.""":
    r"""第二个和式（$m = 2j+1 \le 4n+3$）：由于 $4n + 3 < \frac{9}{2}N + 3 < 3p$，故 $m = p$ 出现当且仅当 $p \le 4n+3$；此时由 Fermat 小定理 $2^{p-1} \equiv 1 \pmod p$，$j = (p-1)/2$ 贡献 $-4 \cdot 16^n \cdot 4^{-(p-1)/2} \equiv -4 \cdot 16^n \pmod p$。""",

    r"""Third sum ($m = 2j+1 \le 2n+1$): since $2n + 1 < \frac{9}{4}N + 1 < 4N + 3 < p$, every denominator is strictly less than $p$ and hence coprime to $p$.""":
    r"""第三个和式（$m = 2j+1 \le 2n+1$）：因为 $2n + 1 < \frac{9}{4}N + 1 < 4N + 3 < p$，所有分母均严格小于 $p$，从而与 $p$ 互素。""",

    r"""Adding the three channels yields $p Z_n \in \Z_{(p)}$ and $p Z_n \equiv 16^n(8 - 4\,\mathbf{1}_{p \le 4n+3}) = 16^n c_p(n) \pmod p$.""":
    r"""将三个通道相加即得 $p Z_n \in \Z_{(p)}$ 及 $p Z_n \equiv 16^n(8 - 4\,\mathbf{1}_{p \le 4n+3}) = 16^n c_p(n) \pmod p$。""",

    r"""For~(2), because $p \nmid h$, $p \nmid c_p$ (as $c_p \in \{4, 8\}$ and $p$ is odd), and $p \nmid q$, we have $p \nmid h c_p q$, hence $p \nmid A = h(c_p q - c_q p)$; symmetrically $q \nmid A$, so $\gcd(A, pq) = 1$. Finally, $\frac{h c_p 16^n}{p} - \frac{h c_q 16^n}{q} = \frac{h(c_p q - c_q p) 16^n}{pq} = \frac{A \cdot 16^n}{pq}$, proving~\eqref{eq:zn-crt-prod}.""":
    r"""对于~(2)，因 $p \nmid h$、$p \nmid c_p$（因 $c_p \in \{4, 8\}$ 且 $p$ 为奇数）及 $p \nmid q$，有 $p \nmid h c_p q$，从而 $p \nmid A = h(c_p q - c_q p)$；对称地 $q \nmid A$，故 $\gcd(A, pq) = 1$。最后，$\frac{h c_p 16^n}{p} - \frac{h c_q 16^n}{q} = \frac{h(c_p q - c_q p) 16^n}{pq} = \frac{A \cdot 16^n}{pq}$，证得~\eqref{eq:zn-crt-prod}。""",

    r"""Proof of Theorem~\ref{thm:intact-barriers}(1)""":
    r"""定理~\ref{thm:intact-barriers}(1) 的证明""",

    r"""The splitting, oddness of $\operatorname{den}(Z_n)$, rational forcing~\eqref{eq:z-poly}, Bailey shift identity~\eqref{eq:bailey-shift}, and decay~\eqref{eq:zn-bounds} are proved in Proposition~\ref{prop:bbp-zero}; in particular, $|e(h Z_n) - 1| \le 2\pi |h| |Z_n| = O(|h| N^{-2})$ on $W_N$, so $\mathbb{E}_{W_N} e(h Z_n) = 1 + O(|h| N^{-2}) \to 1$. For the prime band $\mathcal{P}_N^{(Z)} := \{p \text{ prime} : 4N+3 < p \le \frac{9}{2}N,\; \ord_p(16) > N^{1/3}\}$ (of size $M_Z \sim N/(2\log N)$), Proposition~\ref{prop:zn-crt}(1) gives $f_p(n) := e(h X_{p,n}^{(Z)}) = e_p(h c_p(n) 16^n)$ with at most one jump across $W_N$ (at $n = \lceil(p-3)/4\rceil$). For distinct $p, q \in \mathcal{P}_N^{(Z)}$ and $N > |h|$, splitting $W_N$ at the at most two jump points leaves at most three subintervals on each of which Proposition~\ref{prop:zn-crt}(2) gives $f_p(n)\overline{f_q(n)} = e_{pq}(A \cdot 16^n)$ with $\gcd(A, pq) = 1$. Applying Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} on blocks of length $t = \lfloor N^{1/4}\rfloor$ and Lemma~\ref{lem:block-split} on each subinterval gives $|\mathbb{E}_{W_N} f_p\overline{f_q}| \ll N^{-\eta}$, and Lemma~\ref{lem:gram}(2) with $v(n) = e(h Z_n)$ establishes one-prime-deleted conditional cancellation~\eqref{eq:one-prime-del} for $Z_n$.""":
    r"""分解恒等式、$\operatorname{den}(Z_n)$ 的奇数性、有理强迫式~\eqref{eq:z-poly}、Bailey 移位恒等式~\eqref{eq:bailey-shift} 与衰减界~\eqref{eq:zn-bounds} 已由命题~\ref{prop:bbp-zero} 证得；特别地，在 $W_N$ 上有 $|e(h Z_n) - 1| \le 2\pi |h| |Z_n| = O(|h| N^{-2})$，故 $\mathbb{E}_{W_N} e(h Z_n) = 1 + O(|h| N^{-2}) \to 1$。对素数频带 $\mathcal{P}_N^{(Z)} := \{p \text{ 为素数} : 4N+3 < p \le \frac{9}{2}N,\; \ord_p(16) > N^{1/3}\}$（规模 $M_Z \sim N/(2\log N)$），命题~\ref{prop:zn-crt}(1) 给出 $f_p(n) := e(h X_{p,n}^{(Z)}) = e_p(h c_p(n) 16^n)$，在 $W_N$ 上至多于 $n = \lceil(p-3)/4\rceil$ 处发生一次跳变。对互异 $p, q \in \mathcal{P}_N^{(Z)}$ 与 $N > |h|$，在至多两个跳变点处将 $W_N$ 分割为至多三个子区间，在每个子区间上命题~\ref{prop:zn-crt}(2) 给出 $f_p(n)\overline{f_q(n)} = e_{pq}(A \cdot 16^n)$ 且 $\gcd(A, pq) = 1$。对每个子区间取块长 $t = \lfloor N^{1/4}\rfloor$ 应用 Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} 与引理~\ref{lem:block-split} 得 $|\mathbb{E}_{W_N} f_p\overline{f_q}| \ll N^{-\eta}$，最后取 $v(n) = e(h Z_n)$ 应用引理~\ref{lem:gram}(2) 即对 $Z_n$ 建立删去单素数后的条件相消~\eqref{eq:one-prime-del}。""",

    r"""Fourier duality and $1$-pole universality""":
    r"""Fourier 对偶性与单极点普适性""",

    r"""Three structural features illuminate Theorem~\ref{thm:intact-barriers}(1). First, if $Z_n \equiv U_n^{(Z)} + V_n^{(Z)} \pmod 1$ is split into small- and large-prime parts without deleting a prime, then $V_n^{(Z)} \equiv -U_n^{(Z)} + O(N^{-2}) \pmod 1$ forces the intact conditioned sum $\frac{1}{N}\sum_{j < J}\bigl|\sum_{n < N, U_n^{(Z)} \in I_j} e(h V_n^{(Z)})\bigr|$ to remain at least $\cos(\pi|h|/J) - O(|h|/N)$. Second, for any sequence $(U_n, V_n) \in \T^2$, vanishing of the conditioned sum for arbitrarily large $J$ implies $\mathbb{E}_N e(\ell U_n + h V_n) \to 0$ for every $\ell \in \Z$ (by approximating $e(\ell u)$ on arcs of width $1/J$), placing the original Weyl sum $\ell = h$ verbatim inside the conditional target. Third, the intact-product barrier is universal across BBP constants: even for the simplest $1$-pole constant $\log 2 = \sum_{k=1}^\infty 1/(k 2^k)$ (whose irrationality exponent is $\mu(\log 2) = 2$~\cite{liu-jiang-zhang2026}), its head $H_n(\log 2)$ obeys one-prime deletion on $p \in (N/2, N]$ while the moving-cutoff zero-difference $2^n \sum_{k=K(n)+1}^{(R+1)K(n)} 1/(k 2^k)$ reproduces one-prime deletion across $R$ disjoint bands while converging to $0$.""":
    r"""三个结构特征进一步阐明了定理~\ref{thm:intact-barriers}(1)。首先，若将 $Z_n \equiv U_n^{(Z)} + V_n^{(Z)} \pmod 1$ 不删素数地拆分为小素数与大素数部分，则 $V_n^{(Z)} \equiv -U_n^{(Z)} + O(N^{-2}) \pmod 1$ 迫使完整条件和 $\frac{1}{N}\sum_{j < J}\bigl|\sum_{n < N, U_n^{(Z)} \in I_j} e(h V_n^{(Z)})\bigr|$ 恒不小于 $\cos(\pi|h|/J) - O(|h|/N)$。其次，对任意序列 $(U_n, V_n) \in \T^2$，条件和在任意大 $J$ 下趋于零蕴含对一切 $\ell \in \Z$ 有 $\mathbb{E}_N e(\ell U_n + h V_n) \to 0$（在宽度 $1/J$ 的弧上逼近 $e(\ell u)$），从而将原始 Weyl 和 $\ell = h$ 原封不动地纳入条件目标之内。第三，完整乘积障碍在 BBP 常数间具有普适性：即便对最简单的单极点常数 $\log 2 = \sum_{k=1}^\infty 1/(k 2^k)$（其无理指数为 $\mu(\log 2) = 2$~\cite{liu-jiang-zhang2026}），其头部 $H_n(\log 2)$ 在 $p \in (N/2, N]$ 上满足单素数删除相消，而移动截断零差分 $2^n \sum_{k=K(n)+1}^{(R+1)K(n)} 1/(k 2^k)$ 在趋于 $0$ 的同时亦在 $R$ 个不交频带上复现单素数删除相消。""",

    r"""Multi-Band Zero-Heads and Companion Analytic Barriers""":
    r"""多频带零头部与伴随解析障碍""",

    r"""We complete the proof of Theorem~\ref{thm:intact-barriers}(2)--(3) and establish the three companion analytic obstructions of Proposition~\ref{prop:analytic-barriers}.""":
    r"""本节完成定理~\ref{thm:intact-barriers}(2)--(3) 的证明，并建立命题~\ref{prop:analytic-barriers} 的三类伴随解析障碍。""",

    r"""Moving-cutoff differences, all-band zero-heads, and the irrationality wall""":
    r"""移动截断差分、全频带零头部与无理性壁垒""",

    r"""For integers $b, R, K \ge 1$ and $n \ge 0$, define the moving-cutoff $R$-band Euler--Beta zero-difference and all-band zero-head (given a prime $r > 6K + 1$ and rational $U \in \Q$) by""":
    r"""对整数 $b, R, K \ge 1$ 与 $n \ge 0$（给定素数 $r > 6K + 1$ 及有理数 $U \in \Q$），定义移动截断 $R$-频带 Euler--Beta 零差分与全频带零头部为""",

    r"""Properties of $D_n^{(R)}$ and $Z_n^{\mathrm{all}}$""":
    r"""$D_n^{(R)}$ 与 $Z_n^{\mathrm{all}}$ 的性质""",

    r"""For all $b, R, K \ge 1$ and $n \ge 0$, we have $0 < D_n^{(R)} < 2 b^n / 2^K$, and for every prime $p > 2K + 1$, $b^n S_{(2R+1)K} - D_n^{(R)} = b^n S_K \in \Z_{(p)}$. If $p$ is odd with $p > 2K + 1$, $2(2R+1)K + 1 < p^2$, and $((2R+1)K) \bmod p < (p-1)/2$, then $p D_n^{(R)} \in \Z_{(p)}$ and""":
    r"""对所有 $b, R, K \ge 1$ 与 $n \ge 0$，有 $0 < D_n^{(R)} < 2 b^n / 2^K$，且对任意素数 $p > 2K + 1$ 有 $b^n S_{(2R+1)K} - D_n^{(R)} = b^n S_K \in \Z_{(p)}$。若奇素数 $p$ 满足 $p > 2K + 1$、$2(2R+1)K + 1 < p^2$ 且 $((2R+1)K) \bmod p < (p-1)/2$，则 $p D_n^{(R)} \in \Z_{(p)}$ 且""",

    r"""For all $K \ge 1$, $b, n \ge 0$, every prime $r > 6K + 1$, and every $U \in \Q$ with $|U - b^n\pi| \le \delta$:""":
    r"""对所有 $K \ge 1$、$b, n \ge 0$、每个素数 $r > 6K + 1$ 以及每个满足 $|U - b^n\pi| \le \delta$ 的 $U \in \Q$：""",

    r"""$|Z_n^{\mathrm{all}}| \le 2 b^n / 2^{3K} + \delta + 1/r^2$;""":
    r"""$|Z_n^{\mathrm{all}}| \le 2 b^n / 2^{3K} + \delta + 1/r^2$；""",

    r"""$Z_n^{\mathrm{all}} - b^n S_{3K} \in \Z_{(p)}$ for every prime $p \le 6K + 1$ (including $p = 2$, since $6K + 1 \ge 7$);""":
    r"""对每个素数 $p \le 6K + 1$（包括 $p = 2$，因 $6K + 1 \ge 7$），均有 $Z_n^{\mathrm{all}} - b^n S_{3K} \in \Z_{(p)}$；""",

    r"""every prime $p \mid \operatorname{den}(Z_n^{\mathrm{all}})$ satisfies either $p \le 6K + 1$ or $p = r$ (so $r$ is the only possible prime strictly above $6K + 1$ dividing the reduced denominator).""":
    r"""每个素因子 $p \mid \operatorname{den}(Z_n^{\mathrm{all}})$ 必满足 $p \le 6K + 1$ 或 $p = r$（故 $r$ 是唯一可能整除其既约分母并严格大于 $6K + 1$ 的素数）。""",

    r"""For~(1), since $S_{(2R+1)K} > S_K$ (as $t_k > 0$) and $S_{(2R+1)K} < \pi$, Lemma~\ref{lem:eb-basics}(2) gives $0 < S_{(2R+1)K} - S_K < \pi - S_K \le 2/2^K$, so $0 < D_n^{(R)} < 2 b^n / 2^K$. By Lemma~\ref{lem:eb-basics}(1), every prime dividing $\operatorname{den}(S_K)$ is at most $2K+1$, so $b^n S_K \in \Z_{(p)}$ for $p > 2K + 1$. Thus $p b^n S_K \equiv 0 \pmod p$, and Theorem~\ref{thm:euler-beta-crt}(1) applied to $S_{(2R+1)K}$ proves~\eqref{eq:dr-res}.""":
    r"""对于~(1)，因 $t_k > 0$ 故 $S_{(2R+1)K} > S_K$ 且 $S_{(2R+1)K} < \pi$，由引理~\ref{lem:eb-basics}(2) 得 $0 < S_{(2R+1)K} - S_K < \pi - S_K \le 2/2^K$，于是 $0 < D_n^{(R)} < 2 b^n / 2^K$。由引理~\ref{lem:eb-basics}(1)，$\operatorname{den}(S_K)$ 的所有素因子均不超过 $2K+1$，故当 $p > 2K + 1$ 时 $b^n S_K \in \Z_{(p)}$，从而 $p b^n S_K \equiv 0 \pmod p$；对 $S_{(2R+1)K}$ 应用定理~\ref{thm:euler-beta-crt}(1) 即证得~\eqref{eq:dr-res}。""",

    r"""For~(2), writing $Z_n^{\mathrm{all}} = (b^n S_{3K} - b^n\pi) + (b^n\pi - U) + (U - \lfloor r^2 U\rfloor/r^2)$ and bounding the three terms via Lemma~\ref{lem:eb-basics}(2), $|U - b^n\pi| \le \delta$, and $0 \le r^2 U - \lfloor r^2 U\rfloor < 1$ proves~(a). For~(b), $Z_n^{\mathrm{all}} - b^n S_{3K} = -\lfloor r^2 U\rfloor / r^2$ has denominator dividing $r^2$, which is coprime to every prime $p \le 6K + 1 < r$. For~(c), Lemma~\ref{lem:eb-basics}(1) ensures every prime divisor of $\operatorname{den}(b^n S_{3K})$ is at most $6K + 1$, while $\operatorname{den}(\lfloor r^2 U\rfloor/r^2) \mid r^2$, so any prime dividing $\operatorname{den}(Z_n^{\mathrm{all}})$ satisfies $p \le 6K + 1$ or $p = r$.""":
    r"""对于~(2)，写 $Z_n^{\mathrm{all}} = (b^n S_{3K} - b^n\pi) + (b^n\pi - U) + (U - \lfloor r^2 U\rfloor/r^2)$，分别用引理~\ref{lem:eb-basics}(2)、$|U - b^n\pi| \le \delta$ 与 $0 \le r^2 U - \lfloor r^2 U\rfloor < 1$ 估计三项即证~(a)。对于~(b)，$Z_n^{\mathrm{all}} - b^n S_{3K} = -\lfloor r^2 U\rfloor / r^2$ 的分母整除 $r^2$，与一切素数 $p \le 6K + 1 < r$ 互素。对于~(c)，引理~\ref{lem:eb-basics}(1) 保证 $\operatorname{den}(b^n S_{3K})$ 的素因子均不超过 $6K + 1$，而 $\operatorname{den}(\lfloor r^2 U\rfloor/r^2) \mid r^2$，故任何整除 $\operatorname{den}(Z_n^{\mathrm{all}})$ 的素数均满足 $p \le 6K + 1$ 或 $p = r$。""",

    r"""Proof of Theorem~\ref{thm:intact-barriers}(2)--(3)""":
    r"""定理~\ref{thm:intact-barriers}(2)--(3) 的证明""",

    r"""Part~(2) follows directly from Proposition~\ref{prop:multi-band-zero}: for fixed $b \ge 2$ and $R \ge 1$ with moving cutoff $K = K_b(n)$ on $W_N^{(R)}$ and $N$ sufficiently large, Lemma~\ref{lem:band-disjoint}(1) together with the Prime Number Theorem and small-order exclusion confirms that the $R$ bands""":
    r"""结论~(2) 直接源于命题~\ref{prop:multi-band-zero}：对固定 $b \ge 2$ 与 $R \ge 1$，在 $W_N^{(R)}$ 上取移动截断 $K = K_b(n)$ 且 $N$ 充分大时，结合引理~\ref{lem:band-disjoint}(1)、素数定理及小阶素数排除即可确认这 $R$ 个频带""",

    r"""($1 \le \ell \le R$) are nonempty, pairwise disjoint, and lie strictly above $2 K_b(n) + 1$.""":
    r"""（$1 \le \ell \le R$）均非空、两两不交且严格位于 $2 K_b(n) + 1$ 之上。""",

    r"""For~(3), if $x = a/b^M \in \Z[1/b]$ ($a \in \Z$, $M \ge 0$), then setting $B_n := 0$ for $n < M$, $B_n := b^n x \in \Z$ for $n \ge M$, and $Z_n := 0$ satisfies $B_n - b^n x \to 0$, $Z_n \to 0$, and $B_n - Z_n \in \Z \subset \Z_{(p)}$ for every prime $p$. Conversely, suppose $x \in \R$, $b \ge 2$, and rational sequences $B_n, Z_n \in \Q$ satisfy $B_n - b^n x \to 0$, $Z_n \to 0$, and $B_n - Z_n \in \Z_{(p)}$ for every prime $p$ and every $n$. Because no prime divides $\operatorname{den}(B_n - Z_n)$, each difference $m_n := B_n - Z_n$ is an integer. Thus $b^n x - m_n = (b^n x - B_n) + Z_n \to 0$ as $n \to \infty$. Put $\delta_n := b^n x - m_n \to 0$, and choose $N$ such that $|\delta_n| < 1/(2b + 2)$ for all $n \ge N$. For every $n \ge N$, the integer $m_{n+1} - b m_n = b \delta_n - \delta_{n+1}$ has absolute value strictly less than $(b + 1)/(2b + 2) = 1/2$, forcing $m_{n+1} = b m_n$ for all $n \ge N$. By induction $m_{N+k} = b^k m_N$ for all $k \ge 0$, whence $b^N x - m_N = b^{-k}(b^{N+k} x - m_{N+k}) = b^{-k}\delta_{N+k} \to 0$ as $k \to \infty$, giving $x = m_N / b^N \in \Z[1/b]$. In particular, no such sequences exist when $x$ is irrational.""":
    r"""对于~(3)，若 $x = a/b^M \in \Z[1/b]$（$a \in \Z$，$M \ge 0$），则当 $n < M$ 时令 $B_n := 0$，当 $n \ge M$ 时令 $B_n := b^n x \in \Z$，并取 $Z_n := 0$，即满足 $B_n - b^n x \to 0$、$Z_n \to 0$ 且对每个素数 $p$ 有 $B_n - Z_n \in \Z \subset \Z_{(p)}$。反之，设 $x \in \R$、$b \ge 2$，且有理序列 $B_n, Z_n \in \Q$ 满足 $B_n - b^n x \to 0$、$Z_n \to 0$ 以及对一切素数 $p$ 与一切 $n$ 有 $B_n - Z_n \in \Z_{(p)}$。因无素数整除 $\operatorname{den}(B_n - Z_n)$，每个差 $m_n := B_n - Z_n$ 均为整数。于是 $b^n x - m_n = (b^n x - B_n) + Z_n \to 0$（$n \to \infty$）。令 $\delta_n := b^n x - m_n \to 0$，取 $N$ 使得对所有 $n \ge N$ 有 $|\delta_n| < 1/(2b + 2)$。于是对一切 $n \ge N$，整数 $m_{n+1} - b m_n = b \delta_n - \delta_{n+1}$ 的绝对值严格小于 $(b + 1)/(2b + 2) = 1/2$，迫使 $m_{n+1} = b m_n$ 对所有 $n \ge N$ 成立。归纳得 $m_{N+k} = b^k m_N$（$k \ge 0$），从而 $b^N x - m_N = b^{-k}(b^{N+k} x - m_{N+k}) = b^{-k}\delta_{N+k} \to 0$（$k \to \infty$），得出 $x = m_N / b^N \in \Z[1/b]$。特别地，当 $x$ 为无理数时不存在此类序列。""",

    r"""Gauss disk lattice sums, negative drift \texorpdfstring{$-c_\square$}{-c\_sq}, and Dirichlet hyperbola""":
    r"""Gauss 圆盘格点和、负漂移 $-c_\square$ 与 Dirichlet 双曲线法""",

    r"""For $R > 0$, let $C(R) := \#\{(u,v) \in \Z^2 : u^2 + v^2 \le R^2\}$ and $P(R) := C(R) - \pi R^2$. By Sierpi\'nski's bound $|P(q)| \ll q^{2/3}$~\cite{sierpinski1906} (refined to $O_\varepsilon(q^{131/208+\varepsilon})$ by Huxley~\cite{huxley2003}), $P(b^n)/b^n = O(b^{-n/3})$ is summable in $n$, yielding the all-base integer-ratio Weyl transfer""":
    r"""对 $R > 0$，记 $C(R) := \#\{(u,v) \in \Z^2 : u^2 + v^2 \le R^2\}$ 与 $P(R) := C(R) - \pi R^2$。由 Sierpi\'nski 界 $|P(q)| \ll q^{2/3}$~\cite{sierpinski1906}（经 Huxley~\cite{huxley2003} 改进至 $O_\varepsilon(q^{131/208+\varepsilon})$），$P(b^n)/b^n = O(b^{-n/3})$ 关于 $n$ 可和，从而得到全进制整数比 Weyl 转移""",

    r"""Exact $D_4$ congruence, square-resonance drift, and scaled-disk / hyperbola barriers""":
    r"""精确 $D_4$ 同余、平方共振漂移与缩放圆盘 / 双曲线障碍""",

    r"""\textbf{Exact $D_4$ modulo $8$ congruence.} For every integer $q \ge 0$,""":
    r"""\textbf{精确 $D_4$ 模 $8$ 同余。} 对任意整数 $q \ge 0$，""",

    r"""\textbf{Negative mean drift at integer radii and scaled-disk countermodel.} With $r_2(m) = 4\sum_{d \mid m}\chi_{-4}(d)$ and""":
    r"""\textbf{整数半径处的负平均偏差与缩放圆盘反例模型。} 记 $r_2(m) = 4\sum_{d \mid m}\chi_{-4}(d)$ 与""",

    r"""the integer average satisfies $\lim_{Q\to\infty} Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} = -c_\square$. Furthermore, for every real $x > 0$, putting $r_x := \sqrt{x/\pi}$ and $C_x(q) := C(r_x q)$ gives $C_x(q) = x q^2 + O_x(q^{2/3})$, reproducing~\eqref{eq:disk-transfer} with $x$ in place of $\pi$ and the identical $D_4$ congruence $C_x(q) \equiv 1 + 4\lfloor r_x q\rfloor + 4\lfloor r_x q / \sqrt{2}\rfloor \pmod 8$.""":
    r"""整数均值满足 $\lim_{Q\to\infty} Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} = -c_\square$。此外，对任意实数 $x > 0$，取 $r_x := \sqrt{x/\pi}$ 与 $C_x(q) := C(r_x q)$ 即得 $C_x(q) = x q^2 + O_x(q^{2/3})$，从而以 $x$ 替换 $\pi$ 完整复现~\eqref{eq:disk-transfer} 以及完全相同的 $D_4$ 同余式 $C_x(q) \equiv 1 + 4\lfloor r_x q\rfloor + 4\lfloor r_x q / \sqrt{2}\rfloor \pmod 8$。""",

    r"""\textbf{Dirichlet-hyperbola splitting and doubly-exponential Leibniz denominator.} Writing $L(q) := 4q\sum_{d=1}^q \chi_{-4}(d)/d$, $c(X) := \sum_{1 \le d \le X} \chi_{-4}(d) \in \{0, 1\}$, $\psi(x) := \{x\} - 1/2$, and $\tilde{\psi}(x) := c(x) - 1/2$, every integer $q \ge 1$ obeys $C(q)/q = q^{-1} + L(q) + \Sigma_1(q) + \Sigma_2(q)$ where the $O(1)$ constants $4c(q) - 2$ in $L(q) - q\pi$ and $2 - 4c(q)$ in $\Sigma_2(q)$ cancel identically, leaving mean-zero remainder sums $|\Sigma_1^*(q)|, |\Sigma_2^*(q)| \ll q^{-1/3}\log(2q)$ and $\sum_{n < N} e(h b^n\pi) = \sum_{n < N} e(h L(b^n)) + O_b(|h|)$, while the reduced denominator $Q_L(b^n)$ of $L(b^n)$ grows doubly exponentially: $\log Q_L(b^n) \ge (\frac{1}{2} + o(1)) b^n$.""":
    r"""\textbf{Dirichlet 双曲线分解与双指数 Leibniz 分母。} 记 $L(q) := 4q\sum_{d=1}^q \chi_{-4}(d)/d$、$c(X) := \sum_{1 \le d \le X} \chi_{-4}(d) \in \{0, 1\}$、$\psi(x) := \{x\} - 1/2$ 与 $\tilde{\psi}(x) := c(x) - 1/2$，则每个整数 $q \ge 1$ 均满足 $C(q)/q = q^{-1} + L(q) + \Sigma_1(q) + \Sigma_2(q)$，其中 $L(q) - q\pi$ 中的 $O(1)$ 常数 $4c(q) - 2$ 与 $\Sigma_2(q)$ 中的 $2 - 4c(q)$ 恒等相消，留下零均值余项 $|\Sigma_1^*(q)|, |\Sigma_2^*(q)| \ll q^{-1/3}\log(2q)$ 及 $\sum_{n < N} e(h b^n\pi) = \sum_{n < N} e(h L(b^n)) + O_b(|h|)$；然而 $L(b^n)$ 的既约分母 $Q_L(b^n)$ 呈双指数增长：$\log Q_L(b^n) \ge (\frac{1}{2} + o(1)) b^n$。""",

    r"""For~(1), partition $\{(u,v) \in \Z^2 : u^2 + v^2 \le q^2\}$ under the dihedral group $D_4$ generated by sign flips and coordinate swaps: the origin $(0,0)$ contributes $1$; the nonzero axis points $(\pm k, 0), (0, \pm k)$ ($1 \le k \le q$) contribute $4q$; the diagonal points $(\pm k, \pm k)$ ($1 \le k \le \lfloor q/\sqrt{2}\rfloor$, equivalently $2k^2 \le q^2$) contribute $4\lfloor q/\sqrt{2}\rfloor$; and all remaining lattice points ($|u| > |v| \ge 1$) partition into free $D_4$-orbits of size $8$, proving~\eqref{eq:disk-mod8}.""":
    r"""对于~(1)，将 $\{(u,v) \in \Z^2 : u^2 + v^2 \le q^2\}$ 在符号翻转与坐标交换生成的二面体群 $D_4$ 作用下剖分：原点 $(0,0)$ 贡献 $1$；非零坐标轴格点 $(\pm k, 0), (0, \pm k)$（$1 \le k \le q$）贡献 $4q$；对角线格点 $(\pm k, \pm k)$（$1 \le k \le \lfloor q/\sqrt{2}\rfloor$，等价于 $2k^2 \le q^2$）贡献 $4\lfloor q/\sqrt{2}\rfloor$；其余全部格点（$|u| > |v| \ge 1$）划分为大小为 $8$ 的自由 $D_4$-轨道，从而证得~\eqref{eq:disk-mod8}。""",

    r"""For~(2), since $\rho(m) = r_2(m)/4 = \sum_{d \mid m}\chi_{-4}(d)$ is multiplicative with $\rho(2^{2a}) = 1$, $\rho(p^{2a}) = 1$ ($p \equiv 3 \pmod 4$), and $\rho(p^{2a}) = 2a+1$ ($p \equiv 1 \pmod 4$), comparing Euler products gives $\sum_{s=1}^\infty r_2(s^2) s^{-z} = \frac{4}{1+2^{-z}}\frac{\zeta(z)^2 L(z,\chi_{-4})}{\zeta(2z)}$; evaluating at $z = 3/2$ and dividing by $\pi\sqrt{2}$ yields the closed form for $c_\square$. Let $C^*(x) := \sum_{0 \le n < x} r_2(n) + \frac{1}{2} r_2(x)$ (with $r_2(x) = 0$ for $x \notin \Z$) be the boundary-weighted circle count. By the truncated Hardy--Vorono\"{\i} formula for the circle problem (Hardy~\cite{hardy1915}; see Tsang~\cite{tsang1992} and Iwaniec--Kowalski~\cite[Chapter~4]{iwaniec-kowalski2004}), for $x \ge 1$ and $1 \le M \le x$,""":
    r"""对于~(2)，因 $\rho(m) = r_2(m)/4 = \sum_{d \mid m}\chi_{-4}(d)$ 为积性函数，且满足 $\rho(2^{2a}) = 1$、$\rho(p^{2a}) = 1$（$p \equiv 3 \pmod 4$）与 $\rho(p^{2a}) = 2a+1$（$p \equiv 1 \pmod 4$），比较 Euler 乘积得 $\sum_{s=1}^\infty r_2(s^2) s^{-z} = \frac{4}{1+2^{-z}}\frac{\zeta(z)^2 L(z,\chi_{-4})}{\zeta(2z)}$；代入 $z = 3/2$ 并除以 $\pi\sqrt{2}$ 即得 $c_\square$ 的闭式表达式。记 $C^*(x) := \sum_{0 \le n < x} r_2(n) + \frac{1}{2} r_2(x)$（对 $x \notin \Z$ 约定 $r_2(x) = 0$）为边界加权圆内格点计数。由圆问题的截断 Hardy--Vorono\"{\i} 公式（Hardy~\cite{hardy1915}；参见 Tsang~\cite{tsang1992} 与 Iwaniec--Kowalski~\cite[Chapter~4]{iwaniec-kowalski2004}），对 $x \ge 1$ 与 $1 \le M \le x$，有""",

    r"""At integer radius $x = q^2$, the unweighted count satisfies $P(q) = C(q) - \pi q^2 = \bigl(C^*(q^2) - \pi q^2\bigr) + \frac{1}{2} r_2(q^2)$. Because $r_2(q^2) \le 4\tau(q^2) \ll_\varepsilon q^\varepsilon$, the boundary discrepancy $\frac{1}{2}r_2(q^2)/\sqrt{q}$ is absorbed into $O_\varepsilon(q^{-1/2+\varepsilon})$, yielding""":
    r"""在整数半径 $x = q^2$ 处，未加权计数满足 $P(q) = C(q) - \pi q^2 = \bigl(C^*(q^2) - \pi q^2\bigr) + \frac{1}{2} r_2(q^2)$。由于 $r_2(q^2) \le 4\tau(q^2) \ll_\varepsilon q^\varepsilon$，边界差项 $\frac{1}{2}r_2(q^2)/\sqrt{q}$ 被并入 $O_\varepsilon(q^{-1/2+\varepsilon})$，从而给出""",

    r"""Every square $m = s^2$ locks identically to $\cos(2\pi q s - 3\pi/4) = -1/\sqrt{2}$, producing $-c_\square + O_\varepsilon(M^{-1/4+\varepsilon})$. Setting $Q_0 = \lfloor Q^{4/5}\rfloor$ and $M = \lfloor Q^{6/5}\rfloor$, the range $q \le Q_0$ contributes $O(Q^{-1} Q_0^{7/6}) = O(Q^{-1/15})$ (using $|P(q)|/\sqrt{q} \ll q^{1/6}$), the truncation and boundary errors on $Q_0 < q \le Q$ average to $O_\varepsilon(Q^{-1/10+\varepsilon})$, and each non-square $m \le M$ satisfies $\|\sqrt{m}\| \ge (2\sqrt{m}+1)^{-1}$ (so geometric summation over $Q_0 < q \le Q$ is bounded by $\frac{1}{2}\|\sqrt{m}\|^{-1} \le \sqrt{m} + 1/2$), giving total non-square average $O_\varepsilon(Q^{-1} M^{3/4+\varepsilon}) = O_\varepsilon(Q^{-1/10+\varepsilon}) \to 0$. Thus $Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} \to -c_\square$. The scaled-disk claims follow immediately by evaluating Sierpi\'nski's bound and $D_4$ orbit counting at $R = r_x q$ ($\pi R^2 = x q^2$).""":
    r"""每个完全平方数 $m = s^2$ 均恒定锁定为 $\cos(2\pi q s - 3\pi/4) = -1/\sqrt{2}$，产生 $-c_\square + O_\varepsilon(M^{-1/4+\varepsilon})$。取 $Q_0 = \lfloor Q^{4/5}\rfloor$ 与 $M = \lfloor Q^{6/5}\rfloor$，区间 $q \le Q_0$ 的贡献为 $O(Q^{-1} Q_0^{7/6}) = O(Q^{-1/15})$（利用 $|P(q)|/\sqrt{q} \ll q^{1/6}$），$Q_0 < q \le Q$ 上的截断与边界误差平均为 $O_\varepsilon(Q^{-1/10+\varepsilon})$，而每个非平方数 $m \le M$ 满足 $\|\sqrt{m}\| \ge (2\sqrt{m}+1)^{-1}$（故对 $Q_0 < q \le Q$ 的等比求和至多为 $\frac{1}{2}\|\sqrt{m}\|^{-1} \le \sqrt{m} + 1/2$），给出总非平方平均贡献 $O_\varepsilon(Q^{-1} M^{3/4+\varepsilon}) = O_\varepsilon(Q^{-1/10+\varepsilon}) \to 0$。故 $Q^{-1}\sum_{q=1}^Q P(q)/\sqrt{q} \to -c_\square$。将 Sierpi\'nski 界与 $D_4$ 轨道计数直接施于 $R = r_x q$（$\pi R^2 = x q^2$）即得缩放圆盘的各项结论。""",

    r"""For~(3), applying Dirichlet's hyperbola method at symmetric cutoff $q$ to $C(q) = 1 + 4\sum_{d\ell \le q^2} \chi_{-4}(d)$ yields $C(q)/q = q^{-1} + L(q) + \Sigma_1(q) + \Sigma_2(q)$ with""":
    r"""对于~(3)，在对称截断 $q$ 处对 $C(q) = 1 + 4\sum_{d\ell \le q^2} \chi_{-4}(d)$ 应用 Dirichlet 双曲线法，得 $C(q)/q = q^{-1} + L(q) + \Sigma_1(q) + \Sigma_2(q)$，其中""",

    r"""Pairing consecutive terms in the alternating Leibniz tail $\pi/4 - \sum_{d=1}^q \chi_{-4}(d)/d$ gives $L(q) - q\pi = (4c(q) - 2) + O(q^{-1})$, cancelling the constant $(2 - 4c(q))$ in $\Sigma_2(q)$ identically and leaving $\Sigma_1^*(q) = -\frac{4}{q}\sum_{d=1}^q \chi_{-4}(d)\psi(q^2/d)$ and $\Sigma_2^*(q) = \frac{4}{q}\sum_{\ell=1}^q \tilde{\psi}(q^2/\ell)$. To bound $\Sigma_1^*(q)$, the range $d \le q^{2/3}$ contributes $O(q^{-1/3})$ trivially. Decompose $q^{2/3} < d \le q$ into $O(\log(2q))$ dyadic blocks $I_D = (D, \min(2D, q)]$ and split $\chi_{-4}(d)$ into the two modulo $4$ residue classes $d = 4r + a$ ($a \in \{1, 3\}$) with $r \in I_{D,a}$ (length at most $D/4$). For any degree $H \ge 1$, Vaaler's theorem~\cite{vaaler1985} supplies trigonometric polynomials $A_H(t) = \sum_{1 \le |h| \le H} a_h e(h t)$ and $B_H(t) = \sum_{|h| \le H} b_h e(h t)$ with $|a_h| \ll |h|^{-1}$, $b_0 = \frac{1}{2(H+1)}$, and $|b_h| \ll (H+1)^{-1}$ obeying $|\psi(t) - A_H(t)| \le B_H(t)$. On each $I_{D,a}$, the phase $f(r) = h q^2/(4r + a)$ ($1 \le h \le H$) has second derivative $f''(r) = 32 h q^2/(4r + a)^3 \asymp h q^2 D^{-3}$, so van der Corput's second-derivative test~\cite[Theorem~8.20]{iwaniec-kowalski2004} yields""":
    r"""在交错 Leibniz 余项 $\pi/4 - \sum_{d=1}^q \chi_{-4}(d)/d$ 中将相邻项两两配对得 $L(q) - q\pi = (4c(q) - 2) + O(q^{-1})$，与 $\Sigma_2(q)$ 中的常数 $(2 - 4c(q))$ 恒等相消，留下 $\Sigma_1^*(q) = -\frac{4}{q}\sum_{d=1}^q \chi_{-4}(d)\psi(q^2/d)$ 与 $\Sigma_2^*(q) = \frac{4}{q}\sum_{\ell=1}^q \tilde{\psi}(q^2/\ell)$。为估计 $\Sigma_1^*(q)$，区间 $d \le q^{2/3}$ 平凡贡献 $O(q^{-1/3})$。将 $q^{2/3} < d \le q$ 剖分为 $O(\log(2q))$ 个二进区间 $I_D = (D, \min(2D, q)]$，并把 $\chi_{-4}(d)$ 拆分为两个模 $4$ 剩余类 $d = 4r + a$（$a \in \{1, 3\}$），其中 $r \in I_{D,a}$（长度至多为 $D/4$）。对任意次数 $H \ge 1$，Vaaler 定理~\cite{vaaler1985} 给出三角多项式 $A_H(t) = \sum_{1 \le |h| \le H} a_h e(h t)$ 与 $B_H(t) = \sum_{|h| \le H} b_h e(h t)$，满足 $|a_h| \ll |h|^{-1}$、$b_0 = \frac{1}{2(H+1)}$、$|b_h| \ll (H+1)^{-1}$ 以及 $|\psi(t) - A_H(t)| \le B_H(t)$。在每个 $I_{D,a}$ 上，相位 $f(r) = h q^2/(4r + a)$（$1 \le h \le H$）的二阶导数满足 $f''(r) = 32 h q^2/(4r + a)^3 \asymp h q^2 D^{-3}$，由 van der Corput 二阶导数检验~\cite[Theorem~8.20]{iwaniec-kowalski2004} 得""",

    r"""Summing with weights $|a_h| + |b_h| \ll h^{-1}$ over $1 \le h \le H$ (plus $O(D/H)$ from $h = 0$) and setting $H = \lfloor D q^{-2/3}\rfloor \ge 1$ gives""":
    r"""以权重 $|a_h| + |b_h| \ll h^{-1}$ 对 $1 \le h \le H$ 求和（并加上 $h = 0$ 的贡献 $O(D/H)$），再取 $H = \lfloor D q^{-2/3}\rfloor \ge 1$ 即得""",

    r"""and dividing by $q$ and summing over $O(\log(2q))$ dyadic blocks yields $|\Sigma_1^*(q)| \ll q^{-1/3}\log(2q)$. For $\Sigma_2^*(q)$, away from the at most $\tau(q^2) \ll_\varepsilon q^\varepsilon$ divisors $\ell \mid q^2$ (whose contribution is $O_\varepsilon(q^{-1+\varepsilon})$), we have the identity $\tilde{\psi}(x) = \psi\bigl(\frac{x-3}{4}\bigr) - \psi\bigl(\frac{x-1}{4}\bigr)$; applying the same dyadic Vaaler and van der Corput estimate to $f_b(\ell) = h\bigl(\frac{q^2}{4\ell} - \frac{b}{4}\bigr)$ ($b \in \{1, 3\}$, with $f_b''(\ell) = h q^2/(2\ell^3) \asymp h q^2 D^{-3}$) gives $|\Sigma_2^*(q)| \ll q^{-1/3}\log(2q)$. Hence $\Sigma_1(b^n)$ and $\Sigma_2(b^n)$ vanish summably modulo $1$, transferring the Weyl sum to $L(b^n)$; meanwhile, every odd prime $p \in (b^n/2, b^n]$ with $p \nmid b$ occurs uniquely at $d = p$ in $L(b^n)$, forcing $p \mid Q_L(b^n)$ and $\log Q_L(b^n) \ge (\frac{1}{2} + o(1)) b^n$ by the Prime Number Theorem.""":
    r"""两端除以 $q$ 并对 $O(\log(2q))$ 个二进区间求和即得 $|\Sigma_1^*(q)| \ll q^{-1/3}\log(2q)$。对于 $\Sigma_2^*(q)$，除去至多 $\tau(q^2) \ll_\varepsilon q^\varepsilon$ 个满足 $\ell \mid q^2$ 的因子（其贡献为 $O_\varepsilon(q^{-1+\varepsilon})$），恒有 $\tilde{\psi}(x) = \psi\bigl(\frac{x-3}{4}\bigr) - \psi\bigl(\frac{x-1}{4}\bigr)$；对相位 $f_b(\ell) = h\bigl(\frac{q^2}{4\ell} - \frac{b}{4}\bigr)$（$b \in \{1, 3\}$，且 $f_b''(\ell) = h q^2/(2\ell^3) \asymp h q^2 D^{-3}$）施以相同的二进 Vaaler 与 van der Corput 估计即得 $|\Sigma_2^*(q)| \ll q^{-1/3}\log(2q)$。由此 $\Sigma_1(b^n)$ 与 $\Sigma_2(b^n)$ 模 $1$ 可和趋零，从而将 Weyl 和转移至 $L(b^n)$；同时，每个满足 $p \nmid b$ 的奇素数 $p \in (b^n/2, b^n]$ 在 $L(b^n)$ 中仅于 $d = p$ 处出现一次，迫使 $p \mid Q_L(b^n)$，由素数定理即得 $\log Q_L(b^n) \ge (\frac{1}{2} + o(1)) b^n$。""",

    r"""AGM \texorpdfstring{$2$}{2}-adic tower degree and continuous modular deformation""":
    r"""AGM $2$-进塔次数与连续模形变""",

    r"""Consider the Gauss--Legendre / Salamin--Brent quadratic AGM recurrence~\cite{borwein-borwein1987,brent2020} starting from $(a_0, b_0, t_0) = (1, \kappa', 1/4)$ ($\kappa' \in (0, 1]$, $\kappa = \sqrt{1 - (\kappa')^2}$):""":
    r"""考虑从 $(a_0, b_0, t_0) = (1, \kappa', 1/4)$（$\kappa' \in (0, 1]$，$\kappa = \sqrt{1 - (\kappa')^2}$）出发的 Gauss--Legendre / Salamin--Brent 二次 AGM 递推~\cite{borwein-borwein1987,brent2020}：""",

    r"""setting $\pi_k := \pi_k(2^{-1/2})$ for $\pi$, where $0 < \pi - \pi_k \sim 8\pi^2 \cdot 2^{k+1} e^{-\pi \cdot 2^{k+1}}$ as $k \to \infty$~\cite[Theorem~2.5]{borwein-borwein1987}.""":
    r"""对应于 $\pi$ 取 $\pi_k := \pi_k(2^{-1/2})$，当 $k \to \infty$ 时满足 $0 < \pi - \pi_k \sim 8\pi^2 \cdot 2^{k+1} e^{-\pi \cdot 2^{k+1}}$~\cite[Theorem~2.5]{borwein-borwein1987}。""",

    r"""AGM $2$-adic tower degree and continuous Cantor barrier""":
    r"""AGM $2$-进塔次数与连续 Cantor 障碍""",

    r"""For $\kappa' = 2^{-1/2}$, the tower $K_k := \Q(a_0, b_0, \dots, a_k, b_k)$ ($k \ge 0$) satisfies $[K_k : \Q] = 2^{k+1}$ unconditionally, while the absolute logarithmic Weil height obeys the upper bound $h(\pi_k) \le C \cdot 2^k$ for an absolute constant $C > 0$ (this establishes the field-tower degree and height upper bound rather than a lower bound on $[\Q(\pi_k) : \Q]$ or $h(\pi_k)$). Thus the ambient algebraic-complexity upper budget $[K_k : \Q]\cdot 2^k \asymp 4^k$ grows quadratically in $-\log|\pi - \pi_k| \sim \pi \cdot 2^{k+1}$.""":
    r"""当 $\kappa' = 2^{-1/2}$ 时，域塔 $K_k := \Q(a_0, b_0, \dots, a_k, b_k)$（$k \ge 0$）无条件满足 $[K_k : \Q] = 2^{k+1}$，且绝对对数 Weil 高度满足上界 $h(\pi_k) \le C \cdot 2^k$（$C > 0$ 为绝对常数；此处建立的是域塔次数与高度上界，而非 $[\Q(\pi_k) : \Q]$ 或 $h(\pi_k)$ 的下界）。因此环境代数复杂度上界预算 $[K_k : \Q]\cdot 2^k \asymp 4^k$ 随 $-\log|\pi - \pi_k| \sim \pi \cdot 2^{k+1}$ 呈二次增长。""",

    r"""For $\kappa' \in [0.6, 1]$, the limit""":
    r"""对 $\kappa' \in [0.6, 1]$，极限""",

    r"""is continuous with $\Pi(0.6) < 2.957 < 3 < \pi = \Pi(2^{-1/2}) < 4 = \Pi(1)$, so $\Pi([0.6, 1]) \supset [3, 4]$ reproduces quadratic convergence for every non-normal barrier point $3 + y \in [3, 4]$.""":
    r"""连续且满足 $\Pi(0.6) < 2.957 < 3 < \pi = \Pi(2^{-1/2}) < 4 = \Pi(1)$，故 $\Pi([0.6, 1]) \supset [3, 4]$ 对每一个非正规障碍点 $3 + y \in [3, 4]$ 均复现二次收敛。""",

    r"""For~(1), $[K_0 : \Q] = [\Q(\sqrt{2}) : \Q] = 2$ and $[K_{j+1} : K_j] \le 2$ give $[K_k : \Q] \le 2^{k+1}$. Extend the normalized $2$-adic valuation $v_2(2) = 1$ to an embedding of $K_k$ into $\overline{\Q}_2$. Initially $v_2(a_0) = 0$ and $v_2(b_0) = -1/2$. We prove by induction on $k \ge 1$ that""":
    r"""对于~(1)，$[K_0 : \Q] = [\Q(\sqrt{2}) : \Q] = 2$ 与 $[K_{j+1} : K_j] \le 2$ 给出 $[K_k : \Q] \le 2^{k+1}$。将归一化 $2$-进赋值 $v_2(2) = 1$ 延拓至 $K_k$ 到 $\overline{\Q}_2$ 的一个嵌入上。初始时 $v_2(a_0) = 0$、$v_2(b_0) = -1/2$。我们对 $k \ge 1$ 归纳证明""",

    r"""At $k = 1$, $v_2(a_1) = v_2(1 + 2^{-1/2}) - 1 = -3/2$ and $v_2(b_1) = (0 - 1/2)/2 = -1/4 > -3/2$ ($o_1 = -1$). Assuming the claim at $k$, since $v_2(a_k) < v_2(b_k)$, the ultrametric triangle inequality gives $v_2(a_{k+1}) = v_2(a_k) - 1 = -(k + 3/2)$, while""":
    r"""当 $k = 1$ 时，$v_2(a_1) = v_2(1 + 2^{-1/2}) - 1 = -3/2$ 且 $v_2(b_1) = (0 - 1/2)/2 = -1/4 > -3/2$（$o_1 = -1$）。设命题对 $k$ 成立，因 $v_2(a_k) < v_2(b_k)$，超度量三角不等式给出 $v_2(a_{k+1}) = v_2(a_k) - 1 = -(k + 3/2)$，同时""",

    r"""whose numerator is odd because $k \ge 1$ makes $2^k$ even and $o_k$ is odd. Consequently, the $2$-adic ramification index of $K_k/\Q$ is at least $2^{k+1}$, forcing $[K_k : \Q] = 2^{k+1}$ unconditionally. For the Weil height upper bound, put $H_j := \max(h(a_j), h(b_j))$. Standard height rules give $h(a_{j+1}) \le 2H_j + 2\log 2$ and $h(b_{j+1}) = \frac{1}{2}h(a_j b_j) \le H_j$, hence $H_k \le (H_0 + 2\log 2)2^k$; similarly $h(2^j c_{j+1}^2) \le 4 H_j + (j+4)\log 2$, so summing over $j < k$ gives $h(t_k) \ll 2^k$ and $h(\pi_k) \le C \cdot 2^k$.""":
    r"""其分子为奇数，因为 $k \ge 1$ 使 $2^k$ 为偶数而 $o_k$ 为奇数。由此 $K_k/\Q$ 的 $2$-进分歧指数至少为 $2^{k+1}$，无条件迫使 $[K_k : \Q] = 2^{k+1}$。至于 Weil 高度上界，令 $H_j := \max(h(a_j), h(b_j))$。由标准高度法则得 $h(a_{j+1}) \le 2H_j + 2\log 2$ 与 $h(b_{j+1}) = \frac{1}{2}h(a_j b_j) \le H_j$，故 $H_k \le (H_0 + 2\log 2)2^k$；类似地 $h(2^j c_{j+1}^2) \le 4 H_j + (j+4)\log 2$，对 $j < k$ 求和即得 $h(t_k) \ll 2^k$ 与 $h(\pi_k) \le C \cdot 2^k$。""",

    r"""For~(2), Gauss's elliptic-integral identities $\mathrm{AGM}(1, \kappa') = \pi/(2 K(\kappa))$ and $t_\infty(\kappa') = \frac{E(\kappa)}{K(\kappa)} - \frac{1+2(\kappa')^2}{4}$ give the formula for $\Pi(\kappa')$ on $(0, 1)$~\cite{borwein-borwein1987,brent2020}, extending continuously to $\kappa' = 1$ where $a_j = b_j = 1$, $c_{j+1} = 0$, $t_j = 1/4$, and $\Pi(1) = 4$. Induction shows $a_j(\kappa'), b_j(\kappa')$ increase with $\kappa'$ while $c_j(\kappa')$ decreases, so $t_\infty(\kappa') \ge t_\infty(0.6)$ on $[0.6, 1]$. For a rigorous enclosure at $\kappa' = 3/5 = 0.6$, note $a_1 = 0.8$, $c_1 = 0.2$, $t_1 = 0.25 - 0.04 = 0.21$, and $0.7745^2 = 0.59985025 < 0.6 < 0.60000516 = 0.7746^2$, giving $0.7745 < b_1 = \sqrt{3/5} < 0.7746$. Hence $a_\infty(0.6) \le a_2 = (0.8 + b_1)/2 < 0.7873$, $c_2 = (0.8 - b_1)/2 < 0.01275$, and $t_2 = t_1 - 2 c_2^2 > 0.209674$. For every $j \ge 2$, $c_{j+1} = c_j^2/\bigl(2(a_j + b_j)\bigr) \le c_j^2/(4 b_1) < c_j^2/3.098$, so $c_3 < 5.3 \times 10^{-5}$ and inductively $c_{j+1} < c_j / 2$, bounding the tail by $\sum_{j=2}^\infty 2^j c_{j+1}^2 \le 4 c_3^2 \sum_{r=0}^\infty 2^{-r} = 8 c_3^2 < 3 \times 10^{-8}$. Therefore $t_\infty(0.6) > 0.20967 > 0$ (uniform positivity on $[0.6, 1]$) and $\Pi(0.6) = a_\infty(0.6)^2 / t_\infty(0.6) < 0.7873^2 / 0.20967 < 2.957 < 3$. Continuity and the Intermediate Value Theorem yield $\Pi([0.6, 1]) \supset [3, 4]$.""":
    r"""对于~(2)，Gauss 的椭圆积分恒等式 $\mathrm{AGM}(1, \kappa') = \pi/(2 K(\kappa))$ 与 $t_\infty(\kappa') = \frac{E(\kappa)}{K(\kappa)} - \frac{1+2(\kappa')^2}{4}$ 在 $(0, 1)$ 上给出 $\Pi(\kappa')$ 的公式~\cite{borwein-borwein1987,brent2020}，并连续延拓至 $\kappa' = 1$（该处 $a_j = b_j = 1$、$c_{j+1} = 0$、$t_j = 1/4$ 且 $\Pi(1) = 4$）。归纳可知 $a_j(\kappa'), b_j(\kappa')$ 随 $\kappa'$ 递增而 $c_j(\kappa')$ 递减，故在 $[0.6, 1]$ 上有 $t_\infty(\kappa') \ge t_\infty(0.6)$。为在 $\kappa' = 3/5 = 0.6$ 处给出严格数值包围，注意到 $a_1 = 0.8$、$c_1 = 0.2$、$t_1 = 0.25 - 0.04 = 0.21$，且 $0.7745^2 = 0.59985025 < 0.6 < 0.60000516 = 0.7746^2$，从而 $0.7745 < b_1 = \sqrt{3/5} < 0.7746$。由此得 $a_\infty(0.6) \le a_2 = (0.8 + b_1)/2 < 0.7873$、$c_2 = (0.8 - b_1)/2 < 0.01275$ 与 $t_2 = t_1 - 2 c_2^2 > 0.209674$。对一切 $j \ge 2$，有 $c_{j+1} = c_j^2/\bigl(2(a_j + b_j)\bigr) \le c_j^2/(4 b_1) < c_j^2/3.098$，故 $c_3 < 5.3 \times 10^{-5}$ 且归纳得 $c_{j+1} < c_j / 2$，余项受限于 $\sum_{j=2}^\infty 2^j c_{j+1}^2 \le 4 c_3^2 \sum_{r=0}^\infty 2^{-r} = 8 c_3^2 < 3 \times 10^{-8}$。于是 $t_\infty(0.6) > 0.20967 > 0$（从而在 $[0.6, 1]$ 上一致正定）且 $\Pi(0.6) = a_\infty(0.6)^2 / t_\infty(0.6) < 0.7873^2 / 0.20967 < 2.957 < 3$。由连续性与介值定理即得 $\Pi([0.6, 1]) \supset [3, 4]$。""",

    r"""Hypertranscendence of regular paperfolding and the Mahler barrier""":
    r"""正则折纸级数的超超越性与 Mahler 障碍""",

    r"""The regular paperfolding sequence $(p_n)_{n \ge 1} \in \{0, 1\}^\N$ ($p_{2n} = p_n$, $p_{4n+1} = 1$, $p_{4n+3} = 0$) has generating series $F_{\mathrm{PF}}(z) = \sum_{n=1}^\infty p_n z^n = \sum_{m=0}^\infty z^{2^m}/(1 - z^{4\cdot 2^m})$ obeying the linear $2$-Mahler equation $F_{\mathrm{PF}}(z) - F_{\mathrm{PF}}(z^2) = z/(1 - z^4)$. Every block of four consecutive terms contains both $p_{4k+1} = 1$ and $p_{4k+3} = 0$, so $|F_{\mathrm{PF}}(1/2) - p/2^N| \ge 2^{-N-4}$ ($\mu_2 = 1$), while Guo, Wen, and Wu~\cite{guo-wen-wu2014} proved $\mu(F_{\mathrm{PF}}(1/b)) = 2$ unconditionally (for Rudin--Shapiro, Adamczewski and Rivoal~\cite{adamczewski-rivoal2009} established finite irrationality measure). We give a self-contained elementary proof of the hypertranscendence of $F_{\mathrm{PF}}(z)$; after homogenizing the Mahler equation into a first-order matrix system, this also follows from the general rationality-or-hypertranscendence dichotomy of Adamczewski, Dreyfus, and Hardouin~\cite[Theorem~1.2]{adamczewski-dreyfus-hardouin2021} and Dreyfus, Hardouin, and Roques~\cite{dreyfus-hardouin-roques2018}.""":
    r"""正则折纸序列 $(p_n)_{n \ge 1} \in \{0, 1\}^\N$（$p_{2n} = p_n$、$p_{4n+1} = 1$、$p_{4n+3} = 0$）的生成级数为 $F_{\mathrm{PF}}(z) = \sum_{n=1}^\infty p_n z^n = \sum_{m=0}^\infty z^{2^m}/(1 - z^{4\cdot 2^m})$，满足线性 $2$-Mahler 方程 $F_{\mathrm{PF}}(z) - F_{\mathrm{PF}}(z^2) = z/(1 - z^4)$。每段连续四项均同时包含 $p_{4k+1} = 1$ 与 $p_{4k+3} = 0$，故 $|F_{\mathrm{PF}}(1/2) - p/2^N| \ge 2^{-N-4}$（$\mu_2 = 1$），而 Guo、Wen 与 Wu~\cite{guo-wen-wu2014} 无条件证明了 $\mu(F_{\mathrm{PF}}(1/b)) = 2$（对 Rudin--Shapiro 序列，Adamczewski 与 Rivoal~\cite{adamczewski-rivoal2009} 建立了有限无理度量）。下面我们给出 $F_{\mathrm{PF}}(z)$ 超超越性的自洽初等证明；将该 Mahler 方程齐次化为一阶矩阵系统后，此结论亦可由 Adamczewski、Dreyfus 与 Hardouin~\cite[Theorem~1.2]{adamczewski-dreyfus-hardouin2021} 及 Dreyfus、Hardouin 与 Roques~\cite{dreyfus-hardouin-roques2018} 的一般有理或超超越二分法推出。""",

    r"""Hypertranscendence of $F_{\mathrm{PF}}(z)$""":
    r"""$F_{\mathrm{PF}}(z)$ 的超超越性""",

    r"""There exists no nonzero polynomial $P \in \C(z)[Y_0, \dots, Y_r]$ ($r \ge 0$) such that $P\bigl(z, F_{\mathrm{PF}}(z), \delta F_{\mathrm{PF}}(z), \dots, \delta^r F_{\mathrm{PF}}(z)\bigr) = 0$ identically on $|z| < 1$, where $\delta = z\frac{d}{dz}$.""":
    r"""不存在非零多项式 $P \in \C(z)[Y_0, \dots, Y_r]$（$r \ge 0$），使得 $P\bigl(z, F_{\mathrm{PF}}(z), \delta F_{\mathrm{PF}}(z), \dots, \delta^r F_{\mathrm{PF}}(z)\bigr) = 0$ 在 $|z| < 1$ 上恒成立，其中 $\delta = z\frac{d}{dz}$。""",

    r"""Set $y_j(z) := \delta^j F_{\mathrm{PF}}(z)$ ($j \ge 0$). Since $\delta(f(z^2)) = 2(\delta f)(z^2)$, applying $\delta^j$ to $F_{\mathrm{PF}}(z^2) = F_{\mathrm{PF}}(z) - z/(1 - z^4)$ yields $y_j(z^2) = 2^{-j} y_j(z) + r_j(z)$ with $r_j(z) := -2^{-j}\delta^j\bigl(z/(1 - z^4)\bigr) \in \Q(z)$. To verify that $|z| = 1$ is a natural boundary of every $y_j$, write $F_{\mathrm{PF}}(z) = \sum_{m=0}^\infty g(z^{2^m})$ with $g(w) := w/(1 - w^4) = \sum_{n=0}^\infty w^{4n+1}$, so $y_j(z) = \sum_{m=0}^\infty 2^{jm}(\delta^j g)(z^{2^m})$. Let $\zeta$ be any primitive $2^N$-th root of unity with $N \ge 3$ (a dense subset of $|z| = 1$), and approach $\zeta$ radially along $z = \rho\zeta$ ($\rho \uparrow 1^-$). For every $m \ge N - 1$, $\zeta^{2^m} \in \{-1, 1\}$, so $z^{2^m} \in (-1, 1)$ is real and every summand $2^{jm}(\delta^j g)(z^{2^m})$ has zero imaginary part. For $0 \le m \le N - 3$, $\zeta^{4\cdot 2^m} = \zeta^{2^{m+2}} \ne 1$, so each of these finitely many terms stays bounded as $\rho \uparrow 1^-$. At $m = N - 2$, we have $\zeta^{2^{N-2}} = \sigma\ii$ ($\sigma \in \{1, -1\}$), hence $(\sigma\ii)^{4n+1} = \sigma\ii$ for all $n \ge 0$ and""":
    r"""记 $y_j(z) := \delta^j F_{\mathrm{PF}}(z)$（$j \ge 0$）。由 $\delta(f(z^2)) = 2(\delta f)(z^2)$，将 $\delta^j$ 施于 $F_{\mathrm{PF}}(z^2) = F_{\mathrm{PF}}(z) - z/(1 - z^4)$ 得 $y_j(z^2) = 2^{-j} y_j(z) + r_j(z)$，其中 $r_j(z) := -2^{-j}\delta^j\bigl(z/(1 - z^4)\bigr) \in \Q(z)$。为验证 $|z| = 1$ 是每个 $y_j$ 的自然边界，记 $g(w) := w/(1 - w^4) = \sum_{n=0}^\infty w^{4n+1}$，将 $F_{\mathrm{PF}}(z)$ 写作 $\sum_{m=0}^\infty g(z^{2^m})$，从而 $y_j(z) = \sum_{m=0}^\infty 2^{jm}(\delta^j g)(z^{2^m})$。任取 $N \ge 3$ 的本原 $2^N$ 次单位根 $\zeta$（构成 $|z| = 1$ 的稠密子集），沿径向 $z = \rho\zeta$（$\rho \uparrow 1^-$）趋近 $\zeta$。对所有 $m \ge N - 1$，有 $\zeta^{2^m} \in \{-1, 1\}$，故 $z^{2^m} \in (-1, 1)$ 为实数，每个加项 $2^{jm}(\delta^j g)(z^{2^m})$ 的虚部均为零。对 $0 \le m \le N - 3$，有 $\zeta^{4\cdot 2^m} = \zeta^{2^{m+2}} \ne 1$，故这有限多项在 $\rho \uparrow 1^-$ 时皆保持有界。而在 $m = N - 2$ 处，有 $\zeta^{2^{N-2}} = \sigma\ii$（$\sigma \in \{1, -1\}$），从而对一切 $n \ge 0$ 有 $(\sigma\ii)^{4n+1} = \sigma\ii$，于是""",

    r"""whose imaginary part diverges monotonically in magnitude to $+\infty$ as $\rho \uparrow 1^-$. Thus $|\operatorname{Im} y_j(\rho\zeta)| \to +\infty$, proving $|z| = 1$ is a natural boundary and $y_j(z) \notin \C(z)$ for every $j \ge 0$.""":
    r"""其虚部的绝对值在 $\rho \uparrow 1^-$ 时单调发散至 $+\infty$。由此 $|\operatorname{Im} y_j(\rho\zeta)| \to +\infty$，证得 $|z| = 1$ 为自然边界，且对一切 $j \ge 0$ 有 $y_j(z) \notin \C(z)$。""",

    r"""Suppose for contradiction that a nonzero $P(z, Y) = \sum_\alpha c_\alpha(z) Y^\alpha \in \C(z)[Y_0, \dots, Y_r]$ vanishes at $(y_0, \dots, y_r)$. Choose $P$ of minimal total degree $D \ge 1$ in $Y$, and among all such relations of total degree $D$, choose $P$ with the minimal number of nonzero degree-$D$ coefficients $\#\{\alpha : |\alpha| = D,\; c_\alpha(z) \ne 0\}$. Set $w(\alpha) := \sum_{j=0}^r j\alpha_j$, pick $\alpha^*$ with $|\alpha^*| = D$ and $c_{\alpha^*}(z) \ne 0$, and normalize $c_{\alpha^*}(z) = 1$. Define""":
    r"""反设存在非零多项式 $P(z, Y) = \sum_\alpha c_\alpha(z) Y^\alpha \in \C(z)[Y_0, \dots, Y_r]$ 在 $(y_0, \dots, y_r)$ 处为零。取关于 $Y$ 的总次数 $D \ge 1$ 最小者，并在所有总次数为 $D$ 的此类关系中取非零 $D$ 次系数个数 $\#\{\alpha : |\alpha| = D,\; c_\alpha(z) \ne 0\}$ 最少者。令 $w(\alpha) := \sum_{j=0}^r j\alpha_j$，选取满足 $|\alpha^*| = D$ 且 $c_{\alpha^*}(z) \ne 0$ 的 $\alpha^*$，并归一化 $c_{\alpha^*}(z) = 1$。定义""",

    r"""Then $Q(z, Y)$ vanishes at $(y_0, \dots, y_r)$ and has total degree at most $D$. Moreover, translating $Y_j \mapsto 2^{-j} Y_j + r_j(z)$ preserves the support of degree-$D$ monomials while cancelling the $Y^{\alpha^*}$-coefficient, so $Q$ has strictly fewer nonzero degree-$D$ coefficients than $P$. By minimality of $D$ and of the number of degree-$D$ monomials, $Q(z, Y) \equiv 0$ identically. For every $|\alpha| = D$, equating coefficients gives $c_\alpha(z^2) = 2^{w(\alpha) - w(\alpha^*)} c_\alpha(z)$. Comparing leading Laurent exponents at $z = 0$ and applying $2$-adic descent to Taylor coefficients forces each nonzero top-degree $c_\alpha(z)$ to be a nonzero constant $\gamma_\alpha \in \C$ with identical weight $w(\alpha) = w(\alpha^*) =: W$. Pick $j \in \{0, \dots, r\}$ and $|\beta| = D - 1$ such that $A_\beta := [Y^\beta]\frac{\partial P_D}{\partial Y_j} \in \C \setminus \{0\}$, where $P_D = \sum_{|\alpha|=D} \gamma_\alpha Y^\alpha$. Because every monomial of $P_D$ has weight $W$, any index $i$ with $[Y^\beta]\frac{\partial P_D}{\partial Y_i} \ne 0$ must satisfy $w(\beta) + i = W$, forcing $i = j$ uniquely. Equating the $Y^\beta$-coefficient of $Q \equiv 0$ gives""":
    r"""于是 $Q(z, Y)$ 在 $(y_0, \dots, y_r)$ 处为零且总次数不超过 $D$。此外，代换 $Y_j \mapsto 2^{-j} Y_j + r_j(z)$ 保持 $D$ 次单项式的支集并消去 $Y^{\alpha^*}$ 项系数，故 $Q$ 的非零 $D$ 次系数个数严格少于 $P$。由 $D$ 及 $D$ 次单项式个数的极小性，必有 $Q(z, Y) \equiv 0$ 恒成立。对每个 $|\alpha| = D$，比较系数得 $c_\alpha(z^2) = 2^{w(\alpha) - w(\alpha^*)} c_\alpha(z)$。比较在 $z = 0$ 处的首项 Laurent 指数并对 Taylor 系数施以 $2$-进下降，迫使每个非零最高次系数 $c_\alpha(z)$ 皆为非零常数 $\gamma_\alpha \in \C$，且具有相同权值 $w(\alpha) = w(\alpha^*) =: W$。选取 $j \in \{0, \dots, r\}$ 与 $|\beta| = D - 1$，使 $A_\beta := [Y^\beta]\frac{\partial P_D}{\partial Y_j} \in \C \setminus \{0\}$，其中 $P_D = \sum_{|\alpha|=D} \gamma_\alpha Y^\alpha$。因为 $P_D$ 的每个单项式均具有权值 $W$，任何满足 $[Y^\beta]\frac{\partial P_D}{\partial Y_i} \ne 0$ 的下标 $i$ 必满足 $w(\beta) + i = W$，唯一确定 $i = j$。比较 $Q \equiv 0$ 的 $Y^\beta$ 项系数给出""",

    r"""Setting $\tilde{c}(z) := -c_\beta(z)/A_\beta \in \C(z)$ and multiplying by $2^W/A_\beta$ yields $2^j \tilde{c}(z^2) = \tilde{c}(z) + 2^j r_j(z)$. Therefore $h(z) := y_j(z) - \tilde{c}(z)$ is meromorphic near $0$ and obeys $h(z^2) = 2^{-j} h(z)$. Expanding $h(z) = \sum_{n \ge n_0} h_n z^n$, comparing leading terms forces $n_0 \ge 0$, and $2$-adic descent forces $h_n = 0$ for all $n \ge 1$, so $h(z) \equiv h_0$ is constant and $y_j(z) = \tilde{c}(z) + h_0 \in \C(z)$, contradicting the natural boundary $|z| = 1$.""":
    r"""令 $\tilde{c}(z) := -c_\beta(z)/A_\beta \in \C(z)$ 并同乘 $2^W/A_\beta$ 得 $2^j \tilde{c}(z^2) = \tilde{c}(z) + 2^j r_j(z)$。由此 $h(z) := y_j(z) - \tilde{c}(z)$ 在 $0$ 附近亚纯且满足 $h(z^2) = 2^{-j} h(z)$。展开 $h(z) = \sum_{n \ge n_0} h_n z^n$，比较首项迫使 $n_0 \ge 0$，再由 $2$-进下降迫使一切 $n \ge 1$ 有 $h_n = 0$，故 $h(z) \equiv h_0$ 为常数，从而 $y_j(z) = \tilde{c}(z) + h_0 \in \C(z)$，与 $|z| = 1$ 为自然边界矛盾。""",

    r"""Proposition~\ref{prop:mahler-hyper} highlights the structural mismatch separating $\pi$ from automatic constants in existing transcendence theorems. First, at $z = 1/2$, the ordinary power series $\sum_{n=1}^\infty p_n (1/2)^n$ diverges $p$-adically for every prime $p$ (having $|p_{4k+1} 2^{-(4k+1)}|_2 = 2^{4k+1} \to \infty$ and $|p_{4k+1} 2^{-(4k+1)}|_p = 1$ for odd $p$), whereas the rational-function Mahler series $\sum_{m=0}^\infty 2^{3\cdot 2^m}/(2^{4\cdot 2^m} - 1)$ converges $2$-adically (its $m$-th term has $2$-adic valuation $3\cdot 2^m \to \infty$) while still diverging $p$-adically at every odd prime $p$. Second, value-independence theorems for Mahler functions (Nishioka~\cite{nishioka1996}, Adamczewski--Faverjon~\cite{adamczewski-faverjon2017,adamczewski-faverjon2026}) govern algebraic relations among values of Mahler functions at algebraic points (excluding $D$-finite Tate-period functions~\cite{brown2017} such as $\arctan z$ and $\log(1+z)$), while differential-algebraic tools require $D$-finiteness (excluded for $F_{\mathrm{PF}}(z)$ by Proposition~\ref{prop:mahler-hyper} and for Rudin--Shapiro by~\cite{dreyfus-hardouin-roques2018}, paralleling Kempner-type boundaries~\cite{kempner1916}). Thus neither framework provides hypotheses bridging $\pi$ and $F_{\mathrm{PF}}(1/2)$, completing Proposition~\ref{prop:analytic-barriers}. Table~\ref{tab:barriers} summarizes the landscape of analytic mechanisms and obstructions.""":
    r"""命题~\ref{prop:mahler-hyper} 凸显了现有超越定理中将 $\pi$ 与自动机常数分隔开的结构失配。第一，在 $z = 1/2$ 处，普通幂级数 $\sum_{n=1}^\infty p_n (1/2)^n$ 对每个素数 $p$ 均 $p$-进发散（因 $|p_{4k+1} 2^{-(4k+1)}|_2 = 2^{4k+1} \to \infty$，且对奇素数 $p$ 有 $|p_{4k+1} 2^{-(4k+1)}|_p = 1$），而有理函数 Mahler 级数 $\sum_{m=0}^\infty 2^{3\cdot 2^m}/(2^{4\cdot 2^m} - 1)$ 则 $2$-进收敛（其第 $m$ 项的 $2$-进赋值为 $3\cdot 2^m \to \infty$），但在每个奇素数 $p$ 处仍 $p$-进发散。第二，Mahler 函数的值独立性定理（Nishioka~\cite{nishioka1996}、Adamczewski--Faverjon~\cite{adamczewski-faverjon2017,adamczewski-faverjon2026}）刻画的是 Mahler 函数在代数点处取值之间的代数关系（不包含 $\arctan z$ 与 $\log(1+z)$ 等 $D$-有限 Tate 周期函数~\cite{brown2017}），而微分代数工具要求 $D$-有限性（由命题~\ref{prop:mahler-hyper} 排除 $F_{\mathrm{PF}}(z)$，由~\cite{dreyfus-hardouin-roques2018} 排除 Rudin--Shapiro，与 Kempner 型自然边界~\cite{kempner1916} 相呼应）。因此两类框架均未提供连接 $\pi$ 与 $F_{\mathrm{PF}}(1/2)$ 的假设，命题~\ref{prop:analytic-barriers} 证毕。表~\ref{tab:barriers} 汇总了各类解析机制与障碍的全貌。""",

    r"""Summary of prime-component equidistribution and analytic barriers for $\pi$.""":
    r"""面向 $\pi$ 的素数分量等分布与解析障碍汇总。""",

    r"""Channel""":
    r"""通道""",

    r"""Positive Result""":
    r"""正面结果""",

    r"""Structural Obstruction""":
    r"""结构障碍""",

    r"""Reference""":
    r"""文献 / 位置""",

    r"""Euler--Beta CRT""":
    r"""Euler--Beta CRT""",

    r"""Full flat/active law + multi-base equidist.""":
    r"""完备平坦/活跃律 + 多进制等分布""",

    r"""$D_n^{(R)}$ ($p > 2K+1$); $Z_n^{\mathrm{all}}$ ($p \le 6K+1$)""":
    r"""$D_n^{(R)}$（$p > 2K+1$）；$Z_n^{\mathrm{all}}$（$p \le 6K+1$）""",

    r"""Thms~\ref{thm:euler-beta-crt}--\ref{thm:intact-barriers}""":
    r"""定理~\ref{thm:euler-beta-crt}--\ref{thm:intact-barriers}""",

    r"""Hexadecimal BBP $H_n$""":
    r"""十六进制 BBP $H_n$""",

    r"""Shift conjugacy, $p \ge 7$ coprimality""":
    r"""移位共轭、$p \ge 7$ 互素性""",

    r"""Odd-denom. $Z_n = G_n - \frac{1}{8n+7} \to 0$""":
    r"""奇分母零关系 $Z_n = G_n - \frac{1}{8n+7} \to 0$""",

    r"""Props.~\ref{prop:bbp-basic}--\ref{prop:zn-crt}""":
    r"""命题~\ref{prop:bbp-basic}--\ref{prop:zn-crt}""",

    r"""Gauss disk $C(q)$""":
    r"""Gauss 圆盘 $C(q)$""",

    r"""$D_4$ mod $8$ law + drift $-c_\square$""":
    r"""$D_4$ 模 $8$ 律 + 负漂移 $-c_\square$""",

    r"""Scaled $C_x(q)$ matches all $x > 0$""":
    r"""缩放 $C_x(q)$ 复现所有 $x > 0$""",

    r"""Prop.~\ref{prop:disk-barrier}(1)--(2)""":
    r"""命题~\ref{prop:disk-barrier}(1)--(2)""",

    r"""Dirichlet hyperbola""":
    r"""Dirichlet 双曲线法""",

    r"""$\pm 2$ cancel; $\Sigma_1^*, \Sigma_2^* \ll q^{-1/3}\log q$""":
    r"""$\pm 2$ 相消；$\Sigma_1^*, \Sigma_2^* \ll q^{-1/3}\log q$""",

    r"""$\log Q_L(b^n) \gtrsim \frac{1}{2} b^n$""":
    r"""$\log Q_L(b^n) \gtrsim \frac{1}{2} b^n$""",

    r"""Prop.~\ref{prop:disk-barrier}(3)""":
    r"""命题~\ref{prop:disk-barrier}(3)""",

    r"""AGM tower""":
    r"""AGM 塔""",

    r"""$2$-adic degree $[K_k:\Q] = 2^{k+1}$""":
    r"""$2$-进次数 $[K_k:\Q] = 2^{k+1}$""",

    r"""Budget $4^k \gg 2^k$; $\Pi([0.6,1]) \supset [3,4]$""":
    r"""预算 $4^k \gg 2^k$；$\Pi([0.6,1]) \supset [3,4]$""",

    r"""Prop.~\ref{prop:agm-barrier}""":
    r"""命题~\ref{prop:agm-barrier}""",

    r"""Mahler series""":
    r"""Mahler 级数""",

    r"""$F_{\mathrm{PF}}(1/2)$ has $\mu = 2$, $\mu_2 = 1$""":
    r"""$F_{\mathrm{PF}}(1/2)$ 满足 $\mu = 2, \mu_2 = 1$""",

    r"""Hypertranscendental; $|z|=1$ wall""":
    r"""超超越；$|z|=1$ 自然边界""",

    r"""Prop.~\ref{prop:mahler-hyper}""":
    r"""命题~\ref{prop:mahler-hyper}""",

    r"""Self-Contained \texorpdfstring{$(c, \beta)$}{(c, beta)}-Potential Games and Hausdorff Dimension One""":
    r"""自洽 $(c, \beta)$-势博弈与满 Hausdorff 维数""",

    r"""To prove Theorem~\ref{thm:all-base-barrier} cleanly on paper without invoking external metric-space machinery, we develop a self-contained one-dimensional $(c, \beta)$-potential game adapted from~\cite{schmidt1966,broderick-fishman-kleinbock-reich-weiss2012,fishman-simmons-urbanski2018}.""":
    r"""为在纸面上自洽证明定理~\ref{thm:all-base-barrier} 而不借助外部度量空间框架，我们发展一套改编自~\cite{schmidt1966,broderick-fishman-kleinbock-reich-weiss2012,fishman-simmons-urbanski2018} 的自洽一维 $(c, \beta)$-势博弈。""",

    r"""Game rules and countable intersection stability""":
    r"""博弈规则与可数交稳定性""",

    r"""Fix $c > 0$ and $\beta \in (0, 1/4)$. A closed ball $B = [x - \rho, x + \rho]$ has center $x \in \R$ and radius $\rho > 0$; an open ball $A = (a - r, a + r)$ has radius $\mathrm{rad}(A) = r > 0$. In the \emph{$(c, \beta)$-potential game} for a target set $S \subseteq \R$ starting from an initial closed ball $B_0$:""":
    r"""固定 $c > 0$ 与 $\beta \in (0, 1/4)$。闭球 $B = [x - \rho, x + \rho]$ 的中心为 $x \in \R$、半径为 $\rho > 0$；开球 $A = (a - r, a + r)$ 的半径为 $\mathrm{rad}(A) = r > 0$。从初始闭球 $B_0$ 出发、面向目标集 $S \subseteq \R$ 的\emph{$(c, \beta)$-势博弈}规则如下：""",

    r"""On turn $k \ge 0$, given Bob's closed ball $B_k$ of radius $\rho_k > 0$, Alice chooses a countable (possibly empty) family $\mathcal{A}_k$ of open balls satisfying the \emph{$c$-potential budget}""":
    r"""在第 $k \ge 0$ 回合，给定 Bob 的半径为 $\rho_k > 0$ 的闭球 $B_k$，Alice 选择一个可数（可空）开球族 $\mathcal{A}_k$，满足\emph{$c$-势预算}""",

    r"""Bob then chooses a closed ball $B_{k+1} \subseteq B_k$ of radius $\rho_{k+1} \ge \beta \rho_k$, subject to $\rho_k \to 0$ as $k \to \infty$.""":
    r"""随后 Bob 选择闭球 $B_{k+1} \subseteq B_k$，其半径满足 $\rho_{k+1} \ge \beta \rho_k$，并满足当 $k \to \infty$ 时 $\rho_k \to 0$。""",

    r"""Alice \emph{wins} for $S$ if the unique point $x_\infty \in \bigcap_{k=0}^\infty B_k$ satisfies $x_\infty \in S \cup \bigcup_{k=0}^\infty \bigcup_{A \in \mathcal{A}_k} A$.""":
    r"""若唯一极限点 $x_\infty \in \bigcap_{k=0}^\infty B_k$ 满足 $x_\infty \in S \cup \bigcup_{k=0}^\infty \bigcup_{A \in \mathcal{A}_k} A$，则称 Alice 对 $S$ \emph{获胜}。""",

    r"""We say $S$ is \emph{$(c, \beta)$-winning on $B_0$} if Alice has a winning strategy starting from $B_0$, and \emph{$c$-potential winning} if $S$ is $(c, \beta)$-winning on every closed ball $B_0$ for every $\beta \in (0, 1/4)$.""":
    r"""若 Alice 从 $B_0$ 出发存在必胜策略，则称 $S$ 在 $B_0$ 上是\emph{$(c, \beta)$-必胜的}；若对任意 $\beta \in (0, 1/4)$ 与任意闭球 $B_0$，$S$ 均在 $B_0$ 上是 $(c, \beta)$-必胜的，则称 $S$ 是\emph{$c$-势必胜的}。""",

    r"""Countable intersection stability""":
    r"""可数交稳定性""",

    r"""Let $c > 0$, $\beta > 0$, and let $B_0$ be a closed ball.""":
    r"""设 $c > 0$、$\beta > 0$，且 $B_0$ 为闭球。""",

    r"""If $S_0, S_1, \dots \subseteq \R$ are sets such that each $S_j$ is $\bigl(c,\, 2^{-(j+1)/c}\beta\bigr)$-winning on $B_0$, then $\bigcap_{j=0}^\infty S_j$ is $(c, \beta)$-winning on $B_0$.""":
    r"""若集合 $S_0, S_1, \dots \subseteq \R$ 满足每个 $S_j$ 在 $B_0$ 上皆为 $\bigl(c,\, 2^{-(j+1)/c}\beta\bigr)$-必胜，则 $\bigcap_{j=0}^\infty S_j$ 在 $B_0$ 上是 $(c, \beta)$-必胜的。""",

    r"""Any countable intersection of $c$-potential winning sets is $c$-potential winning.""":
    r"""任意可数个 $c$-势必胜集的交仍是 $c$-势必胜的。""",

    r"""Set $\beta_j := 2^{-(j+1)/c}\beta < \beta$ ($j \ge 0$). Every legal Bob play $(B_k)$ in the $(c, \beta)$-game satisfies $\rho_{k+1} \ge \beta\rho_k \ge \beta_j\rho_k$, so it is automatically a legal Bob play in the $(c, \beta_j)$-game. On turn $k$, Alice plays the countable union $\mathcal{A}_k := \bigcup_{j=0}^\infty \mathcal{A}_k^{(j)}$ of her $(c, \beta_j)$-winning moves for $S_j$ on $(B_0, \dots, B_k)$. Its total $c$-potential is bounded by""":
    r"""令 $\beta_j := 2^{-(j+1)/c}\beta < \beta$（$j \ge 0$）。$(c, \beta)$-博弈中 Bob 的任意合法着法 $(B_k)$ 满足 $\rho_{k+1} \ge \beta\rho_k \ge \beta_j\rho_k$，故自动成为 $(c, \beta_j)$-博弈中的合法着法。在第 $k$ 回合，Alice 走出她在 $(B_0, \dots, B_k)$ 上针对各 $S_j$ 的 $(c, \beta_j)$-必胜着法之可数并 $\mathcal{A}_k := \bigcup_{j=0}^\infty \mathcal{A}_k^{(j)}$。其总 $c$-势满足""",

    r"""If $x_\infty \in \bigcap_k B_k$ avoids $\bigcup_{k, A \in \mathcal{A}_k} A$, then it avoids Alice's deleted balls in every $j$-th game, so $x_\infty \in S_j$ for all $j \ge 0$, proving~(1). Part~(2) follows immediately since $\beta_j \in (0, 1/4)$ whenever $\beta \in (0, 1/4)$.""":
    r"""若 $x_\infty \in \bigcap_k B_k$ 避开 $\bigcup_{k, A \in \mathcal{A}_k} A$，则它避开了第 $j$ 场博弈中 Alice 删去的所有开球，故对一切 $j \ge 0$ 有 $x_\infty \in S_j$，证得~(1)。只要 $\beta \in (0, 1/4)$ 便有 $\beta_j \in (0, 1/4)$，从而立即得出~(2)。""",

    r"""Dyadic pruning and full Hausdorff dimension""":
    r"""二进剪枝与满 Hausdorff 维数""",

    r"""Fix a closed interval $[u, v]$ ($u < v$) and an integer $m \ge 2$, and set $B := 2^m$ and $\beta := 1/B = 2^{-m}$. For each level $k \ge 0$ and index $0 \le \mathrm{idx} < B^k$, define the closed dyadic cell""":
    r"""固定闭区间 $[u, v]$（$u < v$）与整数 $m \ge 2$，令 $B := 2^m$ 与 $\beta := 1/B = 2^{-m}$。对每个层级 $k \ge 0$ 及下标 $0 \le \mathrm{idx} < B^k$，定义闭二进单元""",

    r"""The following elementary overlap bound controls how many adjacent grid cells an open interval can intersect.""":
    r"""以下初等重叠界控制单个开区间至多能与多少个相邻网格单元相交。""",

    r"""Open-ball grid overlap bound""":
    r"""开球与网格的重叠界""",

    r"""Let $a \in \R$, $w > 0$, $N \ge 0$, and let $A = (c_0 - r, c_0 + r)$ be an open ball. The number of indices $i \in \{0, \dots, N-1\}$ such that $A \cap [a + w i, a + w(i+1)] \ne \varnothing$ is at most $2$ when $2r \le w$, and at most $\lfloor 2r/w \rfloor + 2$ in general.""":
    r"""设 $a \in \R$、$w > 0$、$N \ge 0$，且 $A = (c_0 - r, c_0 + r)$ 为开球。满足 $A \cap [a + w i, a + w(i+1)] \ne \varnothing$ 的下标 $i \in \{0, \dots, N-1\}$ 的个数在 $2r \le w$ 时至多为 $2$，在一般情形下至多为 $\lfloor 2r/w \rfloor + 2$。""",

    r"""If $i_1 \le i_2$ both satisfy $A \cap [a + w i, a + w(i+1)] \ne \varnothing$, pick $x_1 \in A \cap [a + w i_1, a + w(i_1+1)]$ and $x_2 \in A \cap [a + w i_2, a + w(i_2+1)]$. Then $w(i_2 - i_1 - 1) \le x_2 - x_1 < 2r$, so $i_2 - i_1 < 2r/w + 1$. When $2r \le w$, this gives $i_2 - i_1 < 2$, hence $i_2 - i_1 \le 1$ (at most $2$ indices); in general $i_2 - i_1 \le \lfloor 2r/w \rfloor + 1$ (at most $\lfloor 2r/w\rfloor + 2$ indices).""":
    r"""若 $i_1 \le i_2$ 均满足 $A \cap [a + w i, a + w(i+1)] \ne \varnothing$，取 $x_1 \in A \cap [a + w i_1, a + w(i_1+1)]$ 与 $x_2 \in A \cap [a + w i_2, a + w(i_2+1)]$。则 $w(i_2 - i_1 - 1) \le x_2 - x_1 < 2r$，故 $i_2 - i_1 < 2r/w + 1$。当 $2r \le w$ 时得 $i_2 - i_1 < 2$，即 $i_2 - i_1 \le 1$（至多 $2$ 个下标）；一般情形下 $i_2 - i_1 \le \lfloor 2r/w \rfloor + 1$（至多 $\lfloor 2r/w\rfloor + 2$ 个下标）。""",

    r"""For any ancestor moves $\mathcal{A}_0, \dots, \mathcal{A}_{k-1}$ and a level $k$ cell $J$ of radius $\rho_k$, define the \emph{accumulated small-ball potential}""":
    r"""对任意先辈回合着法 $\mathcal{A}_0, \dots, \mathcal{A}_{k-1}$ 以及半径为 $\rho_k$ 的第 $k$ 层单元 $J$，定义\emph{累积小球势}""",

    r"""Inductive dyadic subtree pruning""":
    r"""归纳二进子树剪枝""",

    r"""Let $u < v$, $0 < c < 1$, and $m \ge 2$ satisfy""":
    r"""设 $u < v$、$0 < c < 1$ 及 $m \ge 2$ 满足""",

    r"""Suppose a level $k$ cell $J$ of radius $\rho_k$ obeys $\Phi_k(J) \le \frac{1}{12} \rho_k^c$, and Alice plays a legal move $\mathcal{A}_k$ obeying $\sum_{A \in \mathcal{A}_k} \mathrm{rad}(A)^c \le (\beta \rho_k)^c = \rho_{k+1}^c$. Then among the $B = 2^m$ level $(k+1)$ children $J'$ of $J$, at least $2^{m-1} = B/2$ children simultaneously:""":
    r"""设半径为 $\rho_k$ 的第 $k$ 层单元 $J$ 满足 $\Phi_k(J) \le \frac{1}{12} \rho_k^c$，且 Alice 走出合法着法 $\mathcal{A}_k$ 满足 $\sum_{A \in \mathcal{A}_k} \mathrm{rad}(A)^c \le (\beta \rho_k)^c = \rho_{k+1}^c$。则在 $J$ 的 $B = 2^m$ 个第 $(k+1)$ 层子单元 $J'$ 中，至少有 $2^{m-1} = B/2$ 个子单元同时满足：""",

    r"""are disjoint from every ball $A \in \bigcup_{j=0}^{k-1} \mathcal{A}_j$ with $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$;""":
    r"""与 $\bigcup_{j=0}^{k-1} \mathcal{A}_j$ 中每个满足 $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$ 的开球 $A$ 均不相交；""",

    r"""preserve the potential invariant $\Phi_{k+1}(J') \le \frac{1}{12} \rho_{k+1}^c$.""":
    r"""保持势不变量 $\Phi_{k+1}(J') \le \frac{1}{12} \rho_{k+1}^c$。""",

    r"""Every $A \in \mathcal{A}_k$ has $\mathrm{rad}(A)^c \le \rho_{k+1}^c$, hence $\mathrm{rad}(A) \le \rho_{k+1}$. We count the children $J'$ (each of width $w = 2\rho_{k+1}$) violating~(1) or~(2).""":
    r"""每个 $A \in \mathcal{A}_k$ 均满足 $\mathrm{rad}(A)^c \le \rho_{k+1}^c$，故 $\mathrm{rad}(A) \le \rho_{k+1}$。我们统计（各自宽为 $w = 2\rho_{k+1}$ 的）子单元 $J'$ 中违背~(1) 或~(2) 的数目。""",

    r"""\emph{Type (a) (violation of~(1)).} For each ball $A$ contributing to $\Phi_k(J)$ with $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$, Lemma~\ref{lem:grid-hit} bounds the number of children $J'$ meeting $A$ by $\mathrm{rad}(A)/\rho_{k+1} + 2 < 3\,\mathrm{rad}(A)/\rho_{k+1}$. Since $0 < c < 1$ and $\mathrm{rad}(A) \le \rho_k = B \rho_{k+1}$, we have""":
    r"""\emph{(a) 类（违背~(1)）。} 对每个贡献于 $\Phi_k(J)$ 且满足 $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$ 的开球 $A$，引理~\ref{lem:grid-hit} 给出与 $A$ 相交的子单元 $J'$ 个数不超过 $\mathrm{rad}(A)/\rho_{k+1} + 2 < 3\,\mathrm{rad}(A)/\rho_{k+1}$。因 $0 < c < 1$ 且 $\mathrm{rad}(A) \le \rho_k = B \rho_{k+1}$，有""",

    r"""Summing over all resolved balls $A$ (whose total $c$-potential is at most $\Phi_k(J) \le \frac{1}{12}\rho_k^c = \frac{1}{12} B^c \rho_{k+1}^c$) bounds the number of Type (a) children by $3 B^{1-c} \cdot \frac{1}{12} B^c = \frac{1}{4} B$.""":
    r"""对所有已清算的开球 $A$（其总 $c$-势不超过 $\Phi_k(J) \le \frac{1}{12}\rho_k^c = \frac{1}{12} B^c \rho_{k+1}^c$）求和，得 (a) 类子单元个数至多为 $3 B^{1-c} \cdot \frac{1}{12} B^c = \frac{1}{4} B$。""",

    r"""\emph{Type (b) (violation of~(2)).} Every ball $A$ contributing to $\Phi_{k+1}(J')$ has $\mathrm{rad}(A) \le \rho_{k+1} = w/2$ and therefore meets at most $2$ children $J'$ by Lemma~\ref{lem:grid-hit}. Summing $\Phi_{k+1}(J')$ over all $B$ children $J'$ gives""":
    r"""\emph{(b) 类（违背~(2)）。} 每个贡献于 $\Phi_{k+1}(J')$ 的开球 $A$ 皆满足 $\mathrm{rad}(A) \le \rho_{k+1} = w/2$，故由引理~\ref{lem:grid-hit} 至多与 $2$ 个子单元 $J'$ 相交。将 $\Phi_{k+1}(J')$ 对全部 $B$ 个子单元 $J'$ 求和得""",

    r"""By Markov's inequality, the number of children with $\Phi_{k+1}(J') > \frac{1}{12}\rho_{k+1}^c$ is at most $12 \cdot 2\bigl(\frac{1}{12} B^c + 1\bigr) = 2 B^c + 24 \le \frac{1}{4} B$ by~\eqref{eq:pruning-cond}.""":
    r"""由 Markov 不等式与~\eqref{eq:pruning-cond}，满足 $\Phi_{k+1}(J') > \frac{1}{12}\rho_{k+1}^c$ 的子单元个数至多为 $12 \cdot 2\bigl(\frac{1}{12} B^c + 1\bigr) = 2 B^c + 24 \le \frac{1}{4} B$。""",

    r"""Removing Type (a) and Type (b) children leaves at least $B - \frac{1}{4} B - \frac{1}{4} B = 2^{m-1}$ surviving children.""":
    r"""剔除 (a) 类与 (b) 类子单元后，至少留存 $B - \frac{1}{4} B - \frac{1}{4} B = 2^{m-1}$ 个子单元。""",

    r"""Hausdorff dimension of potential-winning sets""":
    r"""势必胜集的 Hausdorff 维数""",

    r"""Let $u < v$ and $0 < c < 1$.""":
    r"""设 $u < v$ 且 $0 < c < 1$。""",

    r"""If $m \ge 2$ satisfies~\eqref{eq:pruning-cond} and $S \subseteq \R$ is $(c, 2^{-m})$-winning on $[u, v]$, then there exists a $2^{m-1}$-ary regular Cantor subtree $K_{\mathcal{T}} \subseteq S \cap [u, v]$ with $\dim_H(S \cap [u, v]) \ge \dim_H(K_{\mathcal{T}}) \ge 1 - 1/m$.""":
    r"""若 $m \ge 2$ 满足~\eqref{eq:pruning-cond} 且 $S \subseteq \R$ 在 $[u, v]$ 上是 $(c, 2^{-m})$-必胜的，则存在 $2^{m-1}$-叉正则 Cantor 子树 $K_{\mathcal{T}} \subseteq S \cap [u, v]$，使得 $\dim_H(S \cap [u, v]) \ge \dim_H(K_{\mathcal{T}}) \ge 1 - 1/m$。""",

    r"""If $S \subseteq \R$ is $c$-potential winning, then $\dim_H(S \cap [u, v]) = 1$.""":
    r"""若 $S \subseteq \R$ 是 $c$-势必胜的，则 $\dim_H(S \cap [u, v]) = 1$。""",

    r"""For~(1), fix Alice's $(c, 2^{-m})$-winning strategy on $B_0 = [u, v]$ ($\Phi_0(B_0) = 0$). Applying Lemma~\ref{lem:pruning} inductively constructs a regular subtree $\mathcal{T}$ in which every level $k$ node has exactly $M := 2^{m-1}$ distinct children among the $B = 2^m$ level $(k+1)$ subcells of $J$, with every branch $(B_k)$ forming a legal Bob play that avoids every open ball $A \in \mathcal{A}_j$ ($j \ge 0$): indeed, each $A \in \mathcal{A}_j$ has $\mathrm{rad}(A) \le \rho_{j+1}$, so there is a unique level $k \ge j+1$ with $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$, at which step~(1) of Lemma~\ref{lem:pruning} keeps $B_{k+1}$ disjoint from $A$. Because Alice wins, every branch limit $x_\infty \in \bigcap_k B_k$ lies in $S \cap [u, v]$, giving a continuous map $\pi : \{1, \dots, M\}^\N \to S \cap [u, v]$ onto its compact image $K_{\mathcal{T}} := \pi(\{1, \dots, M\}^\N)$ (adjacent closed dyadic cells share an endpoint, so $\pi$ is a continuous surjection onto $K_{\mathcal{T}}$, which suffices for the mass-distribution bound below).""":
    r"""对于~(1)，固定 Alice 在 $B_0 = [u, v]$（$\Phi_0(B_0) = 0$）上的 $(c, 2^{-m})$-必胜策略。归纳应用引理~\ref{lem:pruning} 构造出一棵正则子树 $\mathcal{T}$，其中每个第 $k$ 层节点 $J$ 在其 $B = 2^m$ 个第 $(k+1)$ 层子单元中恰有 $M := 2^{m-1}$ 个互异子节点，且每条分支 $(B_k)$ 均为避开一切开球 $A \in \mathcal{A}_j$（$j \ge 0$）的 Bob 合法着法：事实上，每个 $A \in \mathcal{A}_j$ 均满足 $\mathrm{rad}(A) \le \rho_{j+1}$，故存在唯一层级 $k \ge j+1$ 使 $\rho_{k+1} < \mathrm{rad}(A) \le \rho_k$，在此步引理~\ref{lem:pruning} 的~(1) 保证 $B_{k+1}$ 与 $A$ 不交。因 Alice 获胜，每条分支的极限 $x_\infty \in \bigcap_k B_k$ 必落入 $S \cap [u, v]$，从而给出连续映射 $\pi : \{1, \dots, M\}^\N \to S \cap [u, v]$ 满射至紧像 $K_{\mathcal{T}} := \pi(\{1, \dots, M\}^\N)$（相邻闭二进单元共享端点，故 $\pi$ 是到 $K_{\mathcal{T}}$ 的连续满射，这对下文的质量分布下界已完全足够）。""",

    r"""To bound $\dim_H(K_{\mathcal{T}})$ from below, push forward the uniform product probability measure $\tilde{\nu}$ on $\{1, \dots, M\}^\N$ to $\nu := \pi_*\tilde{\nu}$ on $K_{\mathcal{T}}$. Let $U \subset \R$ be any nonempty set with $0 < \operatorname{diam}(U) < v - u$, and pick $k \ge 0$ such that $(v - u)/B^{k+1} \le \operatorname{diam}(U) < (v - u)/B^k$. Because $U$ has diameter strictly less than the level $k$ cell width $w_k = (v - u)/B^k$, it intersects at most $2$ closed level $k$ cells of $\mathcal{T}$. Since $\pi^{-1}(U)$ is covered by the corresponding at most $2$ cylinder sets of $\tilde{\nu}$-measure $M^{-k}$ each, and $M = B^{1 - 1/m}$, we obtain""":
    r"""为给出 $\dim_H(K_{\mathcal{T}})$ 的下界，将 $\{1, \dots, M\}^\N$ 上的均匀乘积概率测度 $\tilde{\nu}$ 前推至 $K_{\mathcal{T}}$ 上的 $\nu := \pi_*\tilde{\nu}$。任取非空集合 $U \subset \R$ 满足 $0 < \operatorname{diam}(U) < v - u$，并取 $k \ge 0$ 使 $(v - u)/B^{k+1} \le \operatorname{diam}(U) < (v - u)/B^k$。因 $U$ 的直径严格小于第 $k$ 层单元宽度 $w_k = (v - u)/B^k$，故它至多与 $\mathcal{T}$ 的 $2$ 个第 $k$ 层闭单元相交。从而 $\pi^{-1}(U)$ 被对应的至多 $2$ 个 $\tilde{\nu}$-测度均为 $M^{-k}$ 的柱集覆盖，结合 $M = B^{1 - 1/m}$ 得""",

    r"""Summing over any countable cover $\{U_i\}$ of $K_{\mathcal{T}}$ yields""":
    r"""对 $K_{\mathcal{T}}$ 的任意可数覆盖 $\{U_i\}$ 求和得""",

    r"""proving $\mathcal{H}^{1 - 1/m}(K_{\mathcal{T}}) > 0$ and hence $\dim_H(S \cap [u, v]) \ge \dim_H(K_{\mathcal{T}}) \ge 1 - 1/m$.""":
    r"""从而证得 $\mathcal{H}^{1 - 1/m}(K_{\mathcal{T}}) > 0$，于是 $\dim_H(S \cap [u, v]) \ge \dim_H(K_{\mathcal{T}}) \ge 1 - 1/m$。""",

    r"""For~(2), since $c < 1$, condition~\eqref{eq:pruning-cond} holds for all sufficiently large $m$, so $\dim_H(S \cap [u, v]) \ge \sup_{m \ge m_0}(1 - 1/m) = 1$, while $\dim_H(S \cap [u, v]) \le \dim_H(\R) = 1$.""":
    r"""对于~(2)，因 $c < 1$，条件~\eqref{eq:pruning-cond} 对所有充分大 $m$ 成立，故 $\dim_H(S \cap [u, v]) \ge \sup_{m \ge m_0}(1 - 1/m) = 1$，而显然 $\dim_H(S \cap [u, v]) \le \dim_H(\R) = 1$。""",

    r"""Missing-digit Cantor sets""":
    r"""缺数字 Cantor 集""",

    r"""Replacing dyadic bisection ($b_0 = s = 2$, $\alpha = 1$) in Lemma~\ref{lem:pruning} and Theorem~\ref{thm:pg-dim} by any base $b_0 \ge 3$ and digit subset $\Sigma \subseteq \{0, \dots, b_0 - 1\}$ of size $s = |\Sigma| \ge 2$ ($\alpha = \frac{\log s}{\log b_0}$, $B = b_0^m$, $s^m = B^\alpha$) yields $\dim_H(S \cap K_\Sigma([u, v])) = \alpha$ whenever $S$ is $c$-potential winning for some $c \in (0, \alpha)$. Indeed, for any open ball $A$ of radius $r$ with $\rho_{k+1} < r \le \rho_k$ inside an allowed level $k$ cell $J$ of width $w_k = 2\rho_k$, choosing $t \in \{0, \dots, m-1\}$ with $b_0^{-t-1} w_k < 2r \le b_0^{-t} w_k$ covers $A$ by at most $2$ allowed sub-cells at depth $t$ (Lemma~\ref{lem:grid-hit}), each containing $s^{m-t} = (b_0^{m-t})^\alpha < s (r/\rho_{k+1})^\alpha$ allowed level $(k+1)$ descendants, so $A$ meets at most $2s (r/\rho_{k+1})^\alpha \le 2s B^{\alpha - c} (r/\rho_{k+1})^c$ allowed children. Running Lemma~\ref{lem:pruning} with potential threshold $\frac{1}{8s}\rho_k^c$ therefore removes at most $\frac{1}{4} s^m$ Type~(a) and (for large $m$, since $c < \alpha$) at most $2 B^c + 16s \le \frac{1}{4} s^m$ Type~(b) allowed children, preserving a $\lceil s^m / 2 \rceil$-ary regular subtree of dimension at least $\alpha - \frac{\log 2}{m\log b_0} \to \alpha$.""":
    r"""将引理~\ref{lem:pruning} 与定理~\ref{thm:pg-dim} 中的二进剖分（$b_0 = s = 2$，$\alpha = 1$）替换为任意进制 $b_0 \ge 3$ 与大小为 $s = |\Sigma| \ge 2$ 的数字子集 $\Sigma \subseteq \{0, \dots, b_0 - 1\}$（$\alpha = \frac{\log s}{\log b_0}$、$B = b_0^m$、$s^m = B^\alpha$），每当 $S$ 对某个 $c \in (0, \alpha)$ 是 $c$-势必胜的，即得 $\dim_H(S \cap K_\Sigma([u, v])) = \alpha$。事实上，对宽度 $w_k = 2\rho_k$ 的容许第 $k$ 层单元 $J$ 内任意半径满足 $\rho_{k+1} < r \le \rho_k$ 的开球 $A$，选取 $t \in \{0, \dots, m-1\}$ 使 $b_0^{-t-1} w_k < 2r \le b_0^{-t} w_k$，由引理~\ref{lem:grid-hit} 可用深度 $t$ 处至多 $2$ 个容许子单元覆盖 $A$，每个包含 $s^{m-t} = (b_0^{m-t})^\alpha < s (r/\rho_{k+1})^\alpha$ 个第 $(k+1)$ 层容许后代，故 $A$ 至多与 $2s (r/\rho_{k+1})^\alpha \le 2s B^{\alpha - c} (r/\rho_{k+1})^c$ 个容许子单元相交。以势阈值 $\frac{1}{8s}\rho_k^c$ 运行引理~\ref{lem:pruning} 至多删去 $\frac{1}{4} s^m$ 个~(a) 类以及（当 $m$ 充分大时，因 $c < \alpha$）至多 $2 B^c + 16s \le \frac{1}{4} s^m$ 个~(b) 类容许子单元，从而保留一棵维数至少为 $\alpha - \frac{\log 2}{m\log b_0} \to \alpha$ 的 $\lceil s^m / 2 \rceil$-叉正则子树。""",

    r"""Left: inductive dyadic $(c, 2^{-m})$-potential pruning (Lemma~\ref{lem:pruning} and Theorem~\ref{thm:pg-dim}), removing at most $\frac{1}{4}B$ Type (a) and $\frac{1}{4}B$ Type (b) children to preserve a $2^{m-1}$-ary Cantor subtree of Hausdorff dimension at least $1 - 1/m$. Right: countable intersection of $c$-potential winning families producing the simultaneous all-base dimension-one Diophantine barrier (Theorem~\ref{thm:all-base-barrier}).""":
    r"""左图：归纳二进 $(c, 2^{-m})$-势剪枝（引理~\ref{lem:pruning} 与定理~\ref{thm:pg-dim}），至多剔除 $\frac{1}{4}B$ 个 (a) 类与 $\frac{1}{4}B$ 个 (b) 类子单元，从而留存 Hausdorff 维数至少为 $1 - 1/m$ 的 $2^{m-1}$-叉 Cantor 子树。右图：通过 $c$-势必胜族的可数交构造同时全进制满维丢番图障碍（定理~\ref{thm:all-base-barrier}）。""",

    r"""Simultaneous All-Base Dimension-One Diophantine Barrier""":
    r"""同时全进制满维丢番图障碍""",

    r"""We now verify that every constituent family of $\mathcal{B}_{\mathrm{all}}$ and $\mathcal{B}_{\mathrm{all}}^*$ is $c$-potential winning for every $c > 0$, while each fixed-word set $U_{b, M_b(m)}$ entering $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ satisfies a local $(1/2, \beta_b)$-winning budget on $[0, 1]$ (a fixed $U_{b,M}$ cannot be globally $c$-potential winning for $0 < c < 1$, since an initial closed ball $B_0$ can lie entirely inside a forbidden interval $J_{n,t}$), proving Theorem~\ref{thm:all-base-barrier}.""":
    r"""本节验证 $\mathcal{B}_{\mathrm{all}}$ 与 $\mathcal{B}_{\mathrm{all}}^*$ 的每个组成族对任意 $c > 0$ 皆为 $c$-势必胜集，而进入 $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ 的每个固定字集 $U_{b, M_b(m)}$ 在 $[0, 1]$ 上满足局部 $(1/2, \beta_b)$-必胜预算（固定的 $U_{b,M}$ 对 $0 < c < 1$ 不能是全局 $c$-势必胜的，因为初始闭球 $B_0$ 可能完全落入某个禁用区间 $J_{n,t}$ 内部），从而完成定理~\ref{thm:all-base-barrier} 的证明。""",

    r"""Transcendental numbers, badly approximable numbers, and two-sided Ridout sets""":
    r"""超越数、坏逼近数与双边 Ridout 集合""",

    r"""Countable complements and $\Bad$""":
    r"""可数集补集与 $\Bad$""",

    r"""For every $c > 0$:""":
    r"""对任意 $c > 0$：""",

    r"""If $E \subset \R$ is countable, then $\R \setminus E$ is $c$-potential winning. In particular, both $\R \setminus \overline{\Q}$ and $\R \setminus \Q$ are $c$-potential winning.""":
    r"""若 $E \subset \R$ 可数，则 $\R \setminus E$ 是 $c$-势必胜的。特别地，$\R \setminus \overline{\Q}$ 与 $\R \setminus \Q$ 皆为 $c$-势必胜集。""",

    r"""$\Bad$ is $c$-potential winning.""":
    r"""$\Bad$ 是 $c$-势必胜的。""",

    r"""For~(1), enumerate $E = \{e_0, e_1, \dots\}$ (empty if $E = \varnothing$). Given $\beta \in (0, 1/4)$ and $B_0$ of radius $\rho_0 > 0$, on turn $0$ Alice plays the open balls $A_n = (e_n - r_n, e_n + r_n)$ with $r_n := 2^{-(n+1)/c}\beta\rho_0$ and plays $\mathcal{A}_k = \varnothing$ for $k \ge 1$. Their total $c$-potential is $\sum_{n=0}^\infty r_n^c = (\beta\rho_0)^c$, and every $e_n$ lies inside $A_n$. Since $\overline{\Q}$ and $\Q$ are countable, their complements are $c$-potential winning.""":
    r"""对于~(1)，枚举 $E = \{e_0, e_1, \dots\}$（若 $E = \varnothing$ 则取空族）。给定 $\beta \in (0, 1/4)$ 及半径 $\rho_0 > 0$ 的 $B_0$，Alice 在第 $0$ 回合打出开球 $A_n = (e_n - r_n, e_n + r_n)$（其中 $r_n := 2^{-(n+1)/c}\beta\rho_0$），并在所有 $k \ge 1$ 回合打出 $\mathcal{A}_k = \varnothing$。其总 $c$-势为 $\sum_{n=0}^\infty r_n^c = (\beta\rho_0)^c$，且每个 $e_n$ 均落入 $A_n$。由于 $\overline{\Q}$ 与 $\Q$ 均可数，其补集皆为 $c$-势必胜集。""",

    r"""For~(2), fix $c > 0$, $\beta \in (0, 1/4)$ ($R := \beta^{-1} > 4$), and $B_0$ of radius $\rho_0 > 0$. Set $H := R^2 > 16$, and choose $\kappa > 0$ small enough that""":
    r"""对于~(2)，固定 $c > 0$、$\beta \in (0, 1/4)$（记 $R := \beta^{-1} > 4$）及半径 $\rho_0 > 0$ 的 $B_0$。令 $H := R^2 > 16$，并取充分小的 $\kappa > 0$ 满足""",

    r"""In particular $\kappa < 1/(4 H^2)$, so for any two distinct rationals $p/q \ne p'/q'$ with $q, q' \in [H^m, H^{m+1})$, we have $|p/q - p'/q'| \ge 1/(q q') > H^{-2(m+1)}$. Partition all denominators $q \ge 1$ into scales $m \ge 0$ via $q \in [H^m, H^{m+1})$, assigning scale $m$ to turn $0$ if $H^{-2(m+1)} \ge 4\rho_0$, and otherwise to the unique turn $k(m) \ge 1$ where $\rho_k \le \frac{1}{4} H^{-2(m+1)} < \rho_{k-1}$. At turn $0$, $B_0$ has diameter $2\rho_0 \le \frac{1}{2} H^{-2(m+1)}$, so at most one rational $p/q$ at scale $m$ can come within $\kappa/q^2 < \frac{1}{4} H^{-2(m+1)}$ of $B_0$; Alice deletes its $\kappa/q^2$-ball, using total turn-$0$ potential at most $\sum_{m=0}^\infty (\kappa H^{-2m})^c = \kappa^c/(1 - H^{-2c}) \le (\beta\rho_0)^c$. At turn $k \ge 1$, every scale $m$ assigned to turn $k$ satisfies $4\rho_k \le H^{-2(m+1)} < 4 R \rho_k$; because $H^2 = R^4 > R$, at most one scale $m$ falls in this factor $R$ window, and again at most one rational $p/q$ at that scale meets $B_k$ within $\kappa/q^2$, so deleting its ball consumes $c$-potential at most $(\kappa H^{-2m})^c = (\kappa H^2 \cdot H^{-2(m+1)})^c < (4\kappa H^2 R \rho_k)^c = (4\kappa R^5 \rho_k)^c \le (\beta\rho_k)^c$. Every point $x_\infty \in \bigcap_k B_k$ avoiding Alice's balls satisfies $|x_\infty - p/q| \ge \kappa/q^2$ for all $p/q \in \Q$, hence $x_\infty \in \Bad$.""":
    r"""特别地 $\kappa < 1/(4 H^2)$，故对任意两个满足 $q, q' \in [H^m, H^{m+1})$ 的互异有理数 $p/q \ne p'/q'$，均有 $|p/q - p'/q'| \ge 1/(q q') > H^{-2(m+1)}$。按 $q \in [H^m, H^{m+1})$ 将全体分母 $q \ge 1$ 划分为尺度 $m \ge 0$：若 $H^{-2(m+1)} \ge 4\rho_0$ 则将尺度 $m$ 分配给第 $0$ 回合，否则分配给满足 $\rho_k \le \frac{1}{4} H^{-2(m+1)} < \rho_{k-1}$ 的唯一回合 $k(m) \ge 1$。在第 $0$ 回合，$B_0$ 的直径 $2\rho_0 \le \frac{1}{2} H^{-2(m+1)}$，故尺度 $m$ 至多有一个有理数 $p/q$ 与 $B_0$ 的距离小于 $\kappa/q^2 < \frac{1}{4} H^{-2(m+1)}$；Alice 删去其 $\kappa/q^2$-开球，第 $0$ 回合总势不超过 $\sum_{m=0}^\infty (\kappa H^{-2m})^c = \kappa^c/(1 - H^{-2c}) \le (\beta\rho_0)^c$。在第 $k \ge 1$ 回合，分配给该回合的每个尺度 $m$ 满足 $4\rho_k \le H^{-2(m+1)} < 4 R \rho_k$；因 $H^2 = R^4 > R$，落入该 $R$ 倍窗口的尺度 $m$ 至多一个，且该尺度至多一个有理数 $p/q$ 的 $\kappa/q^2$-开球与 $B_k$ 相交，删去该球耗费的 $c$-势至多为 $(\kappa H^{-2m})^c = (\kappa H^2 \cdot H^{-2(m+1)})^c < (4\kappa H^2 R \rho_k)^c = (4\kappa R^5 \rho_k)^c \le (\beta\rho_k)^c$。凡避开 Alice 所有开球的极限点 $x_\infty \in \bigcap_k B_k$ 均对一切 $p/q \in \Q$ 满足 $|x_\infty - p/q| \ge \kappa/q^2$，从而 $x_\infty \in \Bad$。""",

    r"""Next we treat the full two-sided Ridout sets~\eqref{eq:ridout-set} for arbitrary (possibly overlapping) finite prime sets $P, D$ and every $\varepsilon > 0$. Define the reduced-fraction counterpart $\mathrm{Ridout}^*(P, D, \varepsilon)$ by restricting~\eqref{eq:ridout-set} to reduced fractions $\gcd(|p|, q) = 1$.""":
    r"""接下来处理面向任意（可重叠）有限素数集 $P, D$ 及任意 $\varepsilon > 0$ 的完整双边 Ridout 集合~\eqref{eq:ridout-set}。将~\eqref{eq:ridout-set} 限制于既约分数 $\gcd(|p|, q) = 1$，记相应的集合为 $\mathrm{Ridout}^*(P, D, \varepsilon)$。""",

    r"""Reduced separation and unreduced reduction for Ridout sets""":
    r"""Ridout 集合的既约分离与非既约约化""",

    r"""Let $P, D$ be finite sets of primes and $\varepsilon > 0$.""":
    r"""设 $P, D$ 为有限素数集且 $\varepsilon > 0$。""",

    r"""If $p/q \ne p'/q'$ ($p, p' \ne 0$, $q, q' \ge 1$) with $\gcd(|p|, q) = 1$, $s_P(|p|) = s_P(|p'|) = u$, and $s_D(q) = s_D(q') = v$, then $\gcd(u, v) = 1$ and""":
    r"""若 $p/q \ne p'/q'$（$p, p' \ne 0$，$q, q' \ge 1$）满足 $\gcd(|p|, q) = 1$、$s_P(|p|) = s_P(|p'|) = u$ 及 $s_D(q) = s_D(q') = v$，则 $\gcd(u, v) = 1$ 且""",

    r"""If $x \in (\R \setminus \Q) \cap \mathrm{Ridout}^*(P, D, \varepsilon)$, then $x \in \mathrm{Ridout}(P, D, \varepsilon)$.""":
    r"""若 $x \in (\R \setminus \Q) \cap \mathrm{Ridout}^*(P, D, \varepsilon)$，则 $x \in \mathrm{Ridout}(P, D, \varepsilon)$。""",

    r"""For~(1), since $u \mid |p|$, $v \mid q$, and $\gcd(|p|, q) = 1$, we have $\gcd(u, v) = 1$. Moreover $u \mid p$ and $u \mid p'$ imply $u \mid (p q' - p' q)$, while $v \mid q$ and $v \mid q'$ imply $v \mid (p q' - p' q)$. Since $\gcd(u, v) = 1$ and $p q' - p' q \ne 0$, we obtain $u v \mid (p q' - p' q)$ and hence $|p q' - p' q| \ge u v$, proving~\eqref{eq:ridout-sep}.""":
    r"""对于~(1)，由 $u \mid |p|$、$v \mid q$ 与 $\gcd(|p|, q) = 1$ 得 $\gcd(u, v) = 1$。又 $u \mid p$、$u \mid p'$ 推出 $u \mid (p q' - p' q)$，而 $v \mid q$、$v \mid q'$ 推出 $v \mid (p q' - p' q)$。因 $\gcd(u, v) = 1$ 且 $p q' - p' q \ne 0$，故 $u v \mid (p q' - p' q)$，于是 $|p q' - p' q| \ge u v$，证得~\eqref{eq:ridout-sep}。""",

    r"""For~(2), let $Q_1' \ge 1$ witness $x \in \mathrm{Ridout}^*(P, D, \varepsilon)$ and set $Q_1 := \max(Q_1', 2) \ge 2$ so that $\{1 \le b < Q_1\}$ is nonempty. Because $x$ is irrational, $m_0 := \min\{|x - a/b| : 1 \le b < Q_1,\; a \in \Z\} > 0$. Choose $Q_0 \ge Q_1$ large enough that $Q_0^\varepsilon > \max\bigl(2,\, 2(|x| + 1)/m_0\bigr)$. Take any $q \ge Q_0$ and $p \ne 0$, and write $d = \gcd(|p|, q) \ge 1$, $p = d p_0$, $q = d q_0$ ($\gcd(|p_0|, q_0) = 1$). Since $s_P(|p|) \le d\, s_P(|p_0|)$ and $s_D(q) \le d\, s_D(q_0)$, we have $s_P(|p|) s_D(q) \le d^2 s_P(|p_0|) s_D(q_0)$. If $q_0 \ge Q_1$, then $x \in \mathrm{Ridout}^*(P, D, \varepsilon)$ gives""":
    r"""对于~(2)，取 $Q_1' \ge 1$ 见证 $x \in \mathrm{Ridout}^*(P, D, \varepsilon)$，并令 $Q_1 := \max(Q_1', 2) \ge 2$ 使 $\{1 \le b < Q_1\}$ 非空。因 $x$ 为无理数，有 $m_0 := \min\{|x - a/b| : 1 \le b < Q_1,\; a \in \Z\} > 0$。取充分大的 $Q_0 \ge Q_1$ 满足 $Q_0^\varepsilon > \max\bigl(2,\, 2(|x| + 1)/m_0\bigr)$。任取 $q \ge Q_0$ 与 $p \ne 0$，记 $d = \gcd(|p|, q) \ge 1$、$p = d p_0$、$q = d q_0$（$\gcd(|p_0|, q_0) = 1$）。因 $s_P(|p|) \le d\, s_P(|p_0|)$ 且 $s_D(q) \le d\, s_D(q_0)$，故 $s_P(|p|) s_D(q) \le d^2 s_P(|p_0|) s_D(q_0)$。若 $q_0 \ge Q_1$，则由 $x \in \mathrm{Ridout}^*(P, D, \varepsilon)$ 得""",

    r"""If $1 \le q_0 < Q_1$ and $|p|/q \le 2(|x| + 1)$, then $s_P(|p|) s_D(q) \le |p| q \le 2(|x| + 1) q^2$, so $s_P(|p|) s_D(q)/q^{2+\varepsilon} \le 2(|x| + 1) q^{-\varepsilon} < m_0 \le |x - p/q|$. If $|p|/q > 2(|x| + 1)$, then $|x| < |p|/(2q)$ and hence $|x - p/q| \ge |p|/q - |x| > |p|/(2q)$, whereas $q^\varepsilon \ge Q_0^\varepsilon > 2$ gives $s_P(|p|) s_D(q)/q^{2+\varepsilon} \le |p|/q^{1+\varepsilon} < |p|/(2q)$. Thus $x \in \mathrm{Ridout}(P, D, \varepsilon)$.""":
    r"""若 $1 \le q_0 < Q_1$ 且 $|p|/q \le 2(|x| + 1)$，则 $s_P(|p|) s_D(q) \le |p| q \le 2(|x| + 1) q^2$，故 $s_P(|p|) s_D(q)/q^{2+\varepsilon} \le 2(|x| + 1) q^{-\varepsilon} < m_0 \le |x - p/q|$。若 $|p|/q > 2(|x| + 1)$，则 $|x| < |p|/(2q)$，从而 $|x - p/q| \ge |p|/q - |x| > |p|/(2q)$，而 $q^\varepsilon \ge Q_0^\varepsilon > 2$ 给出 $s_P(|p|) s_D(q)/q^{2+\varepsilon} \le |p|/q^{1+\varepsilon} < |p|/(2q)$。故 $x \in \mathrm{Ridout}(P, D, \varepsilon)$。""",

    r"""Two-sided Ridout sets are $c$-potential winning""":
    r"""双边 Ridout 集合是 $c$-势必胜的""",

    r"""For every pair of finite prime sets $P, D$, every $\varepsilon > 0$, and every $c > 0$, both $\mathrm{Ridout}^*(P, D, \varepsilon)$ and $\mathrm{Ridout}(P, D, \varepsilon)$ are $c$-potential winning.""":
    r"""对任意有限素数集对 $P, D$、任意 $\varepsilon > 0$ 与任意 $c > 0$，$\mathrm{Ridout}^*(P, D, \varepsilon)$ 与 $\mathrm{Ridout}(P, D, \varepsilon)$ 皆为 $c$-势必胜集。""",

    r"""By Lemma~\ref{lem:pw-bad}(1), Lemma~\ref{lem:ridout-sep}(2), and Lemma~\ref{lem:pg-inter}(2), it suffices to show that $\mathrm{Ridout}^*(P, D, \varepsilon)$ is $c$-potential winning. Fix $\beta \in (0, 1/4)$ ($R = \beta^{-1} > 4$) and $B_0 = [x_0 - \rho_0, x_0 + \rho_0]$, put $\varepsilon' := \varepsilon / 2 > 0$, and set $M_0 := 2(|x_0| + \rho_0 + 1)$. Take $m_1(\varepsilon') \ge 1$ such that $2^{-\varepsilon' m_1} < 1/2$. For any reduced fraction $p/q$ with $q \ge 2^{m_1}$ and $|p|/q > M_0$, every $x \in B_0$ satisfies $|x| \le |x_0| + \rho_0 < M_0 / 2 < |p|/(2q)$, whence $|p/q - x| \ge |p|/q - |x| > |p|/(2q) > 2^{-\varepsilon' m_1} |p|/q \ge s_P(|p|) s_D(q)/q^{2+\varepsilon'}$; thus any reduced fraction with $q \ge 2^{m_1}$ whose open target ball of radius $s_P(|p|) s_D(q) / q^{2+\varepsilon'}$ meets $B_0$ obeys $|p/q| \le M_0$.""":
    r"""由引理~\ref{lem:pw-bad}(1)、引理~\ref{lem:ridout-sep}(2) 与引理~\ref{lem:pg-inter}(2)，只需证明 $\mathrm{Ridout}^*(P, D, \varepsilon)$ 是 $c$-势必胜的。固定 $\beta \in (0, 1/4)$（$R = \beta^{-1} > 4$）与 $B_0 = [x_0 - \rho_0, x_0 + \rho_0]$，令 $\varepsilon' := \varepsilon / 2 > 0$ 且 $M_0 := 2(|x_0| + \rho_0 + 1)$。取 $m_1(\varepsilon') \ge 1$ 使 $2^{-\varepsilon' m_1} < 1/2$。对任意满足 $q \ge 2^{m_1}$ 与 $|p|/q > M_0$ 的既约分数 $p/q$，每个 $x \in B_0$ 均满足 $|x| \le |x_0| + \rho_0 < M_0 / 2 < |p|/(2q)$，故 $|p/q - x| \ge |p|/q - |x| > |p|/(2q) > 2^{-\varepsilon' m_1} |p|/q \ge s_P(|p|) s_D(q)/q^{2+\varepsilon'}$；因此任何半径为 $s_P(|p|) s_D(q) / q^{2+\varepsilon'}$ 的目标开球与 $B_0$ 相交的既约分数（$q \ge 2^{m_1}$）必满足 $|p/q| \le M_0$。""",

    r"""For each dyadic scale $m \ge m_0$ (with $m_0 \ge m_1$ chosen large below), partition all reduced fractions $p/q$ with $q \in [2^m, 2^{m+1})$ and $|p| \le M_0 2^{m+1}$ into groups indexed by the smooth pair $(u, v) = (s_P(|p|), s_D(q))$. Each prime exponent in $u \le M_0 2^{m+1}$ is at most $\log_2(M_0 2^{m+1})$ and each in $v < 2^{m+1}$ is at most $m + 1$, so the number of pairs $(u, v)$ at scale $m$ is bounded polynomially:""":
    r"""对每个二进尺度 $m \ge m_0$（下文选取充分大的 $m_0 \ge m_1$），将所有满足 $q \in [2^m, 2^{m+1})$ 且 $|p| \le M_0 2^{m+1}$ 的既约分数 $p/q$ 按光滑数对 $(u, v) = (s_P(|p|), s_D(q))$ 分组。$u \le M_0 2^{m+1}$ 中每个素因子的幂次不超过 $\log_2(M_0 2^{m+1})$，$v < 2^{m+1}$ 中每个素因子的幂次不超过 $m + 1$，故尺度 $m$ 的组数有多项式上界：""",

    r"""Inside a fixed group $(m, u, v)$, Lemma~\ref{lem:ridout-sep}(1) guarantees that any two distinct reduced fractions satisfy $|p/q - p'/q'| \ge r_{m,u,v} := u v / 2^{2m+2}$, whereas their open target balls have radius at most $\delta_{m,u,v} := u v / 2^{(2+\varepsilon')m} = 4 r_{m,u,v} 2^{-\varepsilon' m}$. Assign each triple $(m, u, v)$ ($m \ge m_0$) to turn $0$ if $r_{m,u,v} \ge 4\rho_0$, and otherwise to the unique turn $k \ge 1$ where $\rho_k \le r_{m,u,v}/4 < \rho_{k-1}$ (so $r_{m,u,v} < 4 R \rho_k$). Choosing $m_0 \ge m_1$ large enough that $16 \cdot 2^{-\varepsilon' m_0} < 1$, at the assigned turn $k$ we have $2\rho_k \le r_{m,u,v}/2$ and $2\delta_{m,u,v} = 8 r_{m,u,v} 2^{-\varepsilon' m} < r_{m,u,v}/2$, so $2\rho_k + 2\delta_{m,u,v} < r_{m,u,v}$; hence \emph{at most one} fraction in group $(m, u, v)$ can have its open target ball intersect $B_k$. Including all such intersecting open balls in $\mathcal{A}_k$:""":
    r"""在固定分组 $(m, u, v)$ 内，引理~\ref{lem:ridout-sep}(1) 保证任意两个互异既约分数满足 $|p/q - p'/q'| \ge r_{m,u,v} := u v / 2^{2m+2}$，而其目标开球半径至多为 $\delta_{m,u,v} := u v / 2^{(2+\varepsilon')m} = 4 r_{m,u,v} 2^{-\varepsilon' m}$。若 $r_{m,u,v} \ge 4\rho_0$ 则将三元组 $(m, u, v)$（$m \ge m_0$）分配给第 $0$ 回合，否则分配给满足 $\rho_k \le r_{m,u,v}/4 < \rho_{k-1}$（从而 $r_{m,u,v} < 4 R \rho_k$）的唯一回合 $k \ge 1$。取充分大的 $m_0 \ge m_1$ 使得 $16 \cdot 2^{-\varepsilon' m_0} < 1$，则在所分配的第 $k$ 回合有 $2\rho_k \le r_{m,u,v}/2$ 且 $2\delta_{m,u,v} = 8 r_{m,u,v} 2^{-\varepsilon' m} < r_{m,u,v}/2$，从而 $2\rho_k + 2\delta_{m,u,v} < r_{m,u,v}$；故分组 $(m, u, v)$ 中\emph{至多一个}分数的目标开球能与 $B_k$ 相交。将所有此类相交开球收入 $\mathcal{A}_k$：""",

    r"""On turn $0$, $\delta_{m,u,v} \le M_0 2^{m+1} \cdot 2^{m+1} / 2^{(2+\varepsilon')m} = 4 M_0 2^{-\varepsilon' m}$, so the total $c$-potential is at most $\sum_{m \ge m_0} G(m) (4 M_0 2^{-\varepsilon' m})^c \le (\beta\rho_0)^c$ for $m_0$ sufficiently large (because $G(m)$ grows polynomially while $2^{-c\varepsilon' m}$ decays exponentially).""":
    r"""在第 $0$ 回合，$\delta_{m,u,v} \le M_0 2^{m+1} \cdot 2^{m+1} / 2^{(2+\varepsilon')m} = 4 M_0 2^{-\varepsilon' m}$，故总 $c$-势至多为 $\sum_{m \ge m_0} G(m) (4 M_0 2^{-\varepsilon' m})^c \le (\beta\rho_0)^c$（对充分大 $m_0$ 成立，因 $G(m)$ 多项式增长而 $2^{-c\varepsilon' m}$ 指数衰减）。""",

    r"""On turn $k \ge 1$, every triple $(m, u, v)$ assigned to turn $k$ has $\delta_{m,u,v} = 4 r_{m,u,v} 2^{-\varepsilon' m} < 16 R \rho_k 2^{-\varepsilon' m}$, so the total $c$-potential is at most $\sum_{m \ge m_0} G(m) (16 R \rho_k 2^{-\varepsilon' m})^c \le (\beta\rho_k)^c$ for $m_0$ sufficiently large.""":
    r"""在第 $k \ge 1$ 回合，每个分配给第 $k$ 回合的三元组 $(m, u, v)$ 均满足 $\delta_{m,u,v} = 4 r_{m,u,v} 2^{-\varepsilon' m} < 16 R \rho_k 2^{-\varepsilon' m}$，故总 $c$-势至多为 $\sum_{m \ge m_0} G(m) (16 R \rho_k 2^{-\varepsilon' m})^c \le (\beta\rho_k)^c$（对充分大 $m_0$ 成立）。""",

    r"""Any $x_\infty \in \bigcap_k B_k$ avoiding Alice's open balls satisfies, for every reduced $p/q$ with $q \ge 2^{m_0} \ge 2$, the weak avoidance bound $|x_\infty - p/q| \ge s_P(|p|) s_D(q)/q^{2+\varepsilon/2} > s_P(|p|) s_D(q)/q^{2+\varepsilon}$ (strictly since $q^{\varepsilon/2} > 1$ and $s_P(|p|) s_D(q) \ge 1$), proving $x_\infty \in \mathrm{Ridout}^*(P, D, \varepsilon)$.""":
    r"""凡避开 Alice 所有开球的 $x_\infty \in \bigcap_k B_k$ 对一切 $q \ge 2^{m_0} \ge 2$ 的既约分数 $p/q$ 均满足弱避让界 $|x_\infty - p/q| \ge s_P(|p|) s_D(q)/q^{2+\varepsilon/2} > s_P(|p|) s_D(q)/q^{2+\varepsilon}$（因 $q^{\varepsilon/2} > 1$ 且 $s_P(|p|) s_D(q) \ge 1$，故严格成立），从而 $x_\infty \in \mathrm{Ridout}^*(P, D, \varepsilon)$。""",

    r"""Base \texorpdfstring{$b$}{b} non-dense sets, quantifier order, and proof of Theorem~\ref{thm:all-base-barrier}(1)--(2)""":
    r"""$b$ 进制非稠密集、量词次序与定理~\ref{thm:all-base-barrier}(1)--(2) 的证明""",

    r"""A key subtlety governs fixed-word sets $U_{b,M}$ versus the union $\mathrm{ND}_b = \bigcup_{M \ge 2} U_{b,M}$: for fixed $M$, Bob can jump inside a forbidden interval once $\beta \ll b^{-M/2}$, so $U_{b,M}$ is $(c, \beta)$-winning only when $M$ satisfies an explicit budget in terms of $(b, c, \beta, \rho_0)$, whereas $\mathrm{ND}_b$ lets Alice select $M$ at turn $0$ after $\beta$ and $B_0$ are revealed and is therefore $c$-potential winning for every $c > 0$.""":
    r"""定字集合 $U_{b,M}$ 与并集 $\mathrm{ND}_b = \bigcup_{M \ge 2} U_{b,M}$ 之间存在一个关键精微之处：对固定的 $M$，一旦 $\beta \ll b^{-M/2}$，Bob 便能跳入禁用区间内，因此仅当 $M$ 满足关于 $(b, c, \beta, \rho_0)$ 的显式预算时 $U_{b,M}$ 才是 $(c, \beta)$-必胜的；而 $\mathrm{ND}_b$ 允许 Alice 在获悉 $\beta$ 与 $B_0$ 后再于第 $0$ 回合选定 $M$，因而对任意 $c > 0$ 均是 $c$-势必胜的。""",

    r"""Fixed-word budget and $c$-potential winning for $\mathrm{ND}_b$""":
    r"""定字预算与 $\mathrm{ND}_b$ 的 $c$-势必胜性""",

    r"""Let $b \ge 2$, $M \ge 2$, and $c > 0$.""":
    r"""设 $b \ge 2$、$M \ge 2$ 且 $c > 0$。""",

    r"""Every $x \in U_{b,M}$ satisfies $\{b^n x\} \notin [b^{-M}, 2 b^{-M})$ for every $n \ge 0$ (omitting the base $b$ word $0^{M-1}1$).""":
    r"""每个 $x \in U_{b,M}$ 对任意 $n \ge 0$ 均满足 $\{b^n x\} \notin [b^{-M}, 2 b^{-M})$（从而遗漏 $b$ 进制字 $0^{M-1}1$）。""",

    r"""Given $\beta \in (0, 1/4)$ ($R = \beta^{-1} > 4$) and a closed ball $B_0$ of radius $\rho_0 > 0$, if""":
    r"""给定 $\beta \in (0, 1/4)$（$R = \beta^{-1} > 4$）及半径 $\rho_0 > 0$ 的闭球 $B_0$，若""",

    r"""then $U_{b,M}$ is $(c, \beta)$-winning on $B_0$.""":
    r"""则 $U_{b,M}$ 在 $B_0$ 上是 $(c, \beta)$-必胜的。""",

    r"""Consequently, $\mathrm{ND}_b = \bigcup_{M \ge 2} U_{b,M}$ is $c$-potential winning for every $b \ge 2$ and every $c > 0$.""":
    r"""从而对每个 $b \ge 2$ 与每个 $c > 0$，$\mathrm{ND}_b = \bigcup_{M \ge 2} U_{b,M}$ 均为 $c$-势必胜集。""",

    r"""Part~(1) is immediate from $[b^{-M}, 2 b^{-M}) \subset (\frac{3}{4} b^{-M}, \frac{9}{4} b^{-M}) = I_{b,M}$.""":
    r"""结论~(1) 由 $[b^{-M}, 2 b^{-M}) \subset (\frac{3}{4} b^{-M}, \frac{9}{4} b^{-M}) = I_{b,M}$ 直接得出。""",

    r"""For~(2), for each integer $n \ge 0$, the forbidden set $\{x \in \R : \{b^n x\} \in I_{b,M}\}$ is the disjoint union over $t \in \Z$ of open intervals""":
    r"""对于~(2)，对每个整数 $n \ge 0$，禁用集 $\{x \in \R : \{b^n x\} \in I_{b,M}\}$ 是关于 $t \in \Z$ 的互不相交开区间之并""",

    r"""Because $b \ge 2$ and $M \ge 2$, the gap between consecutive intervals $J_{n,t}$ and $J_{n,t+1}$ is $b^{-n}(1 - \frac{3}{2} b^{-M}) \ge \frac{5}{8} b^{-n} > \frac{1}{2} b^{-n}$. Assign each $n \ge 0$ to turn $0$ if $b^{-n} \ge 4\rho_0$, and otherwise to the unique turn $k(n) \ge 1$ with $\rho_k \le \frac{1}{4} b^{-n} < \rho_{k-1}$. At turn $k = k(n)$, $\operatorname{diam}(B_k) = 2\rho_k \le \frac{1}{2} b^{-n} < \frac{5}{8} b^{-n}$, so \emph{at most one} interval $J_{n,t}$ intersects $B_k$. Alice deletes every such intersecting interval:""":
    r"""因 $b \ge 2$ 且 $M \ge 2$，相邻区间 $J_{n,t}$ 与 $J_{n,t+1}$ 之间的间隔为 $b^{-n}(1 - \frac{3}{2} b^{-M}) \ge \frac{5}{8} b^{-n} > \frac{1}{2} b^{-n}$。若 $b^{-n} \ge 4\rho_0$ 则将 $n \ge 0$ 分配给第 $0$ 回合，否则分配给满足 $\rho_k \le \frac{1}{4} b^{-n} < \rho_{k-1}$ 的唯一回合 $k(n) \ge 1$。在第 $k = k(n)$ 回合有 $\operatorname{diam}(B_k) = 2\rho_k \le \frac{1}{2} b^{-n} < \frac{5}{8} b^{-n}$，故\emph{至多一个}区间 $J_{n,t}$ 与 $B_k$ 相交。Alice 删去每个此类相交区间：""",

    r"""On turn $0$, the total $c$-potential is bounded by $\sum_{n=0}^\infty \bigl(\frac{3}{4} b^{-n-M}\bigr)^c = \frac{(3/4)^c}{1 - b^{-c}} b^{-Mc} \le (\beta\rho_0)^c$ by~\eqref{eq:word-budget}.""":
    r"""在第 $0$ 回合，由~\eqref{eq:word-budget} 知总 $c$-势至多为 $\sum_{n=0}^\infty \bigl(\frac{3}{4} b^{-n-M}\bigr)^c = \frac{(3/4)^c}{1 - b^{-c}} b^{-Mc} \le (\beta\rho_0)^c$。""",

    r"""On turn $k \ge 1$, every $n$ assigned to turn $k$ satisfies $b^{-n} < 4\rho_{k-1} \le 4 R \rho_k$. Letting $n_1$ be the least such $n$, every assigned index has $n = n_1 + j$ ($j \ge 0$) and $b^{-n} < 4 R \rho_k b^{-j}$, so the total $c$-potential is bounded by""":
    r"""在第 $k \ge 1$ 回合，分配给该回合的每个 $n$ 均满足 $b^{-n} < 4\rho_{k-1} \le 4 R \rho_k$。记 $n_1$ 为其中最小者，则所有被分配指标均形如 $n = n_1 + j$（$j \ge 0$）且 $b^{-n} < 4 R \rho_k b^{-j}$，故总 $c$-势不超过""",

    r"""by~\eqref{eq:word-budget}.""":
    r"""此处应用了~\eqref{eq:word-budget}。""",

    r"""If $x_\infty \in \bigcap_k B_k$ avoids all deleted intervals, then for every $n \ge 0$ we have $x_\infty \in B_{k(n)}$ and hence $x_\infty \notin \bigcup_{t \in \Z} J_{n,t}$, so $\{b^n x_\infty\} \notin I_{b,M}$, proving $x_\infty \in U_{b,M}$.""":
    r"""若 $x_\infty \in \bigcap_k B_k$ 避开所有被删区间，则对任意 $n \ge 0$ 有 $x_\infty \in B_{k(n)}$，从而 $x_\infty \notin \bigcup_{t \in \Z} J_{n,t}$，故 $\{b^n x_\infty\} \notin I_{b,M}$，证得 $x_\infty \in U_{b,M}$。""",

    r"""For~(3), given any $\beta \in (0, 1/4)$ and $B_0$, pick $M \ge 2$ large enough to satisfy~\eqref{eq:word-budget}; since $U_{b,M} \subseteq \mathrm{ND}_b$, monotonicity gives $(c, \beta)$-winning for $\mathrm{ND}_b$ on $B_0$.""":
    r"""对于~(3)，任给 $\beta \in (0, 1/4)$ 与 $B_0$，取充分大的 $M \ge 2$ 以满足~\eqref{eq:word-budget}；因 $U_{b,M} \subseteq \mathrm{ND}_b$，由单调性即得 $\mathrm{ND}_b$ 在 $B_0$ 上是 $(c, \beta)$-必胜的。""",

    r"""Proof of Theorem~\ref{thm:all-base-barrier}(1)--(2)""":
    r"""定理~\ref{thm:all-base-barrier}(1)--(2) 的证明""",

    r"""For~(1), $\mathcal{B}_{\mathrm{all}}$ in~\eqref{eq:allbase-def} is a countable intersection of sets that are $c$-potential winning for every $c > 0$: $\R \setminus \overline{\Q}$ and $\Bad$ by Lemma~\ref{lem:pw-bad}, every $\mathrm{Ridout}(P, D, 1/(k+1))$ ($P, D$ finite sets of primes, $k \ge 0$) by Lemma~\ref{lem:pw-ridout}, and every $\mathrm{ND}_b$ ($b \ge 2$) by Lemma~\ref{lem:pw-nondense}(3). By Lemma~\ref{lem:pg-inter}(2), $\mathcal{B}_{\mathrm{all}}$ is $c$-potential winning for every $c > 0$. Taking $c = 1/2$ in Theorem~\ref{thm:pg-dim}(2) gives $\dim_H(\mathcal{B}_{\mathrm{all}} \cap [u, v]) = 1$ for every $u < v$. Every $x \in \mathcal{B}_{\mathrm{all}}$ satisfies $\mathrm{Ridout}(P, D, \varepsilon)$ for arbitrary real $\varepsilon > 0$ by picking $k$ with $1/(k+1) \le \varepsilon$. Moreover, $x \in \Bad$ gives $\mu(x) = 2$, while for each integer base $b \ge 2$, taking $P = \varnothing$, $D = D_b$ (the finite set of prime divisors of $b$), and $q = b^n$ gives $s_\varnothing(|p|) = 1$ and $s_{D_b}(b^n) = b^n$, so $x \in \mathrm{Ridout}(\varnothing, D_b, \varepsilon)$ yields $|x - p/b^n| > b^n / (b^n)^{2+\varepsilon} = (b^n)^{-(1+\varepsilon)}$ for all sufficiently large $n$ and all $p \in \Z \setminus \{0\}$ (while $p = 0$ is immediate since $x \ne 0$ is irrational); combined with $\inf_{p \in \Z} |x - p/b^n| \le \frac{1}{2} b^{-n}$, this proves $\mu_b(x) = 1$.""":
    r"""对于~(1)，式~\eqref{eq:allbase-def} 中的 $\mathcal{B}_{\mathrm{all}}$ 是一族对一切 $c > 0$ 皆为 $c$-势必胜集的可数交：由引理~\ref{lem:pw-bad} 得 $\R \setminus \overline{\Q}$ 与 $\Bad$，由引理~\ref{lem:pw-ridout} 得每个 $\mathrm{Ridout}(P, D, 1/(k+1))$（$P, D$ 为有限素数集，$k \ge 0$），以及由引理~\ref{lem:pw-nondense}(3) 得每个 $\mathrm{ND}_b$（$b \ge 2$）。由引理~\ref{lem:pg-inter}(2)，$\mathcal{B}_{\mathrm{all}}$ 对任意 $c > 0$ 均为 $c$-势必胜集。在定理~\ref{thm:pg-dim}(2) 中取 $c = 1/2$ 即得对一切 $u < v$ 有 $\dim_H(\mathcal{B}_{\mathrm{all}} \cap [u, v]) = 1$。对任意实数 $\varepsilon > 0$ 取满足 $1/(k+1) \le \varepsilon$ 的 $k$，即知每个 $x \in \mathcal{B}_{\mathrm{all}}$ 均满足 $\mathrm{Ridout}(P, D, \varepsilon)$。进一步地，$x \in \Bad$ 给出 $\mu(x) = 2$；对每个整数进制 $b \ge 2$，取 $P = \varnothing$、$D = D_b$（$b$ 的有限素因子集）与 $q = b^n$ 得 $s_\varnothing(|p|) = 1$ 及 $s_{D_b}(b^n) = b^n$，故由 $x \in \mathrm{Ridout}(\varnothing, D_b, \varepsilon)$ 对一切充分大的 $n$ 与一切 $p \in \Z \setminus \{0\}$ 得 $|x - p/b^n| > b^n / (b^n)^{2+\varepsilon} = (b^n)^{-(1+\varepsilon)}$（$p = 0$ 因无理数 $x \ne 0$ 而平凡成立），结合 $\inf_{p \in \Z} |x - p/b^n| \le \frac{1}{2} b^{-n}$ 即证 $\mu_b(x) = 1$。""",

    r"""For~(2), fix $m \ge 12$, $c = 1/2$, $\beta = 2^{-m}$, and $B_0 = [0, 1]$ ($\rho_0 = 1/2$). Note $2\cdot (2^m)^{1/2} + 24 \le \frac{1}{4}\cdot 2^m$ holds for every $m \ge 12$ (at $m = 12$, $2\cdot 64 + 24 = 152 \le 1024$). Enumerate all constituent sets of $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ by $j \in \N$ so that $U_{b, M_b(m)}$ ($b \ge 2$) sits at index $j = 2b - 1$, leaving all even indices for $\R \setminus \overline{\Q}$, $\Bad$, and all $\mathrm{Ridout}(P, D, 1/(k+1))$. In Lemma~\ref{lem:pg-inter}(1) at $c = 1/2$, index $j = 2b - 1$ receives parameter $\beta_j = 2^{-2(j+1)}\beta = 2^{-(m + 4b)}$, so $R_b := \beta_j^{-1} = 2^{m + 4b}$. For every $b \ge 2$, we have $(1 - b^{-1/2})^{-1} \le (1 - 2^{-1/2})^{-1} < 4$ and $\frac{3 R_b}{4\rho_0} = \frac{3}{2} R_b < 3 R_b^2$, while $M_b(m) = \lceil(\log 48 + (2m + 8b)\log 2)/\log b\rceil$ satisfies $b^{M_b(m)} \ge 48 \cdot 2^{2m + 8b} = 48 R_b^2$ (and $M_b(m) \ge 2$ since $48 \cdot 4^{12+4b} > b^2$). Taking square roots gives""":
    r"""对于~(2)，固定 $m \ge 12$、$c = 1/2$、$\beta = 2^{-m}$ 及 $B_0 = [0, 1]$（$\rho_0 = 1/2$）。注意对一切 $m \ge 12$ 均有 $2\cdot (2^m)^{1/2} + 24 \le \frac{1}{4}\cdot 2^m$（当 $m = 12$ 时，$2\cdot 64 + 24 = 152 \le 1024$）。将 $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ 的全体组成集按 $j \in \N$ 枚举，使 $U_{b, M_b(m)}$（$b \ge 2$）位于奇数下标 $j = 2b - 1$，其余全部偶数下标分派给 $\R \setminus \overline{\Q}$、$\Bad$ 及全部 $\mathrm{Ridout}(P, D, 1/(k+1))$。在引理~\ref{lem:pg-inter}(1) 取 $c = 1/2$ 时，下标 $j = 2b - 1$ 获得参数 $\beta_j = 2^{-2(j+1)}\beta = 2^{-(m + 4b)}$，故 $R_b := \beta_j^{-1} = 2^{m + 4b}$。对每个 $b \ge 2$，有 $(1 - b^{-1/2})^{-1} \le (1 - 2^{-1/2})^{-1} < 4$ 且 $\frac{3 R_b}{4\rho_0} = \frac{3}{2} R_b < 3 R_b^2$，而 $M_b(m) = \lceil(\log 48 + (2m + 8b)\log 2)/\log b\rceil$ 满足 $b^{M_b(m)} \ge 48 \cdot 2^{2m + 8b} = 48 R_b^2$（且因 $48 \cdot 4^{12+4b} > b^2$ 故 $M_b(m) \ge 2$）。取平方根即得""",

    r"""verifying~\eqref{eq:word-budget} for every $b \ge 2$ simultaneously. Thus Lemma~\ref{lem:pw-nondense}(2) and Lemma~\ref{lem:pg-inter}(1) prove that $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ is $(1/2, 2^{-m})$-winning on $[0, 1]$, whence Theorem~\ref{thm:pg-dim}(1) yields $\dim_H(\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m) \cap [0, 1]) \ge 1 - 1/m$, and Lemma~\ref{lem:pw-nondense}(1) ensures omission of $0^{M_b(m)-1}1$ across every base $b \ge 2$.""":
    r"""对所有 $b \ge 2$ 同时验证了~\eqref{eq:word-budget}。于是引理~\ref{lem:pw-nondense}(2) 与引理~\ref{lem:pg-inter}(1) 证明 $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ 在 $[0, 1]$ 上是 $(1/2, 2^{-m})$-必胜的，由定理~\ref{thm:pg-dim}(1) 得 $\dim_H(\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m) \cap [0, 1]) \ge 1 - 1/m$，且引理~\ref{lem:pw-nondense}(1) 保证在每个进制 $b \ge 2$ 中均遗漏 $0^{M_b(m)-1}1$。""",

    r"""Mahler \texorpdfstring{$S$}{S}-number refinement of type at most \texorpdfstring{$3$}{3}""":
    r"""型不超过 $3$ 的 Mahler $S$-数细化""",

    r"""Finally, we verify on paper that intersecting $\mathcal{B}_{\mathrm{all}}$ with all algebraic separation sets $\mathcal{S}_2(d, \varepsilon)$ preserves Hausdorff dimension $1$ and produces Mahler $S$-numbers~\cite{mahler1932} of type at most $3$.""":
    r"""最后，我们在纸面上验证将 $\mathcal{B}_{\mathrm{all}}$ 与所有代数分离集 $\mathcal{S}_2(d, \varepsilon)$ 相交仍保持满 Hausdorff 维数 $1$，并产生型不超过 $3$ 的 Mahler $S$-数~\cite{mahler1932}。""",

    r"""All-degree algebraic separation and Mahler $S$-number measure""":
    r"""全次数代数分离与 Mahler $S$-数度量""",

    r"""For every $d \ge 1$, $\varepsilon > 0$, and $c > 0$, the set $\mathcal{S}_2(d, \varepsilon)$ is $c$-potential winning.""":
    r"""对任意 $d \ge 1$、$\varepsilon > 0$ 与 $c > 0$，集合 $\mathcal{S}_2(d, \varepsilon)$ 是 $c$-势必胜的。""",

    r"""Every $x \in \Bad \cap \bigcap_{d \ge 1,\, \varepsilon \in \Q_{>0}} \mathcal{S}_2(d, \varepsilon)$ satisfies $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$ for every nonzero polynomial $P \in \Z[X]$ of degree at most $d$.""":
    r"""每个 $x \in \Bad \cap \bigcap_{d \ge 1,\, \varepsilon \in \Q_{>0}} \mathcal{S}_2(d, \varepsilon)$ 对任意次数不超过 $d$ 的非零多项式 $P \in \Z[X]$ 均满足 $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$。""",

    r"""For~(1), fix $\beta \in (0, 1/4)$ and $B_0$ of radius $\rho_0 > 0$, and put $\beta_1 := 2^{-2/c}\beta$ ($R_1 := \beta_1^{-1}$). Consider two distinct algebraic numbers $\alpha_1 \ne \alpha_2 \in \C$ of degrees $d_1, d_2 \le d$ and heights $H(\alpha_i) \in [H, 2H)$ ($H = 2^m$), with primitive irreducible minimal polynomials $P_1, P_2 \in \Z[X]$ and Mahler measures $M(P_i) \le \sqrt{d+1}\, H(P_i) < 2\sqrt{d+1}\, H$. If $P_1 \ne P_2$, their nonzero integer resultant obeys $1 \le |\Res(P_1, P_2)| \le |\alpha_1 - \alpha_2|\cdot 2^{d_1 d_2 - 1} M(P_1)^{d_2} M(P_2)^{d_1}$, yielding $|\alpha_1 - \alpha_2| \ge c_2(d) H^{-2d}$ with $c_2(d) := 2^{-(d^2+2d-1)}(d+1)^{-d}$. If $P_1 = P_2 = P$ ($d_1 \ge 2$), applying Hadamard's inequality to the Vandermonde matrix $V$ after subtracting row $1$ from row $2$ in $1 \le |\Disc(P)|^{1/2} = |a_{d_1}|^{d_1-1}|\det V|$ yields $|\alpha_1 - \alpha_2| \ge d_1^{-(d_1+2)/2} M(P)^{-(d_1-1)} \ge c_2(d) H^{-2d}$. Thus every distinct pair at scale $m$ obeys $|\alpha_1 - \alpha_2| \ge r_m := c_2(d) 2^{-2dm}$, whereas the target intervals $I_\R(\alpha) = \{x \in \R : |x - \alpha| < \delta_m\}$ have radius at most $\delta_m := 2^{-(2d+\varepsilon)m} = c_2(d)^{-1} r_m 2^{-\varepsilon m}$. Choose $m_0$ large enough that $4 c_2(d)^{-1} 2^{-\varepsilon m_0} < 1$ and the geometric series $\sum_{m \ge m_0} 2^{-c\varepsilon m}$ satisfies Alice's $(c, \beta_1)$-potential budget on every turn: assigning scale $m \ge m_0$ to turn $0$ when $r_m \ge 4\rho_0$ and to the unique first turn $k(m) \ge 1$ with $\rho_k \le r_m/4$ otherwise ensures $2\rho_k + 2\delta_m < r_m$, so at most one nonempty $I_\R(\alpha)$ at scale $m$ meets $B_{k(m)}$ (by the complex triangle inequality). Hence the large-height set $\mathcal{S}_2^{\ge m_0}(d, \varepsilon) := \{x \in \R : \forall \alpha \in \overline{\Q} \text{ with } \deg(\alpha) \le d,\; H(\alpha) \ge 2^{m_0},\; |x - \alpha| \ge H(\alpha)^{-2d-\varepsilon}\}$ is $(c, \beta_1)$-winning on $B_0$. Since $\R \setminus \overline{\Q}$ is $c$-potential winning by Lemma~\ref{lem:pw-bad}(1) (in particular $(c, 2^{-1/c}\beta)$-winning on $B_0$), Lemma~\ref{lem:pg-inter}(1) shows that $(\R \setminus \overline{\Q}) \cap \mathcal{S}_2^{\ge m_0}(d, \varepsilon)$ is $(c, \beta)$-winning on $B_0$. For any $x$ in this intersection, the small-height set $E_{d, m_0} := \{\alpha \in \overline{\Q} : \deg(\alpha) \le d,\; H(\alpha) < 2^{m_0}\}$ is finite and avoids $x$, so $C(x, d, \varepsilon) := \min\bigl(1,\, \min_{\alpha \in E_{d, m_0}} |x - \alpha| H(\alpha)^{2d+\varepsilon}\bigr) > 0$ gives $|x - \alpha| \ge C(x, d, \varepsilon) H(\alpha)^{-2d-\varepsilon}$ for every algebraic $\alpha$ of degree at most $d$. By monotonicity, $\mathcal{S}_2(d, \varepsilon)$ is $(c, \beta)$-winning on $B_0$, hence $c$-potential winning.""":
    r"""对于~(1)，固定 $\beta \in (0, 1/4)$ 与半径 $\rho_0 > 0$ 的闭球 $B_0$，并令 $\beta_1 := 2^{-2/c}\beta$（$R_1 := \beta_1^{-1}$）。考虑两个次数为 $d_1, d_2 \le d$、高度为 $H(\alpha_i) \in [H, 2H)$（$H = 2^m$）的互异代数数 $\alpha_1 \ne \alpha_2 \in \C$，其本原不可约极小多项式为 $P_1, P_2 \in \Z[X]$，Mahler 测度满足 $M(P_i) \le \sqrt{d+1}\, H(P_i) < 2\sqrt{d+1}\, H$。若 $P_1 \ne P_2$，其非零整数结式满足 $1 \le |\Res(P_1, P_2)| \le |\alpha_1 - \alpha_2|\cdot 2^{d_1 d_2 - 1} M(P_1)^{d_2} M(P_2)^{d_1}$，从而 $|\alpha_1 - \alpha_2| \ge c_2(d) H^{-2d}$，其中 $c_2(d) := 2^{-(d^2+2d-1)}(d+1)^{-d}$。若 $P_1 = P_2 = P$（$d_1 \ge 2$），在 $1 \le |\Disc(P)|^{1/2} = |a_{d_1}|^{d_1-1}|\det V|$ 中将 Vandermonde 矩阵 $V$ 的第 $2$ 行减去第 $1$ 行后施以 Hadamard 不等式，得 $|\alpha_1 - \alpha_2| \ge d_1^{-(d_1+2)/2} M(P)^{-(d_1-1)} \ge c_2(d) H^{-2d}$。因此尺度 $m$ 上任意互异数对均满足 $|\alpha_1 - \alpha_2| \ge r_m := c_2(d) 2^{-2dm}$，而目标区间 $I_\R(\alpha) = \{x \in \R : |x - \alpha| < \delta_m\}$ 的半径至多为 $\delta_m := 2^{-(2d+\varepsilon)m} = c_2(d)^{-1} r_m 2^{-\varepsilon m}$。选取充分大的 $m_0$，使 $4 c_2(d)^{-1} 2^{-\varepsilon m_0} < 1$ 且等比级数 $\sum_{m \ge m_0} 2^{-c\varepsilon m}$ 在每回合均满足 Alice 的 $(c, \beta_1)$-势预算：当 $r_m \ge 4\rho_0$ 时将尺度 $m \ge m_0$ 分配给第 $0$ 回合，否则分配给满足 $\rho_k \le r_m/4$ 的唯一首个回合 $k(m) \ge 1$，即可确保 $2\rho_k + 2\delta_m < r_m$，故由复三角不等式知尺度 $m$ 上至多一个非空 $I_\R(\alpha)$ 与 $B_{k(m)}$ 相交。因此大高度集 $\mathcal{S}_2^{\ge m_0}(d, \varepsilon) := \{x \in \R : \forall \alpha \in \overline{\Q} \text{ 满足 } \deg(\alpha) \le d,\; H(\alpha) \ge 2^{m_0},\; |x - \alpha| \ge H(\alpha)^{-2d-\varepsilon}\}$ 在 $B_0$ 上是 $(c, \beta_1)$-必胜的。又由引理~\ref{lem:pw-bad}(1) 知 $\R \setminus \overline{\Q}$ 为 $c$-势必胜集（特别地在 $B_0$ 上是 $(c, 2^{-1/c}\beta)$-必胜的），由引理~\ref{lem:pg-inter}(1) 即知 $(\R \setminus \overline{\Q}) \cap \mathcal{S}_2^{\ge m_0}(d, \varepsilon)$ 在 $B_0$ 上是 $(c, \beta)$-必胜的。对该交集中的任意 $x$，小高度集 $E_{d, m_0} := \{\alpha \in \overline{\Q} : \deg(\alpha) \le d,\; H(\alpha) < 2^{m_0}\}$ 有限且不含 $x$，故 $C(x, d, \varepsilon) := \min\bigl(1,\, \min_{\alpha \in E_{d, m_0}} |x - \alpha| H(\alpha)^{2d+\varepsilon}\bigr) > 0$ 对一切次数不超过 $d$ 的代数数 $\alpha$ 给出 $|x - \alpha| \ge C(x, d, \varepsilon) H(\alpha)^{-2d-\varepsilon}$。由单调性知 $\mathcal{S}_2(d, \varepsilon)$ 在 $B_0$ 上是 $(c, \beta)$-必胜的，从而为 $c$-势必胜集。""",

    r"""For~(2), let $P(X) = a_d \prod_{i=1}^d (X - \alpha_i) \in \Z[X]$ be primitive irreducible of degree $d \ge 2$, with $\alpha_1$ closest to $x$. Then $|\alpha_1 - \alpha_i| \le 2|x - \alpha_i|$ for $i \ge 2$ gives $|P(x)| \ge 2^{-(d-1)}|x - \alpha_1||P'(\alpha_1)|$. Factoring $1 \le |\Disc(P)|^{1/2} = |P'(\alpha_1)| \cdot |a_d|^{d-2} |\det V(\alpha_2, \dots, \alpha_d)|$ and applying Hadamard's inequality yields $|P'(\alpha_1)| \ge c_3(d) H(P)^{-(d-2)}$, which combines with $|x - \alpha_1| \ge C(x, d, \varepsilon) H(P)^{-2d-\varepsilon}$ to give $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$ (while degree $1$ follows directly from $x \in \Bad$). Factoring a general nonzero $P \in \Z[X]$ into primitive irreducible factors $Q_1 \cdots Q_r$ and using $\prod_j H(Q_j) \le 2^d M(P) \le 2^d \sqrt{d+1}\, H(P)$ extends the bound to all nonzero polynomials of degree at most $d$. Combining~(1) with Lemma~\ref{lem:pg-inter}(2) and Theorem~\ref{thm:pg-dim}(2) completes Theorem~\ref{thm:all-base-barrier}(3).""":
    r"""对于~(2)，设 $P(X) = a_d \prod_{i=1}^d (X - \alpha_i) \in \Z[X]$ 为 $d \ge 2$ 次本原不可约多项式，其中 $\alpha_1$ 距 $x$ 最近。则对 $i \ge 2$ 有 $|\alpha_1 - \alpha_i| \le 2|x - \alpha_i|$，给出 $|P(x)| \ge 2^{-(d-1)}|x - \alpha_1||P'(\alpha_1)|$。分解 $1 \le |\Disc(P)|^{1/2} = |P'(\alpha_1)| \cdot |a_d|^{d-2} |\det V(\alpha_2, \dots, \alpha_d)|$ 并应用 Hadamard 不等式得 $|P'(\alpha_1)| \ge c_3(d) H(P)^{-(d-2)}$，与 $|x - \alpha_1| \ge C(x, d, \varepsilon) H(P)^{-2d-\varepsilon}$ 结合即得 $|P(x)| \ge C'(x, d, \varepsilon) H(P)^{-(3d-2)-\varepsilon}$（而 $1$ 次情形直接由 $x \in \Bad$ 得出）。将一般非零 $P \in \Z[X]$ 分解为本原不可约因子 $Q_1 \cdots Q_r$ 并利用 $\prod_j H(Q_j) \le 2^d M(P) \le 2^d \sqrt{d+1}\, H(P)$，即将下界推广至所有次数不超过 $d$ 的非零多项式。将~(1) 与引理~\ref{lem:pg-inter}(2) 及定理~\ref{thm:pg-dim}(2) 结合，即完成定理~\ref{thm:all-base-barrier}(3) 的证明。""",

    r"""Relation to stronger winning theorems""":
    r"""与更强必胜定理的关系""",

    r"""Stronger winning properties are known separately for each component: Beresnevich, Nesharim, and Yang~\cite{beresnevich-nesharim-yang2022} proved that badly approximable points on Veronese curves are hyperplane absolute winning (yielding optimal algebraic-approximation exponents rather than $2d + \varepsilon$), while Broderick, Fishman, and Kleinbock~\cite{broderick-fishman-kleinbock2011} established winning properties for non-dense orbits of toral endomorphisms under Schmidt's game. The self-contained one-dimensional $(c, \beta)$-potential game in Sections~\ref{sec:potential-game}--\ref{sec:all-base} yields both full Hausdorff dimension for $\mathcal{B}_{\mathrm{all}}$ and $\mathcal{B}_{\mathrm{all}}^*$ and the explicit $x$-independent word-length budget $M_b(m)$ of Theorem~\ref{thm:all-base-barrier}(2) in a single elementary framework.""":
    r"""针对各个组成部分已有各自更强的必胜性质：Beresnevich、Nesharim 与 Yang~\cite{beresnevich-nesharim-yang2022} 证明了 Veronese 曲线上的坏逼近点具有超平面绝对必胜性（可给出最优代数逼近指数而非 $2d + \varepsilon$），而 Broderick、Fishman 与 Kleinbock~\cite{broderick-fishman-kleinbock2011} 在 Schmidt 博弈下建立了环面自同态非稠密轨道的必胜性。第~\ref{sec:potential-game}--\ref{sec:all-base} 节中的自洽一维 $(c, \beta)$-势博弈在单一初等框架内同时给出 $\mathcal{B}_{\mathrm{all}}$ 与 $\mathcal{B}_{\mathrm{all}}^*$ 的满 Hausdorff 维数以及定理~\ref{thm:all-base-barrier}(2) 中显式的、不依赖 $x$ 的字长预算 $M_b(m)$。""",

    r"""Alignment between manuscript theorems, Lean 4.36.0 modules (74 audited endpoints), and external / paper-only companions.""":
    r"""论文定理、Lean 4.36.0 模块（74 个审计端点）与外部 / 纸面伴随结果的对应关系。""",

    r"""Manuscript Result""":
    r"""论文结果""",

    r"""Lean 4 Module""":
    r"""Lean 4 模块""",

    r"""Audited Scope""":
    r"""审计范围""",

    r"""External / Paper Companion""":
    r"""外部输入 / 纸面伴随""",

    r"""Thm~\ref{thm:euler-beta-crt}, Lems.~\ref{lem:eb-basics}--\ref{lem:eb-block}""":
    r"""定理~\ref{thm:euler-beta-crt}、引理~\ref{lem:eb-basics}--\ref{lem:eb-block}""",

    r"""\texttt{EulerBetaReciprocity}""":
    r"""\texttt{EulerBetaReciprocity}""",

    r"""$14$ (series + mod $p$ CRT)""":
    r"""$14$（级数与模 $p$ 互反）""",

    r"""$\log 2$ boundary remark""":
    r"""$\log 2$ 边界注记""",

    r"""Thm~\ref{thm:multibase-equidist}, Lems.~\ref{lem:crt-lift}--\ref{lem:gram}""":
    r"""定理~\ref{thm:multibase-equidist}、引理~\ref{lem:crt-lift}--\ref{lem:gram}""",

    r"""$6$ (lift, band ineq., split, Gram)""":
    r"""$6$（提升、频带不等式、分块、Gram）""",

    r"""PNT + \cite[Cor.~4.5]{bourgain-chang2006}""":
    r"""素数定理 + \cite[Cor.~4.5]{bourgain-chang2006}""",

    r"""Prop.~\ref{prop:bbp-basic}""":
    r"""命题~\ref{prop:bbp-basic}""",

    r"""\texttt{BBPFormula}""":
    r"""\texttt{BBPFormula}""",

    r"""$12$ (BBP, resultant, shift)""":
    r"""$12$（BBP、结式、移位）""",

    r"""$4$-pole Baker remark""":
    r"""$4$-极点 Baker 注记""",

    r"""Thm~\ref{thm:intact-barriers}(1), Props.~\ref{prop:bbp-zero}--\ref{prop:zn-crt}""":
    r"""定理~\ref{thm:intact-barriers}(1)、命题~\ref{prop:bbp-zero}--\ref{prop:zn-crt}""",

    r"""\texttt{BBPZeroRelation}""":
    r"""\texttt{BBPZeroRelation}""",

    r"""$10$ (mod $8$ split, $Z_n$, CRT)""":
    r"""$10$（模 $8$ 分解、$Z_n$、CRT）""",

    r"""Bailey~\cite{bailey2023} + \cite[Cor.~4.5]{bourgain-chang2006}""":
    r"""Bailey~\cite{bailey2023} + \cite[Cor.~4.5]{bourgain-chang2006}""",

    r"""Thm~\ref{thm:intact-barriers}(2)--(3), Prop.~\ref{prop:disk-barrier}(1)""":
    r"""定理~\ref{thm:intact-barriers}(2)--(3)、命题~\ref{prop:disk-barrier}(1)""",

    r"""\texttt{AllBandAndDisk}""":
    r"""\texttt{AllBandAndDisk}""",

    r"""$6$ ($D_n^{(R)}$, $Z_n^{\mathrm{all}}$, wall, $D_4$)""":
    r"""$6$（$D_n^{(R)}, Z_n^{\mathrm{all}}$、壁垒、$D_4$）""",

    r"""Disk, AGM, Mahler barriers""":
    r"""圆盘、AGM、Mahler 障碍""",

    r"""Thm~\ref{thm:pg-dim}, Lems.~\ref{lem:pg-inter}--\ref{lem:pruning}""":
    r"""定理~\ref{thm:pg-dim}、引理~\ref{lem:pg-inter}--\ref{lem:pruning}""",

    r"""\texttt{PotentialGame}""":
    r"""\texttt{PotentialGame}""",

    r"""$9$ (games, pruning, $\dim_H=1$)""":
    r"""$9$（博弈、剪枝、$\dim_H=1$）""",

    r"""Missing-digit $K_\Sigma$ remark""":
    r"""缺数字 $K_\Sigma$ 注记""",

    r"""Thm~\ref{thm:all-base-barrier}(1)--(2), Lems.~\ref{lem:pw-bad}--\ref{lem:pw-nondense}""":
    r"""定理~\ref{thm:all-base-barrier}(1)--(2)、引理~\ref{lem:pw-bad}--\ref{lem:pw-nondense}""",

    r"""\texttt{BarrierAllBase}""":
    r"""\texttt{BarrierAllBase}""",

    r"""$17$ ($\Bad$, Ridout, $\mathrm{ND}_b$, unif.)""":
    r"""$17$（$\Bad$、Ridout、$\mathrm{ND}_b$、一致）""",

    r"""$\mu, \mu_b$; Prop.~\ref{prop:mahler-s}""":
    r"""$\mu, \mu_b$；命题~\ref{prop:mahler-s}""",

    r"""Verification alignment""":
    r"""形式化验证对应关系""",

    r"""The companion Lean~4.36.0 formalization (\texttt{lean/Main.lean}, 7 cold-built and \texttt{leanchecker -v} replayed modules totaling 7,673 lines, with all 74 audited endpoints depending exclusively on \texttt{propext}, \texttt{Classical.choice}, and \texttt{Quot.sound}) verifies the finite, algebraic, game-theoretic, and Hausdorff-dimension results listed in Table~\ref{tab:paper-lean-map}. Specifically, \texttt{EulerBetaReciprocity.lean} verifies Lemma~\ref{lem:eb-basics}, Lemma~\ref{lem:eb-block}, Theorem~\ref{thm:euler-beta-crt}, and Lemmas~\ref{lem:crt-lift}--\ref{lem:gram}: note that \texttt{bourgain\_chang\_block\_split} assumes the blockwise bound as a hypothesis and \texttt{eulerBeta\_plateau\_bands\_disjoint} and \texttt{cross\_base\_band\_disjoint\_2\_3} verify the band-endpoint inequalities, while the Prime Number Theorem count and final application of Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} concluding Theorem~\ref{thm:multibase-equidist} are proved on paper. The modules \texttt{BBPFormula.lean} and \texttt{BBPZeroRelation.lean} verify Proposition~\ref{prop:bbp-basic}, Proposition~\ref{prop:bbp-zero} (other than the Bailey shift comparison~\eqref{eq:bailey-shift}), and Proposition~\ref{prop:zn-crt}, while \texttt{AllBandAndDisk.lean} verifies Proposition~\ref{prop:multi-band-zero} (\texttt{allBandZeroHead\_spec} gives the error bound, prime matching, and denominator containment), the irrationality wall of Theorem~\ref{thm:intact-barriers}(3), and the $D_4$ congruence~\eqref{eq:disk-mod8}. Finally, \texttt{PotentialGame.lean} and \texttt{BarrierAllBase.lean} verify Lemmas~\ref{lem:pg-inter}--\ref{lem:pruning}, Theorem~\ref{thm:pg-dim} (\texttt{dyadic\_tree\_dimH\_ge} establishes the Hausdorff-dimension bound for the image of the dyadic coding), Lemmas~\ref{lem:pw-bad}--\ref{lem:pw-nondense}, and the dimension and membership assertions of Theorem~\ref{thm:all-base-barrier}(1)--(2) (\texttt{allBaseBarrier\_mem\_props} establishes transcendence, $\Bad$, Ridout, and $\mathrm{ND}_b$ membership, from which $\mu(x) = 2$ and $\mu_b(x) = 1$ follow on paper). The external Bourgain--Chang step, the companion barriers of Propositions~\ref{prop:disk-barrier}(2)--(3), \ref{prop:agm-barrier}, \ref{prop:mahler-hyper}, and the Mahler $S$-number refinement of Proposition~\ref{prop:mahler-s} are presented directly on paper above.""":
    r"""伴随的 Lean~4.36.0 形式化工程（\texttt{lean/Main.lean}，共 7 个冷构建并通过 \texttt{leanchecker -v} 内核重放的模块，总计 7,673 行，全部 74 个审计端点仅依赖于 \texttt{propext}、\texttt{Classical.choice} 与 \texttt{Quot.sound}）验证了表~\ref{tab:paper-lean-map} 所列的有限、代数、博弈论与 Hausdorff 维数结果。具体而言，\texttt{EulerBetaReciprocity.lean} 验证了引理~\ref{lem:eb-basics}、引理~\ref{lem:eb-block}、定理~\ref{thm:euler-beta-crt} 以及引理~\ref{lem:crt-lift}--\ref{lem:gram}：其中 \texttt{bourgain\_chang\_block\_split} 将分块界作为前提假设，\texttt{eulerBeta\_plateau\_bands\_disjoint} 与 \texttt{cross\_base\_band\_disjoint\_2\_3} 验证频带端点不等式，而完成定理~\ref{thm:multibase-equidist} 所需的素数定理计数与 Bourgain--Chang~\cite[Corollary~4.5]{bourgain-chang2006} 最终应用均在纸面证明。模块 \texttt{BBPFormula.lean} 与 \texttt{BBPZeroRelation.lean} 验证了命题~\ref{prop:bbp-basic}、命题~\ref{prop:bbp-zero}（不含 Bailey 移位比较~\eqref{eq:bailey-shift}）及命题~\ref{prop:zn-crt}，而 \texttt{AllBandAndDisk.lean} 验证了命题~\ref{prop:multi-band-zero}（\texttt{allBandZeroHead\_spec} 给出误差界、素数匹配与分母包含关系）、定理~\ref{thm:intact-barriers}(3) 的无理性壁垒以及 $D_4$ 同余式~\eqref{eq:disk-mod8}。最后，\texttt{PotentialGame.lean} 与 \texttt{BarrierAllBase.lean} 验证了引理~\ref{lem:pg-inter}--\ref{lem:pruning}、定理~\ref{thm:pg-dim}（\texttt{dyadic\_tree\_dimH\_ge} 建立了二进编码像的 Hausdorff 维数界）、引理~\ref{lem:pw-bad}--\ref{lem:pw-nondense} 以及定理~\ref{thm:all-base-barrier}(1)--(2) 的维数与成员性质断言（\texttt{allBaseBarrier\_mem\_props} 建立了超越性、$\Bad$、Ridout 与 $\mathrm{ND}_b$ 成员性，再由纸面推出 $\mu(x) = 2$ 与 $\mu_b(x) = 1$）。外部 Bourgain--Chang 步骤、命题~\ref{prop:disk-barrier}(2)--(3)、\ref{prop:agm-barrier}、\ref{prop:mahler-hyper} 的伴随障碍以及命题~\ref{prop:mahler-s} 的 Mahler $S$-数细化均已在上文纸面直接呈现。""",

}
