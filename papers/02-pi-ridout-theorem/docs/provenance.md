# Provenance and Contributions

## Lineage

1. **Upstream irrationality foundation (`\mu(\pi) = 2`):** Uses the separated-weight interpolation theorem and Gaussian-integer core formalized in OpenAI's September 2026 Lean 4 development (archived commit `3344da59...`, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean `v4.36.0`).
2. **Fixed-base and smooth-denominator bridge (`\mu_b(\pi) = 1`):** Inherits the 863 Lean modules enumerated in [verification/inherited-modules.txt](../verification/inherited-modules.txt) from [YinkaiYu/pi-base-b-irrationality-exponent](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent) (commit `e6b9f208e1f7d6c7d5499b630c069548b51b3bdd`).
3. **Current repository extensions (64 follow-up Lean modules & unified monograph):** Extends the method to arbitrary overlapping finite prime sets $(P, D)$ and unreduced fractions, proves continued-fraction smooth-part vanishing, derives $b$-ary first-repeat complexity $\ge 2$ and fifteen-block template obstructions, and constructs a changing-base Cantor probability measure realizing all invariant digit laws while preserving every two-sided Ridout inequality.

## Authorship and AI Roles

- **Yin-Kai Yu** (Institute of Physics, Chinese Academy of Sciences): Formulated the research problem, constructed the AI-automated research environment, reviewed the manuscript and artifacts, and assumes authorial responsibility.
- **OpenAI GPT-6.2 Astra:** Produced initial mathematical derivations and the companion Lean 4.36.0 formalization of the two-sided Ridout theorem, digit complexity bounds, and Cantor barrier measure.
- **Google Gemini:** Rewrote and unified the self-contained 24-page mathematical manuscript ([paper/main.tex](../paper/main.tex)), verified all 31 bibliography entries ([paper/refs.bib](../paper/refs.bib)), designed the vector figures and bilingual online reader tooling ([scripts/export_paper.py](../scripts/export_paper.py)), and organized repository documentation and CI infrastructure.
