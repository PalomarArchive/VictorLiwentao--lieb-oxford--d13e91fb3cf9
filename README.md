# An effective series for the sharp Lieb–Oxford constant

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 11, 2026

[Paper (10 pages)](lieb-oxford.pdf) · [Main theorem in Lean](ProofAtlas/LiebOxford/Sharp.lean#L21) · [Paper-to-Lean guide](docs/378.md) · [LaTeX](lieb-oxford.tex) · [BibTeX](citation.bib)

How negative can the indirect Coulomb energy of a system of particles be? The sharp Lieb–Oxford constant is the smallest number $C$ for which

$$
E_{\mathrm{ind}}(P) \geq -C \int_{\mathbb{R}^3} \rho_P(x)^{4/3}\,dx
$$

holds for every positive particle number and every symmetric probability law $P$ with a density for its expected counting measure and finite energy and density terms. The indirect energy is the expected pair energy minus the direct Coulomb energy of the density $\rho_P$.

## The result

[Theorem 1.1](ProofAtlas/LiebOxford/Sharp.lean#L35) gives rational numbers $b_n$ defined by [finite sums over arrays](ProofAtlas/LiebOxford/Formula.lean#L55). For every $n\geq 1$,

$$
b_n < C_{\mathrm{LO}} \leq b_n + 12\cdot 2^{-n}.
$$

The upper bound holds for **all** particle numbers. For the lower bound, the proof constructs a symmetric law on $3\cdot 2^{3n}$ particles that violates the inequality with $C=b_n$. Together the bounds give the absolutely convergent series

$$
C_{\mathrm{LO}} = b_1 + \sum_{n=1}^{\infty}(b_{n+1}-b_n).
$$

Stopping at $b_{p+4}$ gives error below $2^{-p}$. The arrays grow too quickly for a practical decimal calculation. The examples in this repository use a smaller auxiliary grid.

## Reading the proof

| Question | Paper | Lean |
| --- | --- | --- |
| How are probability laws, densities and Coulomb energies represented? | [§1](lieb-oxford.pdf#page=1) | [Full statement](ProofAtlas/LiebOxford/Sharp.lean#L21) and [measure formulation](ProofAtlas/LiebOxford/Original.lean) |
| How can a bound for finitely many particles control every particle number? | [§§3–4](lieb-oxford.pdf#page=3) | [Localization](docs/localization.md), [particle transfer](docs/transfer.md) and [Theorem 1.2](ProofAtlas/LiebOxford/ParticleReduction.lean#L17) |
| Why does every smaller candidate fail? | [§5](lieb-oxford.pdf#page=6) | [Realizing arrays](ProofAtlas/LiebOxford/Realization.lean) and [witness for each smaller constant](ProofAtlas/LiebOxford/Truncation.lean#L28) |
| How does the grid approximate arbitrary laws? | [§6](lieb-oxford.pdf#page=7) | [Encoding guide](docs/encoding.md) |
| What precision can one guarantee at a fixed particle number? | [Corollary 7.1](lieb-oxford.pdf#page=9) | [Uniform bound](ProofAtlas/LiebOxford/FixedUniform.lean#L161) and [enumeration](docs/enumeration.md) |

## Reproduce the proof

Use [elan](https://github.com/leanprover/elan), Git and Python 3. The full verification requires Linux with bubblewrap enabled. Run from the repository root.

```sh
lake exe cache get
lake build
./verification/verify.sh
```

[Challenge.lean](Challenge.lean) states the six compared theorems using only Mathlib. The [verification guide](docs/verification.md) covers the 69 proof modules, the comparison with these statements and the kernel replay. The [statement map](formalization.yaml) identifies the declarations associated with the manuscript.

## Reproduce the paper

[Manuscript notes](verification.md) · [Rational arithmetic](formula.py) · [Checks](check.py) · [Recorded output](check.log)

The checks use Python 3.10 or newer with its standard library. The paper builds with pdfLaTeX.

```sh
./verification/check_sources.sh
sh build.sh
```

The [original draft](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems/378) credits Wentao Li and ChatGPT (OpenAI). The [Lean development](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/4d6b603af1311d59b90d7179bacdc96087a5352c/lean/ProofAtlas/LiebOxford) used OpenAI Codex. The statements in `Challenge.lean` and the modules that connect them to the library were written with Claude Code. Please cite the manuscript and include the commit when referring to the formalization.

## License

The code and the paper are available under the [Apache License 2.0](LICENSE).
