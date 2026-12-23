# Random Lévy looptrees and Lévy maps

[![CI](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main`: the library, the three Challenges and their
Solutions, and the axioms of the theorems. The other checks are in the
[report](FORMALIZATION_REPORT.md#verification).

This is a Lean 4 and Mathlib formalization of the main theorems of *Random Lévy looptrees and Lévy
maps* by Igor Kortchemski and Cyril Marzouk, *The Annals of Applied Probability* 35 (2025), no. 6,
3973–4029, [doi:10.1214/25-AAP2212](https://doi.org/10.1214/25-AAP2212)
([arXiv:2402.04098v3](https://arxiv.org/abs/2402.04098v3)). **Theorems 1.1, 1.2 and 6.2 are proved,
without assuming any result cited by the paper. The proofs use only the axioms `propext`,
`Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenges.** The other 22 numbered
results of the paper are not formalized here.

Links: [statements](LevyMapsChallenge) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

Let $X$ be a Lévy process without negative jumps and with paths of infinite variation, with Laplace
exponent $\psi(\lambda)=\log\mathbb E[e^{-\lambda X_1}]$, such that the characteristic function of
$X_t$ is integrable for every $t>0$. Its growth at infinity is measured by the exponents

$$
\boldsymbol\gamma=\sup\{c\ge0:\lambda^{-c}\psi(\lambda)\to\infty\},\qquad
\boldsymbol\eta=\inf\{c\ge0:\lambda^{-c}\psi(\lambda)\to0\}.
$$

The normalized excursion $X^{\mathrm{ex}}$ of $X$ codes a looptree $\mathrm{Loop}(X^{\mathrm{ex}})$,
in which each jump of the excursion gives a cycle. Lévy maps are the scaling limits, along
subsequences, of random bipartite plane maps coded by paths that converge to $X^{\mathrm{ex}}$.

| Paper | Compared statement | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`LevyMaps.Challenge.looptree_dimensions`](LevyMapsChallenge/Theorem11.lean) | $1\le\boldsymbol\gamma\le\boldsymbol\eta\le2$, and almost surely $\mathrm{Loop}(X^{\mathrm{ex}})$ has Hausdorff and lower Minkowski dimension $\boldsymbol\gamma$, and packing and upper Minkowski dimension $\boldsymbol\eta$ |
| Theorem 1.2 | [`LevyMaps.Challenge12.levyMap_dimensions`](LevyMapsChallenge/Theorem12.lean) | the rescaled maps have subsequential limits in law for the Gromov–Hausdorff–Prokhorov topology, and almost surely every such limit has Hausdorff and lower Minkowski dimension $2\boldsymbol\gamma$, and packing and upper Minkowski dimension $2\boldsymbol\eta$ |
| Theorem 6.2 | [`LevyMaps.Challenge62.labelledLooptrees_converge`](LevyMapsChallenge/Theorem62.lean) | if the transition densities of Lévy processes $X^k$ converge uniformly to those of $X$ at every time $t>0$, then the paths, their looptrees $\mathrm{Loop}^{1/2}$ and their Gaussian labels $Z^{1/3}$ converge jointly in law, for the processes on $[0,1]$, their bridges and their excursions |

In Theorem 1.2, the law of the maps depends only on the face degrees, and their coding bridges,
divided by $r_k\to\infty$, converge in law to the bridge of $X$; the distances are multiplied by
$(2r_k)^{-1/2}$.

Two points of Theorem 6.2 differ from the printed text: the densities converge for $t>0$, since there
is none at $t=0$, and the looptree distance of a path that goes below its starting point is a sum over
all jumps, which agrees with formula (2.6) of the paper for excursions. The
[report](FORMALIZATION_REPORT.md#form-of-the-statements) gives these and the other conventions.

## Where to start

- [LevyMapsChallenge/](LevyMapsChallenge): the three statements with all their definitions, importing
  only Mathlib. Their `sorry`s are deliberate, since these files only state.
  [LevyMapsSolution/](LevyMapsSolution) contains the same statements, proved.
- [Statements/Theorem11.lean](LevyMaps/Statements/Theorem11.lean),
  [Theorem12.lean](LevyMaps/Statements/Theorem12.lean) and
  [Theorem62.lean](LevyMaps/Statements/Theorem62.lean): the theorems in the library's own language, on
  Skorokhod spaces, with companion statements showing that the hypotheses on the Lévy process hold in
  examples (such as stable processes) and that bridges, looptrees and labels exist.
- [Proofs/](LevyMaps/Proofs): the proofs, by subject: Lévy processes and their bridges, looptrees,
  labels, dimensions, and the assembly of each theorem.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`) and
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.2` (commit
`2c870a62a4ce3c51a451342f7d4431b7d3a559c1`), locked in [lake-manifest.json](lake-manifest.json).
Install Lean with the [official guide](https://leanprover-community.github.io/install/project.html),
then run:

```bash
git clone https://github.com/igor-kortchemski/levy-looptrees-maps.git
cd levy-looptrees-maps
lake exe cache get
lake build
lake build LevyMapsChallenge LevyMapsSolution
```

Do not run `lake update`. In VS Code, open the cloned folder itself. To compare a Challenge with its
Solution, run `python3 -I scripts/local_compare.py ../compare-1.1 --config comparator/1.1.json` from
the clone, and likewise for `1.2` and `6.2`. Each output folder must lie outside the clone and be new
or empty. The script checks that the compared theorem and every constant it reaches agree in the two
files, that the proof uses only the permitted axioms, and that the Solution replays in two kernel
checkers shipped with Lean, `leanchecker` and NanoDa. It runs without the sandbox of `lake comparator`
and is not an official report of [Palomar](https://github.com/PalomarRegistry), a registry of
Lean formalizations. The [CI workflow](.github/workflows/lean_action_ci.yml) runs
the builds above and checks the axioms; it does not run the comparison. The checks completed are in
the [report](FORMALIZATION_REPORT.md#verification).

## How it was made

The formalization was produced in December 2026, on foundations written in November 2026, with AI
coding agents under the direction of Igor Kortchemski, a coauthor of the paper. Claude Opus and
Sonnet, in Claude Code, coordinated, planned and audited, and wrote definitions, statements and
proofs. DeepSeek and Kimi (Moonshot AI) models wrote most proofs, through Open Math OS. GPT-6.3 Astra
and Gemini Carbon High reviewed the proof routes, and Astra and GPT-6.2 Sol reviewed statements. Igor
Kortchemski approved the formal statements before proof work on them. The kernel checked every proof.
No human line-by-line review of the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/levy-looptrees-maps/issues) or a pull request,
keeping the pinned versions and the statements unchanged.
