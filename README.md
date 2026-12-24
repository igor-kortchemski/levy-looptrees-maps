# Random Lévy looptrees and Lévy maps

[![CI](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main`: the library, the three Challenges and their
Solutions, and the axioms of all the statements. The other checks are in the
[report](FORMALIZATION_REPORT.md#verification).

This is a Lean 4 and Mathlib formalization of *Random Lévy looptrees and Lévy
maps* by Igor Kortchemski and Cyril Marzouk, *The Annals of Applied Probability* 35 (2025), no. 6,
3973–4029, [doi:10.1214/25-AAP2212](https://doi.org/10.1214/25-AAP2212)
([arXiv:2402.04098v3](https://arxiv.org/abs/2402.04098v3)). **The 25 numbered theorems, propositions, lemmas and
corollaries of the paper are formalized and proved, some of them in a corrected or adapted form given
below. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`
outside the Challenges.** No result cited by the paper is assumed, except in one place: the uniqueness
of the limit in the stable case of Theorems 2.3 and 6.3 has an explicit hypothesis. In the Brownian
case the limit is proved to be the Brownian sphere, up to an explicit factor, with the library
[brownian-map-lean](https://github.com/igor-kortchemski/brownian-map-lean). The remarks are not
formalized.

Links: [statements](LevyMaps/Statements) · [correspondence record](FORMALIZATION_REPORT.md) ·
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

The first three theorems are also stated with Mathlib only, in the *compared statements*.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`LevyMaps.Challenge.looptree_dimensions`](LevyMapsChallenge/Theorem11.lean) | $1\le\boldsymbol\gamma\le\boldsymbol\eta\le2$, and almost surely $\mathrm{Loop}(X^{\mathrm{ex}})$ has Hausdorff and lower Minkowski dimension $\boldsymbol\gamma$, and packing and upper Minkowski dimension $\boldsymbol\eta$ |
| Theorem 1.2 | [`LevyMaps.Challenge12.levyMap_dimensions`](LevyMapsChallenge/Theorem12.lean) | the rescaled maps have subsequential limits in law for the Gromov–Hausdorff–Prokhorov topology, and almost surely every such limit has Hausdorff and lower Minkowski dimension $2\boldsymbol\gamma$, and packing and upper Minkowski dimension $2\boldsymbol\eta$ |
| Theorem 6.2 | [`LevyMaps.Challenge62.labelledLooptrees_converge`](LevyMapsChallenge/Theorem62.lean) | if the transition densities of Lévy processes $X^k$ converge uniformly to those of $X$ at every time $t>0$, then the paths, their looptrees $\mathrm{Loop}^{1/2}$ and their Gaussian labels $Z^{1/3}$ converge jointly in law, for the processes on $[0,1]$, their bridges and their excursions |
| Theorem 2.1 | [`labelledBridge_converges`, `labelledBridge_looptree_converges`](LevyMaps/Statements/Theorem21.lean) | exchangeable bridges with steps at least $-1$ whose rescalings converge to the bridge of $X$ have excursions and uniform good labels that converge jointly to $X^{\mathrm{ex}}$ and $Z^{1/3}$; if moreover the number of odd steps, divided by $r_n^2$, converges in probability to $2a\beta$, the looptrees converge jointly to $\mathrm{Loop}^{(a+1)/2}(X^{\mathrm{ex}})$ |
| Theorem 2.3 | [`jointMapLimit_theorem23`](LevyMaps/Statements/Theorem23.lean) and four others | the path, the labels and the distances of the maps have joint subsequential limits, with the bounds and the two-point law of the paper; in the Brownian case ([`mapCodes_converge_brownian`](LevyMaps/Statements/Theorem23.lean)) the whole sequence of rescaled maps converges in law to the Brownian sphere, with distances multiplied by $(2\beta)^{1/4}/\sqrt3$; in the stable case the limit is unique and given by the chain distance $D^*$, under a hypothesis |
| Corollary 3.1 | [`corollary31`](LevyMaps/Statements/Corollary31.lean) | for biconditioned Boltzmann maps whose step distribution is centred with $\nu(k)\sim c\,k^{-1-\alpha}$, $1<\alpha<2$, the looptrees converge and have dimension $\alpha$, and the subsequential limits of the maps have dimension $2\alpha$ |
| Theorem 6.3 | [`jointMapLimits_converge`](LevyMaps/Statements/Theorem63.lean) | in the setting of Theorem 6.2, the limits of the maps are tight and their limits are limits of maps for $X$, jointly with the looptrees; uniqueness of the limit in the Brownian and stable cases, as in Theorem 2.3 |

The [report](FORMALIZATION_REPORT.md#result-correspondence) lists the 18 other results, with their Lean
names. In Theorem 1.2, the law of the maps depends only on the face degrees, and their coding bridges,
divided by $r_k\to\infty$, converge in law to the bridge of $X$; the distances are multiplied by
$(2r_k)^{-1/2}$.

The main points where the Lean statements are not those of the printed text are:

- **Uniqueness (Theorems 2.3 and 6.3).** The proof uses a two-point identity which the paper takes
  from cited works: for two independent uniform points $U$ and $V$, the explicit distance
  $D^*(U,V)$ of the limit has the law of $Z_U-\min Z$. In the Brownian case it is proved
  ([`brownianTwoPointIdentity`](LevyMaps/Statements/BrownianTwoPoint.lean)); in the stable case it is a named
  hypothesis, `StableTwoPointIdentity`.
- **Constant of the Brownian case.** When $X$ has no jumps, with $\beta$ the coefficient of $\lambda^2$ in
  $\psi$, the factor is $(2\beta)^{1/4}/\sqrt3$, where the paper prints
  $\sqrt{\beta/3}$.
- **Two uniform points (Theorems 2.3(4) and 6.3).** The identity between $D(U,V)$ and $Z_U-\min Z$ is
  proved in law for two independent uniform points, and not as an identity between processes.
- **Map distances.** They are indexed by the positions of the coding tree, and not by the list of vertices
  with the distinguished vertex first, as in the paper.
- **Lemmas 4.5 and 4.6** are proved for the processes built from a Poisson measure, without the
  identification of these processes with the spine of the looptree.
- **Proposition 4.10** is proved around almost every time of the excursion, instead of the root of the
  infinite looptree. This is the form that Theorem 1.2 uses.
- **Corrected statements.** Several statements have an added condition or a corrected constant or formula.

In Theorem 6.2, the densities converge for $t>0$, since there is none at $t=0$, and the looptree
distance of a path that goes below its starting point is a sum over all jumps, which agrees with
formula (2.6) of the paper for excursions. The
[report](FORMALIZATION_REPORT.md#form-of-the-statements) gives these points in full, with the other
conventions.

## Where to start

- [LevyMapsChallenge/](LevyMapsChallenge): the three statements with all their definitions, importing
  only Mathlib. Their `sorry`s are deliberate, since these files only state.
  [LevyMapsSolution/](LevyMapsSolution) contains the same statements, proved.
- [Statements/](LevyMaps/Statements): all the results, in the library's own language, on Skorokhod spaces;
  each docstring gives the number in the paper and the differences with the printed text.
- [Statements/Theorem11.lean](LevyMaps/Statements/Theorem11.lean),
  [Theorem12.lean](LevyMaps/Statements/Theorem12.lean) and
  [Theorem62.lean](LevyMaps/Statements/Theorem62.lean): the main theorems, with companion statements
  showing that the hypotheses on the Lévy process hold in examples (such as stable processes) and that
  bridges, looptrees and labels exist.
- [Proofs/](LevyMaps/Proofs): the proofs, by subject: Lévy processes and their bridges, looptrees,
  labels, dimensions, and the assembly of each theorem.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`),
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.3` (commit
`00c8fa9588371dbdf4b4badb2f446110bf65d920`) and
[brownian-map-lean](https://github.com/igor-kortchemski/brownian-map-lean) `v0.2.0` (commit
`07325bb0267b1f2f2d9bcab68c39e87285e96d1d`), locked in [lake-manifest.json](lake-manifest.json).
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
proofs. DeepSeek and Kimi (Moonshot AI) models wrote most proofs, through Open Math OS. GPT-6.2 Sol
drafted some statements. GPT-6.3 Astra and Gemini Carbon High reviewed proof routes and statements,
and GPT-6.2 Sol reviewed statements. Igor Kortchemski approved the formal statements before proof work
on them. The kernel checked every proof. No human line-by-line review of the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/levy-looptrees-maps/issues) or a pull request,
keeping the pinned versions and the statements unchanged.
