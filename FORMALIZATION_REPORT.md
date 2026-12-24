# Formalization report

Lean 4 formalization of *Random Lévy looptrees and Lévy maps* by Igor Kortchemski
and Cyril Marzouk. Notation is that of the paper.

## Scope and versions

- **Paper formalized:** arXiv:2402.04098v3. The published version, Ann. Appl. Probab. 35 (2025), no. 6,
  3973–4029, doi:10.1214/25-AAP2212, has the same numbering.
- **In scope:** the 25 numbered theorems, propositions, lemmas and corollaries. All are proved, in the
  form described below.
- **Assumed:** no result cited by the paper, except in the stable case of the uniqueness statements of
  Theorems 2.3(5) and 6.3, which has an explicit hypothesis (see [below](#theorems-21-23-63-and-corollary-31)).
- **Not formalized:** the remarks; the identification of the Poisson model of Lemmas 4.5 and 4.6 with the
  spine of the looptree; Proposition 4.10 in the infinite looptree; the identity between processes of
  Theorems 2.3(4) and 6.3, which is replaced by its version for two uniform points; and, in the stable
  case, the identification of the limits of Theorems 2.3(5) and 6.3 with the stable maps: the limit is
  given by the chain distance $D^*$.
- **Lean:** toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, random-trees-lean `v1.1.3`,
  brownian-map-lean `v0.2.0`.

## Result correspondence

Theorems 1.1, 1.2 and 6.2 appear twice: in the library, on its Skorokhod and Gromov–Hausdorff–Prokhorov
spaces, and with Mathlib only, in a Challenge that repeats all its definitions: this second form is the *compared
statement*, which can be read without the library. The Solution of the same name deduces it from the
first. The folders `entries/1.1`, `entries/1.2` and `entries/6.2` hold the metadata of one entry for each
theorem in [Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations.

| Paper | Library | Compared statement | Entry |
| --- | --- | --- | --- |
| Theorem 1.1 | `LevyMaps.looptree_dimensions` | `LevyMaps.Challenge.looptree_dimensions` in `LevyMapsChallenge/Theorem11.lean` | 1.1 |
| Theorem 1.2 | `LevyMaps.levyMap_dimensions` and `LevyMaps.exists_subseq_tendsto_rescaledMapLaw` | `LevyMaps.Challenge12.levyMap_dimensions` in `LevyMapsChallenge/Theorem12.lean` | 1.2 |
| Theorem 6.2 | `LevyMaps.labelledLooptrees_converge` and `LevyMaps.labelledLooptree_spec` | `LevyMaps.Challenge62.labelledLooptrees_converge` in `LevyMapsChallenge/Theorem62.lean` | 6.2 |

The 22 other results are stated in the library only, in the namespace `LevyMaps`. They have no
Mathlib-only statement and no entry.

| Paper | Library | Module of `LevyMaps/Statements` |
| --- | --- | --- |
| Theorem 2.1 | `labelledBridge_converges`, `labelledBridge_looptree_converges` | [`Theorem21`](LevyMaps/Statements/Theorem21.lean) |
| Theorem 2.3 | `pointDistCode_converges`, `jointMapLimit_theorem23`, `jointMapLimit_looptree_converges`, `mapCodes_converge_brownian`, `mapCodes_converge_stable` | [`Theorem23`](LevyMaps/Statements/Theorem23.lean), with [`BrownianSphere`](LevyMaps/Statements/BrownianSphere.lean) and [`BrownianTwoPoint`](LevyMaps/Statements/BrownianTwoPoint.lean) |
| Corollary 3.1 | `corollary31`, from `corollary31_conditional` and `corollary31_bridges_converge` | [`Corollary31`](LevyMaps/Statements/Corollary31.lean) |
| Proposition 4.1 | `looptree_ae_volume_ball_lt` | [`LooptreeEstimates`](LevyMaps/Statements/LooptreeEstimates.lean) |
| Proposition 4.2 | `jointMapLimit_ae_volume_ball_lt` | [`JointLimit`](LevyMaps/Statements/JointLimit.lean) |
| Lemma 4.3 | `looptreeDist_eq_zero_iff`, `looptreeDist_eq_zero_count` | [`LooptreeLemmas`](LevyMaps/Statements/LooptreeLemmas.lean) |
| Lemma 4.4 | `IsBridgeLaw.ae_looptree_ball_subset`, `RegularExcursion.looptree_ball_subset` | [`LooptreeGeometry`](LevyMaps/Statements/LooptreeGeometry.lean) |
| Lemma 4.5 (Poisson model) | `spinePoisson_laplace` | [`SpinePoisson`](LevyMaps/Statements/SpinePoisson.lean) |
| Lemma 4.6 (Poisson model) | `spinePoisson_ae_prepassage_le` | [`SpinePoisson`](LevyMaps/Statements/SpinePoisson.lean) |
| Lemma 4.7 | `IsBridgeLaw.identDistrib_looptreeBallVolumes_reflect`, `IsBridgeLaw.identDistrib_looptreeDist_reflect` | [`LooptreeGeometry`](LevyMaps/Statements/LooptreeGeometry.lean) |
| Lemma 4.8 | `jointMapLimit_ae_dist_eq_zero_of_looptreeDist_eq_zero` | [`LooptreeGeometry`](LevyMaps/Statements/LooptreeGeometry.lean) |
| Lemma 4.9 | `jointMapLimit_spec` (module `JointLimit`), `ae_separates_of_tendsto_jointLaw`, `separates_of_tendsto_treeCode`, `exists_separates_of_tendsto_rescaledMapLaw` | [`LooptreeLemmas`](LevyMaps/Statements/LooptreeLemmas.lean) |
| Proposition 4.10 (variant) | `exists_separatingPair_near` | [`LooptreeLemmas`](LevyMaps/Statements/LooptreeLemmas.lean) |
| Lemma 4.11 | `ae_eventually_trace_or_randomGap` | [`LooptreeLemmas`](LevyMaps/Statements/LooptreeLemmas.lean) |
| Lemma 4.12 | `brownian_ae_dyadic_ruin` | [`BrownianRuin`](LevyMaps/Statements/BrownianRuin.lean) |
| Proposition 5.1 | `looptree_ae_exists_holder` | [`LooptreeEstimates`](LevyMaps/Statements/LooptreeEstimates.lean) |
| Lemma 5.2 | `levy_maximal_inequality` | [`LooptreeLemmas`](LevyMaps/Statements/LooptreeLemmas.lean) |
| Corollary 5.3 | `levy_small_jumps_maximal_inequality` | [`LooptreeEstimates`](LevyMaps/Statements/LooptreeEstimates.lean) |
| Corollary 5.5 | `labels_ae_exists_holder` | [`LooptreeEstimates`](LevyMaps/Statements/LooptreeEstimates.lean) |
| Proposition 5.6 | `jointMapLimit_ae_exists_holder` | [`JointLimit`](LevyMaps/Statements/JointLimit.lean) |
| Lemma 6.1 | `levyProcesses_converge` | [`LooptreeLemmas`](LevyMaps/Statements/LooptreeLemmas.lean) |
| Theorem 6.3 | `jointMapLimits_converge` | [`Theorem63`](LevyMaps/Statements/Theorem63.lean) |

Several of these results rest on the *joint limits* of the maps, `IsJointMapLimit`: the limits in law,
along subsequences, of the rescaled path, labels and graph distances of the maps of Theorem 1.2. Their
existence and first properties are in `jointMapLimit_spec` (module `JointLimit`), and every result on
the limits of the maps holds for all of them.

**Common hypotheses.** They are those of Section 1.2 of the paper: characteristics $(d,\beta,\pi)$ with
$\beta\ge0$, $\pi$ carried by $(0,\infty)$, $\int(r\wedge r^2)\,\pi(dr)<\infty$, and $\beta>0$ or
$\int_0^1r\,\pi(dr)=\infty$; a càdlàg Lévy process $X$ on any probability space, with
$\mathbb E[e^{-\lambda X_1}]=e^{\psi(\lambda)}$ for $\lambda\ge0$; and, for every $t>0$, integrability of
the characteristic function of $X_t$.

**Companion statements**, proved in `LevyMaps/Statements`: $1\le\boldsymbol\gamma\le\boldsymbol\eta\le2$;
every admissible triple is that of a Lévy process; the integrability condition holds when $\beta>0$ and
for the $\alpha$-stable processes, $1<\alpha<2$; the bridge from $0$ to any $x$ exists and is unique in
law; the looptree distance and the law of the labels are well defined; for paths that stay above their
starting point, the distance of Theorem 6.2 is that of formula (2.6).

## Form of the statements

### Theorems 1.1, 1.2 and 6.2

1. **Bridge and excursion.** The bridge from $0$ to $x$ is a càdlàg process $b$ with $b_1=x$ whose law on
   $[0,a]$, for each $a<1$, has density $p_{1-a}(x-X_a)/p_1(x)$ with respect to that of $X$. It is given
   on any probability space. The excursion is the Vervaat transform of the bridge from $0$ to $0$.
2. **Dimensions.** The Minkowski dimensions use the least number of closed balls of radius $\varepsilon$,
   centred in the set, whose union covers it, as in the published version (arXiv v3 prints an
   intersection of balls). The packing dimension is defined as the infimum over countable covers of the
   supremum of the upper Minkowski dimensions; its equivalence with the definition by packing measures
   is not formalized. Theorem 1.1 is stated for $\mathrm{Loop}=\mathrm{Loop}^1$, as in the paper, whose
   remark that it extends to $\mathrm{Loop}^a$ is not formalized.
3. **Maps (Theorem 1.2).** A rooted pointed bipartite plane map with $n$ edges is a pair of permutations
   of $2n$ numbered oriented edges, with a root and a vertex, whose graph is connected and which satisfies
   Euler's formula for the sphere; the hypothesis on the law, (2.10), is on maps up to renumbering. The
   number of edges is strictly increasing along the sequence. The hypothesis of convergence is on the
   coding bridge, whose increments are those of the coding path in uniform random order, read at the
   times $\lfloor nt\rfloor$ as in the paper. This path is built from the face degrees and an
   independent uniform permutation: under (2.10) it has the law of the bridge that the paper obtains from
   the bijection between maps and labelled trees, but the statement does not contain this fact. The
   vertices, the distinguished one included, carry the uniform probability measure. That maps satisfying
   the hypotheses exist for each $X$ is not formalized.
4. **Subsequential limits (Theorem 1.2).** The statement contains their existence: from every
   subsequence one can extract a further one along which the rescaled maps converge in law. The
   dimensions are those of every limit, along every subsequence and on every probability space.
5. **Convergence in law (Theorems 1.2 and 6.2).** The Mathlib-only statements test it on the bounded
   functions that preserve convergent sequences. For a metric topology these are the bounded continuous
   functions. The Solutions prove, for each of the convergences used, that the notion is equivalent to
   Mathlib's convergence in distribution, from the general lemma `LevyMaps.Palomar.convergesInLaw_iff`.
6. **Densities (Theorem 6.2).** Uniform convergence is assumed for every $t>0$; the paper writes $t\ge0$,
   but there is no density at $t=0$. The processes are indexed by integers $k\to\infty$. The bridges go from
   $0$ to any $x$, where the paper takes $x=0$. The library theorem allows any countably generated filter,
   hence a real parameter.
7. **Looptree distance (Theorem 6.2).** For the process on $[0,1]$ and its bridges, the distance is the
   sum over all jump times of the distances between the positions of the two points on the cycle, plus
   the continuous part. Formula (2.6) gives this for excursions, but when two times have no common
   ancestor it omits cycles, and it need not satisfy the triangle inequality on paths that go below
   their starting point. Theorems 1.1 and 1.2 only involve excursions. The sums over the jumps are
   Lean's `tsum`, which is zero by convention for a divergent series; these series converge, by comparison
   with that of `NoNegJump.summable_residual`.
8. **Labels (Theorem 6.2).** Given the path, the labels are a continuous centred Gaussian process with the
   covariance of Section 2.2 of the paper, described by its conditional characteristic functions. They are
   defined on a copy of the path, since the space on which the path is given need not carry them. The
   statement includes the existence of looptrees and labels, and holds for all of them.

### Theorems 2.1, 2.3, 6.3 and Corollary 3.1

1. **Condition (2.11) of Theorem 2.1(2).** The number of odd steps divided by $r_n^2$ converges in
   probability to $2a\beta$, where the paper prints $a\beta^2$: with $\beta$ the coefficient of
   $\lambda^2$ in $\psi$, the variance of the Brownian part is $2\beta$. For steps $\pm1$ and
   $r_n=\sqrt n$ one has $\beta=1/2$ and the limit is $1$, so $a=1$.
2. **Theorem 2.3(4).** The paper states the identity in law between the processes $D(U,\cdot)$ and
   $Z-\min Z$. The Lean statement is the identity in law of $D(U,V)$ and $Z_U-\min Z$ for
   independent uniform $U$ and $V$, independent of the limit (`MapTwoPointIdentity`). It is also the form
   used in Theorem 6.3.
3. **Uniqueness, Theorem 2.3(5) and the end of Theorem 6.3.** The proof of the paper takes one
   ingredient from the works it cites, the two-point identity for the explicit distance $D^\ast$
   (`mapDistStar`): $D^\ast(U,V)$ has the law of $Z_U-\min Z$. When the Lévy measure vanishes, this identity
   is the theorem `brownianTwoPointIdentity`, deduced from the two-point law of the library
   brownian-map-lean, and the convergence has no further hypothesis. When
   $\psi(\lambda)=c\lambda^\alpha$ with $1<\alpha<2$, it is a hypothesis on the limit, named
   `StableTwoPointIdentity`, which is not proved here.
4. **Brownian case.** The limit of the rescaled measured maps is the Brownian sphere of
   brownian-map-lean with distances multiplied by $(2\beta)^{1/4}/\sqrt3$ (`scaledSphereLaw`), where the
   paper prints $\sqrt{\beta/3}$. The standard sphere is that of an excursion $\mathbf e$ of the standard
   Brownian motion and of labels with covariance $\min_{[s,t]}\mathbf e$. For
   $\psi(\lambda)=\beta\lambda^2-d\lambda$ the excursion is $\sqrt{2\beta}\,\mathbf e$ and the labels have
   covariance $\frac{\sqrt{2\beta}}3\min_{[s,t]}\mathbf e$, hence the factor. The hypothesis
   `BrownianMap.IsLabelledExcursionLaw B` in the statements only names the law of the standard labelled
   excursion, which exists and is unique (`BrownianMap.existsUnique_isLabelledExcursionLaw`). In the
   stable case, the factor $c^{1/(2\alpha)}$ of the paper is not a Lean statement: the labels are those of the
   excursion itself.
5. **Times of the map distances (Theorem 2.3 and all results on the limits of the maps).** The paper
   lists each vertex of the map once, the distinguished vertex first. These distances then have no
   continuous limit near time $0$ in general, since the distinguished vertex is far from the root of the
   tree. Here the vertices are listed by the positions of the tree in depth-first order, as the labels
   are, hence with repetitions, and the distinguished vertex is not in the list. The distances to it are
   a separate function (`PointedMap.pointDistCode`).
6. **Theorem 6.3.** Each limit law is a joint limit of finite maps (`HasJointMapApproximation`). The densities
   converge for $t>0$, and the clause on zero distances concerns the looptree of the excursion.
7. **Corollary 3.1.** The scale is $r_n=(c\,\Gamma(-\alpha)\,n)^{1/\alpha}$ for a step distribution
   $\nu(k)\sim c\,k^{-1-\alpha}$; the formula (3.2) of the paper is the case $c=\alpha$. The convergence of
   the conditioned bridges, which the paper takes from a cited work, is proved
   (`corollary31_bridges_converge`).

### Propositions, lemmas and other corollaries

1. **Propositions 4.1 and 4.2.** The condition $\delta<1$ is added, since $\psi$ can be negative near $0$. In
   Proposition 4.2 the uniform point is independent of the whole limit, and not only of the excursion.
2. **Lemma 4.3.** The coefficient $a$ of the looptree is positive: for $a=0$ the statement fails for the
   continuous excursion; the case $a=0$ and $\beta=0$ is not stated. The count is an upper bound: at
   most two other times, on both sides together, are identified with a given time, and there may be
   none.
3. **Lemma 4.4.** The endpoints of the interval are defined by corrected formulas (`ballLeft`, `ballRight`),
   which also cover the radii larger than the distance to the root and the case of equality.
4. **Lemma 4.5.** The first three exponents have an additional term $+d$, which cancels the linear term of
   $\psi$. As in Lemma 4.6, the statement concerns the processes built from the Poisson measure, whose
   identification with the spine is not formalized.
5. **Lemma 4.7** is proved for the whole looptree distance, which gives the statement on volumes.
6. **Lemma 4.9** and relation (4.1). In the second case of (4.1) a jump at the first time is required;
   without it, the lemma fails for the Brownian excursion.
7. **Proposition 4.10.** The statement is around almost every time of the normalized excursion, instead of
   the time $0$ of the infinite looptree.
8. **Lemma 4.11.** The bridges on the gaps are built from independent Brownian motions, which gives the
   conditional law of the paper.
9. **Lemma 6.1.** The densities converge for $t>0$. The convergence of the processes is stated on $[0,b]$
   for every $b>0$.

## Proofs and their relation to the paper

The general strategy is that of the paper: the lower bounds on the dimensions come from the volume of
balls around a uniform random point; maps are coded by labelled looptrees and studied through
subsequential limits; and the convergence of Theorem 6.2 separates large and small jumps. The Lean
proofs are not transcriptions of the paper's, and differ in particular in the following points.

- **Theorem 1.1.** The volume estimate is proved directly on the path of the process, without Lemmas 4.3
  to 4.7. The upper bounds come from counting the pieces of small oscillation of the path, instead of
  the Hölder estimates of Section 5.
- **Theorem 1.2.** The same count is used for the coverings of the maps. The estimate on Brownian motion
  needed for the labels, which has the role of Lemma 4.11, has another proof, which does not use
  Lemma 4.12.
- **Theorem 6.2.** The small jumps are treated by comparing the path with exchangeable increments on a
  grid.
- **Theorems 2.3(5) and 6.3, Brownian case.** The bridge and the excursion of a Lévy process without jumps
  are identified with $\sqrt{2\beta}$ times the standard ones, whatever the drift, and the chain distance
  $D^*$ with that of brownian-map-lean (modules `LevyMaps/Proofs/Brownian`).
- **Corollary 3.1.** The supremum of the stable process with drift is shown to increase only by jumps by a
  direct argument on short time windows, since its law is singular to that without drift.

## Verification

These checks were run on 24 December 2026, on one Linux machine, on the Lean sources of commit
`3f80585`. The next commit changes only this section.

- **Build from a fresh clone:** `lake build LevyMaps LevyMapsChallenge LevyMapsSolution`, with the
  dependencies at the commits of `lake-manifest.json`. No error; the only `sorry`s are those of the three
  Challenges.
- **Axioms:** `lake env lean scripts/Axioms.lean`, run after the build in the same clone. The theorems of the
  tables above, and all the other theorems of `LevyMaps/Statements` and `LevyMapsSolution`, depend only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Comparison** with `scripts/local_compare.py`, for Theorems 1.1, 1.2 and 6.2: the compared theorem and
  all the constants that it reaches agree in the Challenge and in the Solution, only the permitted axioms
  are used, and the Solution replays in `leanchecker` and in NanoDa. The script is a local diagnostic,
  without a sandbox. The 22 other results have no compared statement.
- **Statements:** AI reviewers that had not written them compared the three Challenges and the library
  statements of the 22 other results with the paper. They found them faithful, with the differences listed
  above. The statements of the Brownian case of Theorems 2.3 and 6.3, changed since `634b505`, were
  reviewed again.

The official verification of [Palomar](https://github.com/PalomarRegistry), in its full mode, passed on
23 December 2026 on the earlier commit `773e28e`, for Theorems [1.1](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/runs/51334834986),
[1.2](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/runs/51334841188) and
[6.2](https://github.com/igor-kortchemski/levy-looptrees-maps/actions/runs/51334846970). It has not
been run on the later commits.
