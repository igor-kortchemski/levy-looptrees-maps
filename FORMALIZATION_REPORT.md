# Formalization report

Lean 4 formalization of the main theorems of *Random Lévy looptrees and Lévy maps* by Igor Kortchemski
and Cyril Marzouk. Notation is that of the paper.

## Scope and versions

- **Paper formalized:** arXiv:2402.04098v3. The published version, Ann. Appl. Probab. 35 (2025), no. 6,
  3973–4029, doi:10.1214/25-AAP2212, has the same numbering.
- **In scope:** Theorems 1.1, 1.2 and 6.2, proved without assuming any result cited by the paper.
- **Not formalized here:** the other 22 numbered theorems, propositions, lemmas and corollaries, and
  the remarks. Some of them have parts or variants among the library's lemmas, which are not presented
  as those results.
- **Lean:** toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, random-trees-lean `v1.1.2`.

## Result correspondence

Each theorem appears twice: in the library, on its Skorokhod and Gromov–Hausdorff–Prokhorov spaces, and
with Mathlib only, in a Challenge that repeats all its definitions: this second form is the *compared
statement*, which can be read without the library. The Solution of the same name deduces it from the
first. The folders `entries/1.1`, `entries/1.2` and `entries/6.2` hold the metadata of one entry for each
theorem in [Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations.

| Paper | Library | Compared statement | Entry |
| --- | --- | --- | --- |
| Theorem 1.1 | `LevyMaps.looptree_dimensions` | `LevyMaps.Challenge.looptree_dimensions` in `LevyMapsChallenge/Theorem11.lean` | 1.1 |
| Theorem 1.2 | `LevyMaps.levyMap_dimensions` and `LevyMaps.exists_subseq_tendsto_rescaledMapLaw` | `LevyMaps.Challenge12.levyMap_dimensions` in `LevyMapsChallenge/Theorem12.lean` | 1.2 |
| Theorem 6.2 | `LevyMaps.labelledLooptrees_converge` and `LevyMaps.labelledLooptree_spec` | `LevyMaps.Challenge62.labelledLooptrees_converge` in `LevyMapsChallenge/Theorem62.lean` | 6.2 |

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

## Verification

These checks were run on 23 December 2026, on one Linux machine. They cover the Lean sources of commit
`f1547e2`; the commits after it change only documentation.

- **Build from a fresh clone** of commit `d84d434`: `lake build LevyMaps LevyMapsChallenge LevyMapsSolution`,
  with the dependencies at the commits of `lake-manifest.json`. No error; the only `sorry`s are those of
  the three Challenges. Commit `f1547e2` then added one Mathlib import to `LevyMapsSolution/Theorem11.lean`,
  so that a repeated definition uses the same instance as in the Challenge; that file was rebuilt.
- **Axioms:** the three compared theorems and the library theorems of the table above depend only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Comparison** with `scripts/local_compare.py`: the compared theorem and all the constants that it
  reaches agree in the Challenge and in the Solution, only the permitted axioms are used, and the
  Solution replays in `leanchecker` and in NanoDa. It passed for Theorem 1.1 at commit `f1547e2`, and
  for Theorems 1.2 and 6.2 at commit `d84d434`, whose sources for these two theorems are the same.
- **Statements:** an AI reviewer that had not written them compared the three Challenges with the paper
  and found them faithful, with the differences listed above.

The comparison script is a local diagnostic, without a sandbox. The official verification of Palomar has
not been run.
