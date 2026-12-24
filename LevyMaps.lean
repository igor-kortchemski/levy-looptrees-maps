module

public import LevyMaps.Statements.Theorem11
public import LevyMaps.Statements.Theorem12
public import LevyMaps.Statements.Theorem62
public import LevyMaps.Statements.LooptreeLemmas
public import LevyMaps.Statements.LooptreeEstimates
public import LevyMaps.Statements.JointLimit
public import LevyMaps.Statements.LooptreeGeometry
public import LevyMaps.Statements.SpinePoisson
public import LevyMaps.Statements.BrownianRuin
public import LevyMaps.Statements.Theorem21
public import LevyMaps.Statements.BrownianSphere
public import LevyMaps.Statements.BrownianTwoPoint
public import LevyMaps.Statements.Theorem23
public import LevyMaps.Statements.Theorem63
public import LevyMaps.Statements.Corollary31

/-!
# Random Lévy looptrees and Lévy maps

Formalization of the numbered theorems, propositions, lemmas and corollaries of "Random Lévy looptrees and Lévy maps" by
Igor Kortchemski and Cyril Marzouk (arXiv:2402.04098v3). The statements are in `LevyMaps.Statements`, and their proofs in
`LevyMaps.Proofs`:

* `Theorem11`: Theorem 1.1, the dimensions of Lévy looptrees;
* `Theorem12`: Theorem 1.2, the dimensions of the limits of the maps;
* `Theorem62`: Theorem 6.2, the convergence of looptrees and of their labels;
* `LooptreeLemmas`: Lemmas 4.3, 4.9, 4.11, 5.2, 6.1 and a variant of Proposition 4.10;
* `LooptreeEstimates`: Propositions 4.1 and 5.1 and Corollaries 5.3 and 5.5;
* `JointLimit`: the joint limits of the path, the labels and the distances of the maps, and Propositions 4.2 and 5.6.
* `LooptreeGeometry`: Lemmas 4.4, 4.7 and 4.8, on balls, reflection and the times identified by the looptree;
* `SpinePoisson`: Lemmas 4.5 and 4.6 in the Poisson model of the spine; the identification of this model with the
  spine of the excursion is not formalized;
* `BrownianRuin`: Lemma 4.12, on the first passages of Brownian motion at dyadic scales;
* `Theorem21`: Theorem 2.1, the convergence of labelled bridges and of their looptrees;
* `Theorem23`: Theorem 2.3, the subsequential limits of the maps. The limit is unique in the Brownian case, where it is
  the Brownian sphere with distances multiplied by an explicit factor (`BrownianSphere`, `BrownianTwoPoint`), and in the
  stable case under an explicit hypothesis on the distance between two uniform points;
* `Theorem63`: Theorem 6.3, the convergence of the limits of the maps when the Lévy processes converge, with the uniqueness
  in the same two cases;
* `Corollary31`: Corollary 3.1, the limits of biconditioned Boltzmann maps and of their looptrees, coded by a stable
  bridge with drift.
-/
