module

public import LevyMaps.Proofs.Theorem12.WordCodesLimit
public import LevyMaps.Proofs.Levy.NoNegJump
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Convergence of the codes at uniform times for limits of random words
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval BoundedContinuousFunction

/-- `Q` is the limit in law of the rescaled paths of uniformly arranged random rows of `(j+1)^5` degrees, with
sum one less than their number and whose degrees larger than `1` are at least `j+1`, and the transformation
`Φ` acts on these paths as the change of the first position read. -/
def IsWordLimit (Φ : D 1 ℝ → D 1 ℝ) (Q : Measure (D 1 ℝ)) : Prop :=
  ∃ (ν : ∀ j : ℕ, Measure (Fin ((j + 1) ^ 5) → ℕ))
    (m : ∀ j : ℕ, (Fin ((j + 1) ^ 5) → ℕ) → Equiv.Perm (Fin ((j + 1) ^ 5)) → ℕ),
    (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = (j + 1) ^ 5) ∧
    (∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ j + 1 ≤ x i) ∧
    (∀ j x p, ∑ i, x i + 1 = (j + 1) ^ 5 →
      Φ (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (arrangedWord x p)) =
        wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m j) (x, p))) ∧
    ∀ F : D 1 ℝ →ᵇ ℝ, Tendsto (fun j : ℕ =>
      ∫ ω, F (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (arrangedWord ω.1 ω.2)) ∂arrangedLaw (ν j)) atTop
      (𝓝 (∫ f, F f ∂Q))

private noncomputable def supAbs (f : D 1 ℝ) : ℝ := ⨆ u : I, |f u|

private lemma bddAbove_range_abs (f : D 1 ℝ) :
    BddAbove (Set.range fun u : I => |f u|) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  let t0 : I := ⟨0, by norm_num⟩
  refine ⟨|f t0| + C, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hd : dist (f u) (f t0) ≤ C := hC u t0
  have hdu : |f u - f t0| ≤ C := by
    simpa [Real.dist_eq] using hd
  calc
    |f u| = |(f u - f t0) + f t0| := by ring_nf
    _ ≤ |f u - f t0| + |f t0| := abs_add_le _ _
    _ ≤ C + |f t0| := by linarith
    _ = |f t0| + C := by ring

private lemma abs_supAbs_sub_le_iSup_dist (f g : D 1 ℝ) (lam : TimeChange 1) :
    |supAbs f - supAbs g| ≤ ⨆ t : I, dist (f t) (g (lam t)) := by
  let t0 : I := ⟨0, by norm_num⟩
  let d : ℝ := ⨆ t : I, dist (f t) (g (lam t))
  have hdbdd : BddAbove (Set.range fun t : I => dist (f t) (g (lam t))) :=
    bddAbove_range_dist f g lam
  have hd (t : I) : dist (f t) (g (lam t)) ≤ d := le_ciSup hdbdd t
  have hgbddLam : BddAbove (Set.range fun t : I => |g (lam t)|) := by
    obtain ⟨b, hb⟩ := bddAbove_range_abs g
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb ⟨lam t, rfl⟩
  have hcomp : (⨆ t : I, |g (lam t)|) = ⨆ t : I, |g t| :=
    Equiv.iSup_comp (g := fun t : I => |g t|) lam.toEquiv
  have hup₁ : supAbs f ≤ d + supAbs g := by
    change (⨆ u : I, |f u|) ≤ d + (⨆ t : I, |g t|)
    rw [← hcomp]
    refine csSup_le ⟨_, ⟨t0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    have htri : |f t| - |g (lam t)| ≤ |f t - g (lam t)| :=
      abs_sub_abs_le_abs_sub (f t) (g (lam t))
    have hdabs : |f t - g (lam t)| ≤ d := by
      simpa [Real.dist_eq] using hd t
    have hg_le : |g (lam t)| ≤ ⨆ s : I, |g (lam s)| := le_ciSup hgbddLam t
    linarith
  have hup₂ : supAbs g ≤ d + supAbs f := by
    change (⨆ t : I, |g t|) ≤ d + (⨆ s : I, |f s|)
    rw [← hcomp]
    refine csSup_le ⟨_, ⟨t0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    have htri : |g (lam t)| - |f t| ≤ |g (lam t) - f t| :=
      abs_sub_abs_le_abs_sub (g (lam t)) (f t)
    have hdabs : |g (lam t) - f t| ≤ d := by
      have h := hd t
      have h' : |f t - g (lam t)| ≤ d := by simpa [Real.dist_eq] using h
      simpa [abs_sub_comm] using h'
    have hf_le : |f t| ≤ ⨆ s : I, |f s| := le_ciSup (bddAbove_range_abs f) t
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma lipschitzWith_one_supAbs :
    LipschitzWith 1 supAbs := by
  apply LipschitzWith.mk_one
  intro f g
  rw [dist_eq_j1Dist]
  change |supAbs f - supAbs g| ≤ j1Dist f g
  rw [j1Dist]
  refine le_csInf ⟨_, ⟨OrderIso.refl _, rfl⟩⟩ ?_
  rintro x ⟨lam, rfl⟩
  exact (abs_supAbs_sub_le_iSup_dist f g lam).trans (le_max_right _ _)

private lemma exists_eventual_bound_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → D 1 ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hX : TendstoInDistribution X atTop (fun f : D 1 ℝ => f) μ Q) :
    ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      μ j {ω | ∃ u : I, A < |X j ω u|} ≤ ENNReal.ofReal η := by
  intro η hη
  let s : ℕ → Set (D 1 ℝ) := fun n => {f | (n : ℝ) ≤ supAbs f}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_le measurable_const lipschitzWith_one_supAbs.continuous.measurable
  have hAnti : Antitone s := by
    intro m n hmn f hf
    dsimp [s] at hf ⊢
    exact le_trans (Nat.cast_le.mpr hmn) hf
  have hInter : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨n, hn⟩ := exists_nat_gt (supAbs f)
    have hfn : (n : ℝ) ≤ supAbs f := by
      simpa [s] using Set.mem_iInter.mp hf n
    exact not_le_of_gt hn hfn
  have hlim : Tendsto (fun n => Q (s n)) atTop (𝓝 (Q (⋂ n, s n))) :=
    tendsto_measure_iInter_atTop (μ := Q) (s := s)
      (fun n => (hs_meas n).nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
  have hlim0 : Tendsto (fun n => Q (s n)) atTop (𝓝 0) := by
    simpa [hInter] using hlim
  have hev : ∀ᶠ n in atTop, Q (s n) < ENNReal.ofReal η :=
    hlim0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let F : Set (D 1 ℝ) := {f | (N : ℝ) ≤ supAbs f}
  have hFclosed : IsClosed F :=
    isClosed_le continuous_const lipschitzWith_one_supAbs.continuous
  have hFmeas : MeasurableSet F := hFclosed.measurableSet
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j => ⟨(μ j).map (X j), inferInstance⟩
  let Qpm : ProbabilityMeasure (D 1 ℝ) := ⟨Q, inferInstance⟩
  have hPQ : Tendsto P atTop (𝓝 Qpm) := by
    simpa [P, Qpm, Measure.map_id] using hX.tendsto
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPQ hFclosed
  have hQN : (Qpm : Measure (D 1 ℝ)) F < ENNReal.ofReal η := by
    simpa [Qpm, s, F] using hN N le_rfl
  have hlimsup_lt :
      atTop.limsup (fun j => (P j : Measure (D 1 ℝ)) F) < ENNReal.ofReal η :=
    lt_of_le_of_lt hport hQN
  have hev_bound : ∀ᶠ j in atTop,
      ((P j : Measure (D 1 ℝ)) F < ENNReal.ofReal η) :=
    eventually_lt_of_limsup_lt hlimsup_lt
  refine ⟨(N : ℝ), ?_⟩
  filter_upwards [hev_bound] with j hj
  have hsubset : {ω : Ω j | ∃ u : I, (N : ℝ) < |X j ω u|} ⊆ X j ⁻¹' F := by
    rintro ω ⟨u, hu⟩
    have hle : |X j ω u| ≤ supAbs (X j ω) := le_ciSup (bddAbove_range_abs (X j ω)) u
    exact le_of_lt (lt_of_lt_of_le hu hle)
  calc
    μ j {ω | ∃ u : I, (N : ℝ) < |X j ω u|} ≤ μ j (X j ⁻¹' F) := measure_mono hsubset
    _ = ((μ j).map (X j)) F := by
      rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable j) hFmeas]
    _ = (P j : Measure (D 1 ℝ)) F := rfl
    _ ≤ ENNReal.ofReal η := hj.le

private lemma aemeasurable_of_map_countable_source
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (μ : Measure α) (g : α → β) (h : β → γ) :
    AEMeasurable h (μ.map g) := by
  classical
  have hgmeas : Measurable g := Measurable.of_discrete
  have hsum : μ = Measure.sum (fun a : α => μ {a} • Measure.dirac a) :=
    (Measure.sum_smul_dirac μ).symm
  have hmap : μ.map g = Measure.sum (fun a : α => μ {a} • Measure.dirac (g a)) := by
    calc
      μ.map g = (Measure.sum (fun a : α => μ {a} • Measure.dirac a)).map g := by
        rw [Measure.sum_smul_dirac]
      _ = Measure.sum (fun a : α => (μ {a} • Measure.dirac a).map g) := by
        rw [Measure.map_sum (hgmeas.aemeasurable (μ := Measure.sum _))]
      _ = Measure.sum (fun a : α => μ {a} • Measure.dirac (g a)) := by
        congr 1
        funext a
        rw [Measure.map_smul (μ {a}) hgmeas.aemeasurable, Measure.map_dirac]
  rw [hmap, aemeasurable_sum_measure_iff]
  intro a
  exact (aemeasurable_dirac (a := g a) (f := h)).smul_measure (μ {a})

private lemma tendstoInDistribution_comp_of_ae_continuousAt
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → E} {Q : Measure E} [IsProbabilityMeasure Q]
    {h : E → F}
    (hX : TendstoInDistribution X atTop id μ Q)
    (hhmeas : ∀ n, AEMeasurable h ((μ n).map (X n)))
    (hhcont : ∀ᵐ x ∂Q, ContinuousAt h x) :
    TendstoInDistribution (fun n => h ∘ X n) atTop id μ (Q.map h) := by
  have hXmeas : ∀ n, AEMeasurable (X n) (μ n) := hX.forall_aemeasurable
  have hhcomp : ∀ n, AEMeasurable (h ∘ X n) (μ n) := fun n =>
    (hhmeas n).comp_aemeasurable (hXmeas n)
  have hcompmap : ∀ n, (μ n).map (h ∘ X n) = ((μ n).map (X n)).map h := fun n =>
    ((hhmeas n).map_map_of_aemeasurable (hXmeas n)).symm
  refine ⟨hhcomp, aemeasurable_id, ?_⟩
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨(μ n).map (X n), inferInstance⟩
  let Qp : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  have hX_tend : Tendsto P atTop (𝓝 Qp) := by
    simpa [P, Qp, Measure.map_id] using hX.tendsto
  have hstep := BGW.Probability.tendsto_map_of_ae_continuousAt hX_tend hhmeas hhcont
  simpa [ProbabilityMeasure.map, hcompmap, P, Qp, Measure.map_id] using hstep

private lemma wordPath_rotatedWord_ae_eq_phi
    {Φ : D 1 ℝ → D 1 ℝ} {k : ℕ} {r : ℝ}
    {ν : Measure (Fin ((k + 1) ^ 5) → ℕ)}
    {m : (Fin ((k + 1) ^ 5) → ℕ) → Equiv.Perm (Fin ((k + 1) ^ 5)) → ℕ}
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = (k + 1) ^ 5)
    (hrot : ∀ x p, ∑ i, x i + 1 = (k + 1) ^ 5 →
      Φ (wordPath ((k + 1) ^ 5) r (arrangedWord x p)) =
        wordPath ((k + 1) ^ 5) r (rotatedWord m (x, p))) :
    (fun ω : (Fin ((k + 1) ^ 5) → ℕ) × Equiv.Perm (Fin ((k + 1) ^ 5)) =>
      wordPath ((k + 1) ^ 5) r (rotatedWord m ω))
      =ᵐ[arrangedLaw ν]
    (fun ω => Φ (arrangedPath r ω)) := by
  change ∀ᵐ ω ∂arrangedLaw ν,
    wordPath ((k + 1) ^ 5) r (rotatedWord m ω) = Φ (arrangedPath r ω)
  rw [arrangedLaw, Measure.ae_prod_iff_ae_ae (MeasurableSet.of_discrete)]
  filter_upwards [hsum] with x hx
  exact Filter.Eventually.of_forall fun p => by
    simpa [arrangedPath] using (hrot x p hx).symm

private lemma map_G_prod_eq_map_F
    {Φ : D 1 ℝ → D 1 ℝ} {Q : Measure (D 1 ℝ)} {q : ℕ}
    {Θ : Measure (Fin q → I × I)} [IsProbabilityMeasure Θ] [SFinite Θ]
    (hΦm : AEMeasurable Φ Q)
    (hG : AEMeasurable (fun w : D 1 ℝ × (Fin q → I × I) =>
      (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i)))
      ((Q.map Φ).prod Θ)) :
    (((Q.map Φ).prod Θ).map
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i))))
    = (Q.prod Θ).map
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i))) := by
  let G : D 1 ℝ × (Fin q → I × I) → D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ) :=
    fun w => (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i))
  let F : D 1 ℝ × (Fin q → I × I) → D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ) :=
    fun w => (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i))
  have hprod_eq : (Q.map Φ).prod Θ = (Q.prod Θ).map (Prod.map Φ id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map_of_aemeasurable (μa := Q) (μc := Θ) (f := Φ) (g := id)
        hΦm aemeasurable_id
  have hΦid : AEMeasurable (Prod.map Φ id) (Q.prod Θ) := by
    have hmapfst : Measure.map Prod.fst (Q.prod Θ) = Q := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hΦfst : AEMeasurable (fun w : D 1 ℝ × (Fin q → I × I) => Φ w.1) (Q.prod Θ) := by
      have hg : AEMeasurable Φ (Measure.map Prod.fst (Q.prod Θ)) := by
        rwa [hmapfst]
      exact hg.comp_measurable measurable_fst
    exact hΦfst.prodMk measurable_snd.aemeasurable
  have hG' : AEMeasurable G ((Q.prod Θ).map (Prod.map Φ id)) := by
    rw [← hprod_eq]
    exact hG
  calc
    ((Q.map Φ).prod Θ).map G = ((Q.prod Θ).map (Prod.map Φ id)).map G := by rw [← hprod_eq]
    _ = (Q.prod Θ).map (G ∘ Prod.map Φ id) :=
      AEMeasurable.map_map_of_aemeasurable hG' hΦid
    _ = (Q.prod Θ).map F := rfl

private lemma aemeasurable_F_of_aemeasurable_G
    {Φ : D 1 ℝ → D 1 ℝ} {Q : Measure (D 1 ℝ)} {q : ℕ}
    {Θ : Measure (Fin q → I × I)} [IsProbabilityMeasure Θ] [SFinite Θ]
    (hΦm : AEMeasurable Φ Q)
    (hG : AEMeasurable (fun w : D 1 ℝ × (Fin q → I × I) =>
      (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i)))
      ((Q.map Φ).prod Θ)) :
    AEMeasurable (fun w : D 1 ℝ × (Fin q → I × I) =>
      (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i)))
      (Q.prod Θ) := by
  let G : D 1 ℝ × (Fin q → I × I) → D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ) :=
    fun w => (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i))
  let F : D 1 ℝ × (Fin q → I × I) → D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ) :=
    fun w => (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i))
  have hprod_eq : (Q.map Φ).prod Θ = (Q.prod Θ).map (Prod.map Φ id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map_of_aemeasurable (μa := Q) (μc := Θ) (f := Φ) (g := id)
        hΦm aemeasurable_id
  have hΦid : AEMeasurable (Prod.map Φ id) (Q.prod Θ) := by
    have hmapfst : Measure.map Prod.fst (Q.prod Θ) = Q := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hΦfst : AEMeasurable (fun w : D 1 ℝ × (Fin q → I × I) => Φ w.1) (Q.prod Θ) := by
      have hg : AEMeasurable Φ (Measure.map Prod.fst (Q.prod Θ)) := by
        rwa [hmapfst]
      exact hg.comp_measurable measurable_fst
    exact hΦfst.prodMk measurable_snd.aemeasurable
  have hG' : AEMeasurable G ((Q.prod Θ).map (Prod.map Φ id)) := by
    rw [← hprod_eq]
    exact hG
  have hcomp : AEMeasurable (G ∘ Prod.map Φ id) (Q.prod Θ) :=
    hG'.comp_aemeasurable hΦid
  have hfun : G ∘ Prod.map Φ id = F := by
    funext w
    rfl
  rw [hfun] at hcomp
  exact hcomp

private lemma exists_diagonal_two
    {M₁ M₂ : Type*} [PseudoMetricSpace M₁] [PseudoMetricSpace M₂]
    {P₁ : ℕ → ℕ → M₁} {Q₁ : ℕ → M₁}
    (hP₁ : ∀ n, Tendsto (P₁ n) atTop (𝓝 (Q₁ n)))
    {P₂ : ℕ → ℕ → M₂} {Q₂ : ℕ → M₂}
    (hP₂ : ∀ n, Tendsto (P₂ n) atTop (𝓝 (Q₂ n)))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ j : ℕ → ℕ, (∀ n, n ≤ j n) ∧
      (∀ n, dist (P₁ n (j n)) (Q₁ n) < δ n) ∧
      (∀ n, dist (P₂ n (j n)) (Q₂ n) < δ n) := by
  classical
  have hExists : ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧
      dist (P₁ n j) (Q₁ n) < δ n ∧ dist (P₂ n j) (Q₂ n) < δ n := by
    intro n
    have h1 : ∀ᶠ j in atTop, dist (P₁ n j) (Q₁ n) < δ n :=
      Metric.tendsto_nhds.mp (hP₁ n) (δ n) (hδ n)
    have h2 : ∀ᶠ j in atTop, dist (P₂ n j) (Q₂ n) < δ n :=
      Metric.tendsto_nhds.mp (hP₂ n) (δ n) (hδ n)
    have h3 : ∀ᶠ j in atTop, n ≤ j := eventually_ge_atTop n
    exact (h3.and (h1.and h2)).exists
  choose j hj using hExists
  exact ⟨j, fun n => (hj n).1, fun n => (hj n).2.1, fun n => (hj n).2.2⟩

private lemma tendsto_of_dist_sub_le
    {M : Type*} [PseudoMetricSpace M]
    {A B : ℕ → M} {L : M} (hB : Tendsto B atTop (𝓝 L))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, dist (A n) (B n) ≤ δ n) :
    Tendsto A atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδε_abs : ∀ᶠ n in atTop, dist (δ n) 0 < ε / 2 :=
    Metric.tendsto_nhds.mp hδ (ε / 2) (half_pos hε)
  have hδε : ∀ᶠ n in atTop, δ n < ε / 2 :=
    hδε_abs.mono fun n hn => by
      have hn' : |δ n| < ε / 2 := by simpa [Real.dist_eq] using hn
      exact (le_abs_self _).trans_lt hn'
  have hBε : ∀ᶠ n in atTop, dist (B n) L < ε / 2 :=
    Metric.tendsto_nhds.mp hB (ε / 2) (half_pos hε)
  filter_upwards [hδε, hBε] with n hnδ hnB
  calc
    dist (A n) L ≤ dist (A n) (B n) + dist (B n) L := dist_triangle _ _ _
    _ ≤ δ n + dist (B n) L := by linarith [hclose n]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma tendsto_cubic_succ :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ 3) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact (tendsto_pow_atTop (n := 3) (by norm_num)).comp h1

private lemma tendsto_succ_nat : Tendsto (fun j : ℕ => j + 1) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id

/-- If the laws `Q n` are limits of random words and converge weakly to `Q'`, then the transformed paths
`Φ f` converge in law jointly with independent uniform pairs of times and with their codes at these times. -/
theorem tendstoInDistribution_pathCode_uniform {Φ : D 1 ℝ → D 1 ℝ} {Q : ℕ → Measure (D 1 ℝ)}
    {Q' : Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    (hQ : ∀ n, IsWordLimit Φ (Q n))
    (hconv : TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q')
    (hΦ : ∀ n, ∀ᵐ f ∂Q n, ContinuousAt Φ f) (hΦ' : ∀ᵐ f ∂Q', ContinuousAt Φ f)
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump (Φ f)) (hjump' : ∀ᵐ f ∂Q', NoNegJump (Φ f)) (q : ℕ) :
    TendstoInDistribution
      (fun _ (w : D 1 ℝ × (Fin q → I × I)) =>
        (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i))) atTop
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i)))
      (fun n => (Q n).prod (Measure.pi fun _ => volume)) (Q'.prod (Measure.pi fun _ => volume)) := by
  classical
  choose ν m hrest using hQ
  have hνprob : ∀ n, ∀ j, IsProbabilityMeasure (ν n j) := fun n => (hrest n).1
  have hsum : ∀ n, ∀ j, ∀ᵐ x ∂ν n j, ∑ i, x i + 1 = (j + 1) ^ 5 := fun n => (hrest n).2.1
  have hdeg : ∀ n, ∀ j, ∀ᵐ x ∂ν n j, ∀ i, x i ≤ 1 ∨ j + 1 ≤ x i := fun n => (hrest n).2.2.1
  have hrot : ∀ n, ∀ j x p, ∑ i, x i + 1 = (j + 1) ^ 5 →
      Φ (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (arrangedWord x p)) =
        wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m n j) (x, p)) :=
    fun n => (hrest n).2.2.2.1
  have hpathQ : ∀ n, ∀ F : D 1 ℝ →ᵇ ℝ, Tendsto (fun j : ℕ =>
      ∫ ω, F (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (arrangedWord ω.1 ω.2)) ∂arrangedLaw (ν n j)) atTop
      (𝓝 (∫ f, F f ∂Q n)) := fun n => (hrest n).2.2.2.2
  let instνprob : ∀ n j, IsProbabilityMeasure (ν n j) := hνprob
  let Θ : Measure (Fin q → I × I) := Measure.pi fun _ => (volume : Measure (I × I))
  let H := D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ)
  let G : D 1 ℝ × (Fin q → I × I) → H :=
    fun w => (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i))
  let F : D 1 ℝ × (Fin q → I × I) → H :=
    fun w => (Φ w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode (Φ w.1) b (w.2 i))
  let wordStep : (n j : ℕ) →
      ((Fin ((j + 1) ^ 5) → ℕ) × Equiv.Perm (Fin ((j + 1) ^ 5))) × (Fin q → I × I) → H :=
    fun n j w =>
      (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m n j) w.1), w.2,
        fun (b : Fin 2) (i : Fin q) =>
          wordCode ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m n j) w.1) b (w.2 i))
  let PUnrot : ℕ → ℕ → ProbabilityMeasure (D 1 ℝ) := fun n j =>
    ⟨(arrangedLaw (ν n j)).map (arrangedPath (((j : ℝ) + 1) ^ 3)), inferInstance⟩
  let WPM : ℕ → ℕ → ProbabilityMeasure H := fun n j =>
    ⟨((arrangedLaw (ν n j)).prod Θ).map (wordStep n j), inferInstance⟩
  let QPM : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => ⟨Q n, inferInstance⟩
  let Q'PM : ProbabilityMeasure (D 1 ℝ) := ⟨Q', inferInstance⟩
  let GPM : ℕ → ProbabilityMeasure H := fun n =>
    ⟨(((Q n).map Φ).prod Θ).map G, inferInstance⟩
  let G'PM : ProbabilityMeasure H :=
    ⟨((Q'.map Φ).prod Θ).map G, inferInstance⟩
  let QLawPM : ℕ → ProbabilityMeasure H := fun n =>
    ⟨((Q n).prod Θ).map F, inferInstance⟩
  let QLaw'PM : ProbabilityMeasure H :=
    ⟨(Q'.prod Θ).map F, inferInstance⟩
  have hΦm : ∀ n, AEMeasurable Φ (Q n) := fun n =>
    BGW.Probability.aemeasurable_of_ae_continuousAt (hΦ n)
  have hΦ'm : AEMeasurable Φ Q' :=
    BGW.Probability.aemeasurable_of_ae_continuousAt hΦ'
  have hpath0 : ∀ n, TendstoInDistribution
      (fun j (ω : (Fin ((j + 1) ^ 5) → ℕ) × Equiv.Perm (Fin ((j + 1) ^ 5))) =>
        arrangedPath (((j : ℝ) + 1) ^ 3) ω)
      atTop (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν n j)) (Q n) := by
    intro n
    refine ⟨fun j => AEMeasurable.of_discrete, aemeasurable_id, ?_⟩
    let P0 : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
      ⟨(arrangedLaw (ν n j)).map (arrangedPath (((j : ℝ) + 1) ^ 3)), inferInstance⟩
    let Q0 : ProbabilityMeasure (D 1 ℝ) :=
      ⟨(Q n).map (fun f : D 1 ℝ => f), inferInstance⟩
    change Tendsto P0 atTop (𝓝 Q0)
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := D 1 ℝ) ℝ]
    intro F0
    have hint : ∀ j : ℕ,
        ∫ ω, F0 ω ∂((P0 j : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) =
          ∫ ω, F0 (arrangedPath (((j : ℝ) + 1) ^ 3) ω) ∂arrangedLaw (ν n j) := by
      intro j
      rw [show (P0 j : Measure (D 1 ℝ)) =
        (arrangedLaw (ν n j)).map (arrangedPath (((j : ℝ) + 1) ^ 3)) from rfl]
      exact integral_map (AEMeasurable.of_discrete) F0.continuous.measurable.aestronglyMeasurable
    have hQ0 : (Q0 : Measure (D 1 ℝ)) = Q n := by
      dsimp [Q0]
      simp
    simpa [hint, hQ0, arrangedPath] using hpathQ n F0
  have hpath_rot : ∀ n, TendstoInDistribution
      (fun j (ω : (Fin ((j + 1) ^ 5) → ℕ) × Equiv.Perm (Fin ((j + 1) ^ 5))) =>
        wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m n j) ω))
      atTop (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν n j)) ((Q n).map Φ) := by
    intro n
    have hmeas : ∀ j, AEMeasurable Φ
        ((arrangedLaw (ν n j)).map (arrangedPath (((j : ℝ) + 1) ^ 3))) := by
      intro j
      exact aemeasurable_of_map_countable_source (arrangedLaw (ν n j))
        (arrangedPath (((j : ℝ) + 1) ^ 3)) Φ
    have hcomp := tendstoInDistribution_comp_of_ae_continuousAt
      (hX := hpath0 n) (h := Φ) (hhmeas := hmeas) (hhcont := hΦ n)
    refine hcomp.congr ?_ Filter.EventuallyEq.rfl
    intro j
    exact (wordPath_rotatedWord_ae_eq_phi (r := (((j : ℝ) + 1) ^ 3))
      (hsum := hsum n j) (hrot := hrot n j)).symm
  have hjump_map : ∀ n, ∀ᵐ f ∂((Q n).map Φ), NoNegJump f := by
    intro n
    rw [ae_map_iff (hΦm n) measurableSet_noNegJump]
    exact hjump n
  have hjump_map' : ∀ᵐ f ∂(Q'.map Φ), NoNegJump f := by
    rw [ae_map_iff hΦ'm measurableSet_noNegJump]
    exact hjump'
  have hbdd : ∀ n, ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν n j) {ω | ∃ u : I, A < |arrangedPath (((j : ℝ) + 1) ^ 3) ω u|} ≤
        ENNReal.ofReal η := fun n =>
    exists_eventual_bound_of_tendstoInDistribution (hpath0 n)
  have hword : ∀ n, TendstoInDistribution
      (fun j (w : ((Fin ((j + 1) ^ 5) → ℕ) × Equiv.Perm (Fin ((j + 1) ^ 5))) × (Fin q → I × I)) =>
        (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m n j) w.1), w.2,
          fun (b : Fin 2) (i : Fin q) =>
            wordCode ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (rotatedWord (m n j) w.1) b (w.2 i)))
      atTop
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i)))
      (fun j => (arrangedLaw (ν n j)).prod Θ) (((Q n).map Φ).prod Θ) := by
    intro n
    exact tendstoInDistribution_wordCode
      (N := fun j => (j + 1) ^ 5)
      (r := fun j => ((j : ℝ) + 1) ^ 3)
      (ν := fun j => ν n j)
      (d := fun j => j + 1)
      (m := fun j => m n j)
      (Q := (Q n).map Φ)
      tendsto_cubic_succ (hsum n) (hbdd n) tendsto_succ_nat (hdeg n) (hjump_map n) (hpath_rot n) q
  have hW : ∀ n, Tendsto (WPM n) atTop (𝓝 (QLawPM n)) := by
    intro n
    have h := (hword n).tendsto
    have heq : GPM n = QLawPM n := by
      apply Subtype.ext
      exact map_G_prod_eq_map_F (Θ := Θ) (hΦm := hΦm n) (hG := (hword n).aemeasurable_limit)
    have h' : Tendsto (WPM n) atTop (𝓝 (GPM n)) := by
      simpa only [WPM, GPM, G, Θ] using h
    rw [heq] at h'
    exact h'
  have hPUnrot : ∀ n, Tendsto (PUnrot n) atTop (𝓝 (QPM n)) := by
    intro n
    have h := (hpath0 n).tendsto
    simpa [PUnrot, QPM, Measure.map_id] using h
  have hQ_tend : Tendsto QPM atTop (𝓝 Q'PM) := by
    simpa [QPM, Q'PM, Measure.map_id] using hconv.tendsto
  let e₁ : ProbabilityMeasure (D 1 ℝ) ≃ₜ LevyProkhorov (ProbabilityMeasure (D 1 ℝ)) :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := D 1 ℝ)
  let eH : ProbabilityMeasure H ≃ₜ LevyProkhorov (ProbabilityMeasure H) :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := H)
  let P₁ : ℕ → ℕ → LevyProkhorov (ProbabilityMeasure (D 1 ℝ)) := fun n j => e₁ (PUnrot n j)
  let Q₁ : ℕ → LevyProkhorov (ProbabilityMeasure (D 1 ℝ)) := fun n => e₁ (QPM n)
  let P₂ : ℕ → ℕ → LevyProkhorov (ProbabilityMeasure H) := fun n j => eH (WPM n j)
  let Q₂ : ℕ → LevyProkhorov (ProbabilityMeasure H) := fun n => eH (QLawPM n)
  have hP₁ : ∀ n, Tendsto (P₁ n) atTop (𝓝 (Q₁ n)) := fun n =>
    (e₁.continuous.tendsto (QPM n)).comp (hPUnrot n)
  have hP₂ : ∀ n, Tendsto (P₂ n) atTop (𝓝 (Q₂ n)) := fun n =>
    (eH.continuous.tendsto (QLawPM n)).comp (hW n)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  obtain ⟨j, hj_ge, hj₁, hj₂⟩ := exists_diagonal_two hP₁ hP₂ δ hδpos
  let Ndiag : ℕ → ℕ := fun n => (j n + 1) ^ 5
  let rdiag : ℕ → ℝ := fun n => ((j n : ℝ) + 1) ^ 3
  let ddiag : ℕ → ℕ := fun n => j n + 1
  let νdiag : ∀ n, Measure (Fin (Ndiag n) → ℕ) := fun n => ν n (j n)
  let mdiag : ∀ n, (Fin (Ndiag n) → ℕ) → Equiv.Perm (Fin (Ndiag n)) → ℕ :=
    fun n => m n (j n)
  let instνdiag : ∀ n, IsProbabilityMeasure (νdiag n) := fun n => hνprob n (j n)
  have hδtend : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hQ₁_tend : Tendsto Q₁ atTop (𝓝 (e₁ Q'PM)) :=
    (e₁.continuous.tendsto Q'PM).comp hQ_tend
  have hP₁_diag : Tendsto (fun n => P₁ n (j n)) atTop (𝓝 (e₁ Q'PM)) :=
    tendsto_of_dist_sub_le hQ₁_tend hδtend (fun n => (hj₁ n).le)
  have hPUnrot_diag : Tendsto (fun n => PUnrot n (j n)) atTop (𝓝 Q'PM) := by
    have h := (e₁.symm.continuous.tendsto (e₁ Q'PM)).comp hP₁_diag
    simpa [P₁, Function.comp_def, e₁.symm_apply_apply] using h
  have hpath0_diag : TendstoInDistribution
      (fun n (ω : (Fin (Ndiag n) → ℕ) × Equiv.Perm (Fin (Ndiag n))) =>
        arrangedPath (rdiag n) ω)
      atTop (fun f : D 1 ℝ => f) (fun n => arrangedLaw (νdiag n)) Q' := by
    refine ⟨fun n => AEMeasurable.of_discrete, aemeasurable_id, ?_⟩
    simpa [PUnrot, Q'PM, Ndiag, rdiag, νdiag, Measure.map_id] using hPUnrot_diag
  have hpath_rot_diag : TendstoInDistribution
      (fun n (ω : (Fin (Ndiag n) → ℕ) × Equiv.Perm (Fin (Ndiag n))) =>
        wordPath (Ndiag n) (rdiag n) (rotatedWord (mdiag n) ω))
      atTop (fun f : D 1 ℝ => f) (fun n => arrangedLaw (νdiag n)) (Q'.map Φ) := by
    have hmeas : ∀ n, AEMeasurable Φ
        ((arrangedLaw (νdiag n)).map (arrangedPath (rdiag n))) := by
      intro n
      exact aemeasurable_of_map_countable_source (arrangedLaw (νdiag n))
        (arrangedPath (rdiag n)) Φ
    have hcomp := tendstoInDistribution_comp_of_ae_continuousAt
      (hX := hpath0_diag) (h := Φ) (hhmeas := hmeas) (hhcont := hΦ')
    refine hcomp.congr ?_ Filter.EventuallyEq.rfl
    intro n
    exact (wordPath_rotatedWord_ae_eq_phi (r := rdiag n)
      (hsum := hsum n (j n)) (hrot := hrot n (j n))).symm
  have hrdiag : Tendsto rdiag atTop atTop := by
    have hj_tend : Tendsto j atTop atTop := tendsto_atTop_mono hj_ge tendsto_id
    have hjr : Tendsto (fun n : ℕ => (j n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hj_tend)
    exact (tendsto_pow_atTop (n := 3) (by norm_num)).comp hjr
  have hddiag : Tendsto ddiag atTop atTop :=
    tendsto_atTop_mono (fun n => by
      dsimp [ddiag]
      exact le_trans (hj_ge n) (Nat.le_succ (j n))) tendsto_id
  have hbdd_diag : ∀ η > 0, ∃ A : ℝ, ∀ᶠ n in atTop,
      arrangedLaw (νdiag n) {ω | ∃ u : I, A < |arrangedPath (rdiag n) ω u|} ≤ ENNReal.ofReal η :=
    exists_eventual_bound_of_tendstoInDistribution hpath0_diag
  have hword_diag : TendstoInDistribution
      (fun n (w : ((Fin (Ndiag n) → ℕ) × Equiv.Perm (Fin (Ndiag n))) × (Fin q → I × I)) =>
        (wordPath (Ndiag n) (rdiag n) (rotatedWord (mdiag n) w.1), w.2,
          fun (b : Fin 2) (i : Fin q) =>
            wordCode (Ndiag n) (rdiag n) (rotatedWord (mdiag n) w.1) b (w.2 i)))
      atTop
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i)))
      (fun n => (arrangedLaw (νdiag n)).prod Θ) ((Q'.map Φ).prod Θ) := by
    exact tendstoInDistribution_wordCode
      (N := Ndiag) (r := rdiag) (ν := νdiag) (d := ddiag) (m := mdiag)
      (Q := Q'.map Φ)
      hrdiag (fun n => hsum n (j n)) hbdd_diag hddiag (fun n => hdeg n (j n))
      hjump_map' hpath_rot_diag q
  have hW_diag : Tendsto (fun n => WPM n (j n)) atTop (𝓝 QLaw'PM) := by
    have h := hword_diag.tendsto
    have heq : G'PM = QLaw'PM := by
      apply Subtype.ext
      exact map_G_prod_eq_map_F (Θ := Θ) (hΦm := hΦ'm) (hG := hword_diag.aemeasurable_limit)
    have h' : Tendsto (fun n => WPM n (j n)) atTop (𝓝 G'PM) := by
      simpa only [WPM, G'PM, G, Θ, Ndiag, rdiag, mdiag, νdiag, wordStep] using h
    rw [heq] at h'
    exact h'
  have hW_diag_P2 : Tendsto (fun n => P₂ n (j n)) atTop (𝓝 (eH QLaw'PM)) :=
    (eH.continuous.tendsto QLaw'PM).comp hW_diag
  have hclose₂ : ∀ n, dist (Q₂ n) (P₂ n (j n)) ≤ δ n := fun n => by
    rw [dist_comm]
    exact (hj₂ n).le
  have hQ₂_tend : Tendsto Q₂ atTop (𝓝 (eH QLaw'PM)) :=
    tendsto_of_dist_sub_le hW_diag_P2 hδtend hclose₂
  have hQLaw_tend : Tendsto QLawPM atTop (𝓝 QLaw'PM) := by
    have h := (eH.symm.continuous.tendsto (eH QLaw'PM)).comp hQ₂_tend
    simpa [Q₂, Function.comp_def, eH.symm_apply_apply] using h
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact aemeasurable_F_of_aemeasurable_G (Θ := Θ) (hΦm := hΦm n)
      (hG := (hword n).aemeasurable_limit)
  · exact aemeasurable_F_of_aemeasurable_G (Θ := Θ) (hΦm := hΦ'm)
      (hG := hword_diag.aemeasurable_limit)
  · exact hQLaw_tend

end LevyMaps
