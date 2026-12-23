module

public import LevyMaps.Proofs.Levy.Markov
public import BGW.Skorokhod.ReverseIncrements
public import LevyMaps.Proofs.Levy.Laplace
public import BGW.StableTrees.SupremumFactorizationReversal
public import BGW.Skorokhod.MeasurableExtrema
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Time reversal of the Lévy process -/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

omit [IsProbabilityMeasure P] in
private lemma reversal_map_increment_eq (hX : IsLevyProcess T X P) {a b : ℝ≥0}
    (hab : a ≤ b) :
    P.map (fun ω => DLoc.eval b (X ω) - DLoc.eval a (X ω)) =
      P.map (fun ω => DLoc.eval (b - a) (X ω)) := by
  simpa only [add_tsub_cancel_of_le hab] using (hX.stationary a (b - a)).map_eq

private lemma reversal_leftLim_restrict (f : DLoc) (U : ℝ≥0)
    (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    Function.leftLim (DLoc.restrict U f) t =
      Function.leftLim f.1 ⟨t, t.2.1⟩ := by
  by_cases htbot : IsBot t
  · have ht0 : (t : ℝ) = 0 := by
      apply le_antisymm _ t.2.1
      exact_mod_cast htbot ⟨0, le_rfl, U.2⟩
    have htNN : (⟨t, t.2.1⟩ : ℝ≥0) = 0 := Subtype.ext ht0
    rw [leftLim_eq_of_isBot htbot]
    change f.1 ⟨t, t.2.1⟩ = Function.leftLim f.1 ⟨t, t.2.1⟩
    rw [htNN]
    exact (leftLim_eq_of_isBot (f := f.1) (a := 0) (fun u => u.2)).symm
  · have hex : ∃ u, u < t := by
      by_contra h
      push Not at h
      exact htbot h
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt hex
    apply leftLim_eq_of_tendsto
    let inc : Set.Icc (0 : ℝ) (U : ℝ) → ℝ≥0 := fun u => ⟨u, u.2.1⟩
    have hinc : Continuous inc :=
      Continuous.subtype_mk continuous_subtype_val fun u => u.2.1
    have hmem : ∀ᶠ u in 𝓝[<] t, inc u ∈ Set.Iio (inc t) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hu
    exact (f.2.tendsto_nhdsLT_leftLim (inc t)).comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds hinc.continuousAt, hmem⟩)

/-- A Lévy process is almost surely continuous at each fixed time on each restricted path. -/
private lemma reversal_ae_leftLim_eq (hX : IsLevyProcess T X P) (U : ℝ≥0)
    (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    ∀ᵐ ω ∂P, Function.leftLim (DLoc.restrict U (X ω)) t = DLoc.restrict U (X ω) t := by
  by_cases ht0 : (t : ℝ) = 0
  · have htbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      simpa [ht0] using u.property.1
    exact Eventually.of_forall fun ω => leftLim_eq_of_isBot htbot
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    let d : ℕ → ℝ := fun n => (t : ℝ) / (n + 1)
    have hdpos (n : ℕ) : 0 < d n := by
      dsimp [d]
      positivity
    let r : ℕ → Set.Icc (0 : ℝ) (U : ℝ) := fun n =>
      ⟨(t : ℝ) - d n, by
        constructor
        · have hden : 1 ≤ (n + 1 : ℝ) := by norm_cast; omega
          have hdle : d n ≤ (t : ℝ) := by
            dsimp [d]
            exact div_le_self t.property.1 hden
          linarith
        · exact (sub_le_self _ (hdpos n).le).trans t.property.2⟩
    let dNN : ℕ → ℝ≥0 := fun n => ⟨d n, (hdpos n).le⟩
    let rNN : ℕ → ℝ≥0 := fun n => ⟨r n, (r n).2.1⟩
    let tNN : ℝ≥0 := ⟨t, t.2.1⟩
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa [d, div_eq_mul_inv, mul_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    have hdNN : Tendsto dNN atTop (𝓝 0) := tendsto_subtype_rng.mpr hd
    have hdNNpos (n : ℕ) : 0 < dNN n := hdpos n
    have hrd (n : ℕ) : rNN n + dNN n = tNN := by
      apply Subtype.ext
      change (t : ℝ) - d n + d n = (t : ℝ)
      ring
    have hrlt (n : ℕ) : r n < t := by
      apply Subtype.coe_lt_coe.mpr
      exact sub_lt_self _ (hdpos n)
    have hrval : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have h := (tendsto_const_nhds (x := (t : ℝ)) (f := atTop (α := ℕ))).sub hd
      simpa [r] using h
    have hrWithin : Tendsto r atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr hrval, Eventually.of_forall hrlt⟩
    let Z : ℕ → Ω → ℝ := fun n ω => DLoc.eval (dNN n) (X ω)
    have hZmeas (n : ℕ) : Measurable (Z n) := (DLoc.measurable_eval _).comp hX.measurable
    have hZae : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
      filter_upwards [hX.start] with ω hω
      have hdWithin : Tendsto dNN atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hdNN, Eventually.of_forall hdNNpos⟩
      have hlim := ((X ω).2.isRightContinuous 0).tendsto.comp hdWithin
      change Tendsto (fun n => DLoc.eval (dNN n) (X ω)) atTop
        (𝓝 (DLoc.eval 0 (X ω))) at hlim
      simpa only [Z, hω] using hlim
    have hZzero : TendstoInMeasure P Z atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hZmeas n).aestronglyMeasurable) hZae
    let Y : ℕ → Ω → ℝ := fun n ω =>
      DLoc.eval tNN (X ω) - DLoc.eval (rNN n) (X ω)
    have hYmeas (n : ℕ) : Measurable (Y n) :=
      ((DLoc.measurable_eval _).comp hX.measurable).sub
        ((DLoc.measurable_eval _).comp hX.measurable)
    have hYmap (n : ℕ) : P.map (Y n) = P.map (Z n) := by
      simpa only [Y, Z, hrd n] using (hX.stationary (rNN n) (dNN n)).map_eq
    have hYzero : TendstoInMeasure P Y atTop (fun _ => 0) := by
      intro ε hε
      have hA : MeasurableSet {x : ℝ | ε ≤ edist x 0} :=
        measurableSet_Ici.preimage (measurable_id.edist measurable_const)
      have hEq (n : ℕ) : P {ω | ε ≤ edist (Y n ω) 0} = P {ω | ε ≤ edist (Z n ω) 0} := by
        calc
          P {ω | ε ≤ edist (Y n ω) 0} = (P.map (Y n)) {x | ε ≤ edist x 0} := by
            rw [Measure.map_apply (hYmeas n) hA]
            rfl
          _ = (P.map (Z n)) {x | ε ≤ edist x 0} := by rw [hYmap n]
          _ = P {ω | ε ≤ edist (Z n ω) 0} := by
            rw [Measure.map_apply (hZmeas n) hA]
            rfl
      exact (hZzero ε hε).congr' (Eventually.of_forall fun n => (hEq n).symm)
    have hYlim : TendstoInMeasure P Y atTop (fun ω =>
        DLoc.eval tNN (X ω) - Function.leftLim (DLoc.restrict U (X ω)) t) := by
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hYmeas n).aestronglyMeasurable)
      exact Eventually.of_forall fun ω => tendsto_const_nhds.sub
        (((isCadlag (DLoc.restrict U (X ω))).tendsto_nhdsLT_leftLim t).comp hrWithin)
    have hjump : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun ω =>
        DLoc.eval tNN (X ω) - Function.leftLim (DLoc.restrict U (X ω)) t :=
      tendstoInMeasure_ae_unique hYzero hYlim
    filter_upwards [hjump] with ω hω
    change Function.leftLim (DLoc.restrict U (X ω)) t = DLoc.eval tNN (X ω)
    linarith

private noncomputable def reversalCumulative {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin i.val, x ⟨j.val, by omega⟩

private lemma reversal_sum_range_sub_seq (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (g (j + 1) - g j)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma reversal_eval_eq_cumulative {U : ℝ≥0} {n : ℕ}
    (v : Fin (n + 1) → Set.Icc (0 : ℝ) (U : ℝ)) (f : D (U : ℝ) ℝ)
    (i : Fin (n + 1)) :
    f (v i) = f (v 0) +
      reversalCumulative (fun j => f (v j.succ) - f (v j.castSucc)) i := by
  have hin : i.val ≤ n := by omega
  let g : ℕ → ℝ := fun j => f (v ⟨min j n, by omega⟩)
  let d : Fin n → ℝ := fun j => f (v j.succ) - f (v j.castSucc)
  have hsum : (∑ j ∈ Finset.range i.val, (g (j + 1) - g j)) =
      reversalCumulative d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp [reversalCumulative, d]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j.val < n := by omega
    have hj1n : j.val + 1 ≤ n := by omega
    simp only [g, min_eq_left hjn.le, min_eq_left hj1n]
  have htel := reversal_sum_range_sub_seq g i.val
  have hg_i : g i.val = f (v i) := by
    change f (v ⟨min i.val n, by omega⟩) = f (v i)
    apply congrArg (fun j : Fin (n + 1) => f (v j))
    exact Fin.ext (min_eq_left hin)
  have hg_0 : g 0 = f (v 0) := by
    change f (v ⟨min 0 n, by omega⟩) = f (v 0)
    apply congrArg (fun j : Fin (n + 1) => f (v j))
    exact Fin.ext (min_eq_left (Nat.zero_le n))
  rw [hsum] at htel
  rw [hg_i, hg_0] at htel
  linarith

private lemma reversal_map_eval_finset_eq {U : ℝ≥0}
    {Q R : ProbabilityMeasure (D (U : ℝ) ℝ)}
    (hQ0 : ∀ᵐ f ∂(Q : Measure (D (U : ℝ) ℝ)),
      f ⟨0, le_rfl, U.2⟩ = 0)
    (hR0 : ∀ᵐ f ∂(R : Measure (D (U : ℝ) ℝ)),
      f ⟨0, le_rfl, U.2⟩ = 0)
    (stepLaw : {n : ℕ} → (Fin (n + 1) → Set.Icc (0 : ℝ) (U : ℝ)) →
      Fin n → Measure ℝ)
    (hQ : ∀ (n : ℕ) (v : Fin (n + 1) → Set.Icc (0 : ℝ) (U : ℝ)), StrictMono v →
      Measure.map (fun f : D (U : ℝ) ℝ => fun i : Fin n =>
        f (v i.succ) - f (v i.castSucc)) (Q : Measure (D (U : ℝ) ℝ)) =
        Measure.pi (stepLaw v))
    (hR : ∀ (n : ℕ) (v : Fin (n + 1) → Set.Icc (0 : ℝ) (U : ℝ)), StrictMono v →
      Measure.map (fun f : D (U : ℝ) ℝ => fun i : Fin n =>
        f (v i.succ) - f (v i.castSucc)) (R : Measure (D (U : ℝ) ℝ)) =
        Measure.pi (stepLaw v))
    (s : Finset (Set.Icc (0 : ℝ) (U : ℝ))) :
    Measure.map (fun f : D (U : ℝ) ℝ => fun q : s => f q) (Q : Measure _) =
      Measure.map (fun f : D (U : ℝ) ℝ => fun q : s => f q) (R : Measure _) := by
  classical
  let z : Set.Icc (0 : ℝ) (U : ℝ) := ⟨0, le_rfl, U.2⟩
  let r := insert z s
  have hrpos : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  let n := r.card - 1
  have hn : n + 1 = r.card := by dsimp [n]; omega
  let e : Fin (n + 1) ≃o r := (Fin.castOrderIso hn).trans (r.orderIsoOfFin rfl)
  let v : Fin (n + 1) → Set.Icc (0 : ℝ) (U : ℝ) := fun i => (e i).val
  let zr : r := ⟨z, Finset.mem_insert_self _ _⟩
  have hmin : e 0 ≤ zr := by
    have hle := e.monotone (Fin.zero_le (e.symm zr))
    simpa using hle
  have hv0 : v 0 = z := by
    apply Subtype.ext
    apply le_antisymm
    · change ((e 0).val : ℝ) ≤ (z : ℝ)
      exact_mod_cast hmin
    · exact (e 0).val.property.1
  have hv : StrictMono v := by
    intro i j hij
    change e i < e j
    exact e.strictMono hij
  let inc : D (U : ℝ) ℝ → (Fin n → ℝ) := fun f i =>
    f (v i.succ) - f (v i.castSucc)
  let μ : Fin n → Measure ℝ := stepLaw v
  let evalR : D (U : ℝ) ℝ → (r → ℝ) := fun f q => f q.val
  let recon : (Fin n → ℝ) → (r → ℝ) := fun x q => reversalCumulative x (e.symm q)
  have hinc : Measurable inc := Measurable.of_eval fun i =>
    (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
  have hev : Measurable evalR := Measurable.of_eval fun q => measurable_eval q.val
  have hrec : Measurable recon := Measurable.of_eval fun q => by
    dsimp [recon, reversalCumulative]
    fun_prop
  have hsourceQ : Measure.map inc (Q : Measure _) = Measure.pi μ := hQ n v hv
  have hsourceR : Measure.map inc (R : Measure _) = Measure.pi μ := hR n v hv
  have hEval (S : ProbabilityMeasure (D (U : ℝ) ℝ))
      (hstart : ∀ᵐ f : D (U : ℝ) ℝ ∂(S : Measure (D (U : ℝ) ℝ)), f z = 0)
      (hsource : Measure.map inc (S : Measure (D (U : ℝ) ℝ)) = Measure.pi μ) :
      Measure.map evalR (S : Measure (D (U : ℝ) ℝ)) = Measure.map recon (Measure.pi μ) := by
    have hae : evalR =ᵐ[(S : Measure (D (U : ℝ) ℝ))] recon ∘ inc := by
      filter_upwards [hstart] with f hf
      funext q
      have htime : v (e.symm q) = q.val := by
        change (e (e.symm q)).val = q.val
        rw [e.apply_symm_apply]
      have heval := reversal_eval_eq_cumulative v f (e.symm q)
      have hzero : f (v 0) = 0 := by rw [hv0]; exact hf
      rw [htime, hzero, zero_add] at heval
      simpa [evalR, recon, inc] using heval
    calc
      Measure.map evalR (S : Measure (D (U : ℝ) ℝ)) =
          Measure.map (recon ∘ inc) (S : Measure (D (U : ℝ) ℝ)) :=
        Measure.map_congr hae
      _ = Measure.map recon (Measure.map inc (S : Measure (D (U : ℝ) ℝ))) :=
        (Measure.map_map hrec hinc).symm
      _ = Measure.map recon (Measure.pi μ) := by rw [hsource]
  have hEvalQR : Measure.map evalR (Q : Measure _) = Measure.map evalR (R : Measure _) :=
    (hEval Q (by simpa [z] using hQ0) hsourceQ).trans
      (hEval R (by simpa [z] using hR0) hsourceR).symm
  let proj : (r → ℝ) → (s → ℝ) := fun g q =>
    g ⟨q.val, Finset.mem_insert_of_mem q.property⟩
  let evalS : D (U : ℝ) ℝ → (s → ℝ) := fun f q => f q.val
  have hproj : Measurable proj := Measurable.of_eval fun q =>
    measurable_pi_apply (⟨q.val, Finset.mem_insert_of_mem q.property⟩ : r)
  change Measure.map evalS (Q : Measure _) = Measure.map evalS (R : Measure _)
  rw [show evalS = proj ∘ evalR by funext f q; rfl,
    ← Measure.map_map hproj hev, ← Measure.map_map hproj hev, hEvalQR]

/-- The path `u ↦ X_s - X_{(s-u)-}` has the law of `X` on `[0, s]`. -/
theorem IsLevyProcess.map_reverseIncrements (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {s : ℝ≥0} (hs : 0 < s) :
    P.map (fun ω => reverseIncrements s.2 (DLoc.restrict s (X ω))) =
      P.map fun ω => DLoc.restrict s (X ω) := by
  classical
  have _hT := hT
  have _hs := hs
  let res : Ω → D (s : ℝ) ℝ := fun ω => DLoc.restrict s (X ω)
  have hres : Measurable res := (DLoc.measurable_restrict s).comp hX.measurable
  let Q : ProbabilityMeasure (D (s : ℝ) ℝ) := ⟨P.map res, inferInstance⟩
  let R : ProbabilityMeasure (D (s : ℝ) ℝ) := Q.map (reverseIncrements s.2)
  let z : Set.Icc (0 : ℝ) (s : ℝ) := ⟨0, le_rfl, s.2⟩
  have hQ0 : ∀ᵐ f ∂(Q : Measure (D (s : ℝ) ℝ)), f z = 0 := by
    have hm : MeasurableSet {f : D (s : ℝ) ℝ | f z = 0} :=
      measurableSet_eq_fun (measurable_eval z) measurable_const
    change ∀ᵐ f ∂(P.map res), f z = 0
    rw [ae_map_iff hres.aemeasurable hm]
    filter_upwards [hX.start] with ω hω
    exact hω
  have hQcont (t : Set.Icc (0 : ℝ) (s : ℝ)) :
      ∀ᵐ f : D (s : ℝ) ℝ ∂(Q : Measure (D (s : ℝ) ℝ)),
        Function.leftLim f t = f t := by
    have hm : MeasurableSet {f : D (s : ℝ) ℝ | Function.leftLim f t = f t} :=
      measurableSet_eq_fun (measurable_leftLim_eval t) (measurable_eval t)
    change ∀ᵐ f : D (s : ℝ) ℝ ∂(P.map res), Function.leftLim f t = f t
    rw [ae_map_iff hres.aemeasurable hm]
    exact reversal_ae_leftLim_eq hX s t
  have hR0 : ∀ᵐ f ∂(R : Measure (D (s : ℝ) ℝ)), f z = 0 := by
    have hm : MeasurableSet {f : D (s : ℝ) ℝ | f z = 0} :=
      measurableSet_eq_fun (measurable_eval z) measurable_const
    change ∀ᵐ f : D (s : ℝ) ℝ ∂(Measure.map (reverseIncrements s.2)
      (Q : Measure (D (s : ℝ) ℝ))), f z = 0
    apply (ae_map_iff (measurable_reverseIncrements s.2).aemeasurable hm).2
    let top : Set.Icc (0 : ℝ) (s : ℝ) := ⟨s, s.2, le_rfl⟩
    filter_upwards [hQcont top] with f hf
    change Function.leftLim f top = f top at hf
    let u : Set.Icc (0 : ℝ) (s : ℝ) := ⟨(s : ℝ) - (z : ℝ), by
      linarith [z.property.2], sub_le_self _ z.property.1⟩
    have hu : u = top := by
      apply Subtype.ext
      simp [u, z, top]
    change f top - Function.leftLim f u = 0
    rw [hu, hf, sub_self]
  let stepLaw : {n : ℕ} → (Fin (n + 1) → Set.Icc (0 : ℝ) (s : ℝ)) →
      Fin n → Measure ℝ := fun v i =>
    P.map (fun ω => DLoc.eval ⟨v i.succ, (v i.succ).2.1⟩ (X ω) -
      DLoc.eval ⟨v i.castSucc, (v i.castSucc).2.1⟩ (X ω))
  have hQinc : ∀ (n : ℕ) (v : Fin (n + 1) → Set.Icc (0 : ℝ) (s : ℝ)), StrictMono v →
      Measure.map (fun f : D (s : ℝ) ℝ => fun i : Fin n =>
        f (v i.succ) - f (v i.castSucc)) (Q : Measure (D (s : ℝ) ℝ)) =
        Measure.pi (stepLaw v) := by
    intro n v hv
    let τ : Fin (n + 1) → ℝ≥0 := fun i => ⟨v i, (v i).2.1⟩
    let inc : D (s : ℝ) ℝ → (Fin n → ℝ) := fun f i =>
      f (v i.succ) - f (v i.castSucc)
    have hinc : Measurable inc := Measurable.of_eval fun i =>
      (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
    have hmeas (i : Fin n) : AEMeasurable
        (fun ω => DLoc.eval (τ i.succ) (X ω) - DLoc.eval (τ i.castSucc) (X ω)) P :=
      (((DLoc.measurable_eval _).comp hX.measurable).sub
        ((DLoc.measurable_eval _).comp hX.measurable)).aemeasurable
    change Measure.map inc (P.map res) = Measure.pi (stepLaw v)
    rw [Measure.map_map hinc hres]
    have hcomp : inc ∘ res = fun ω i =>
        DLoc.eval (τ i.succ) (X ω) - DLoc.eval (τ i.castSucc) (X ω) := by
      funext ω i
      rfl
    rw [hcomp, (hX.indep n τ hv.monotone).map_fun_eq_pi_map hmeas]
  have hRinc : ∀ (n : ℕ) (t : Fin (n + 1) → Set.Icc (0 : ℝ) (s : ℝ)), StrictMono t →
      Measure.map (fun f : D (s : ℝ) ℝ => fun i : Fin n =>
        f (t i.succ) - f (t i.castSucc)) (R : Measure (D (s : ℝ) ℝ)) =
        Measure.pi (stepLaw t) := by
    intro n t ht
    let v : Fin (n + 1) → Set.Icc (0 : ℝ) (s : ℝ) := fun j =>
      ⟨(s : ℝ) - (t j.rev : ℝ), by
        constructor
        · linarith [(t j.rev).property.2]
        · exact sub_le_self (s : ℝ) (t j.rev).property.1⟩
    have hv : StrictMono v := by
      intro i j hij
      apply Subtype.coe_lt_coe.mpr
      change (s : ℝ) - (t i.rev : ℝ) < (s : ℝ) - (t j.rev : ℝ)
      have hrev : j.rev < i.rev := Fin.rev_strictAnti hij
      exact sub_lt_sub_left (by exact_mod_cast ht hrev) (s : ℝ)
    let incV : D (s : ℝ) ℝ → (Fin n → ℝ) := fun f j =>
      f (v j.succ) - f (v j.castSucc)
    let incR : D (s : ℝ) ℝ → (Fin n → ℝ) := fun f i =>
      f (t i.succ) - f (t i.castSucc)
    let perm : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
    have hincV : Measurable incV := Measurable.of_eval fun j =>
      (measurable_eval (v j.succ)).sub (measurable_eval (v j.castSucc))
    have hincR : Measurable incR := Measurable.of_eval fun i =>
      (measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))
    have hcont : ∀ᵐ f : D (s : ℝ) ℝ ∂(Q : Measure (D (s : ℝ) ℝ)),
        ∀ j : Fin (n + 1), Function.leftLim f (v j) = f (v j) := by
      apply ae_all_iff.mpr
      intro j
      exact hQcont (v j)
    have hae : incR ∘ reverseIncrements s.2 =ᵐ[(Q : Measure _)] perm ∘ incV := by
      filter_upwards [hcont] with f hf
      funext i
      have hi : Fin.revPerm i.rev = i := Fin.rev_rev i
      change (reverseIncrements s.2 f (t i.succ) -
        reverseIncrements s.2 f (t i.castSucc)) = perm (incV f) i
      rw [← hi, show perm (incV f) (Fin.revPerm i.rev) = incV f i.rev by
        exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _]
      have hsucc := hf i.rev.castSucc
      have hprev := hf i.rev.succ
      simp only [v, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at hsucc hprev
      simp only [incV, v, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
      simp only [Fin.revPerm_apply, Fin.rev_rev]
      change (f ⟨(s : ℝ), s.2, le_rfl⟩ - Function.leftLim f ⟨s - (t i.succ : ℝ), by
        linarith [(t i.succ).property.2], sub_le_self (s : ℝ) (t i.succ).property.1⟩ -
        (f ⟨(s : ℝ), s.2, le_rfl⟩ - Function.leftLim f ⟨s - (t i.castSucc : ℝ), by
        linarith [(t i.castSucc).property.2], sub_le_self (s : ℝ) (t i.castSucc).property.1⟩)) = _
      rw [hsucc, hprev]
      ring
    have hsource : Measure.map incV (Q : Measure _) = Measure.pi (stepLaw v) :=
      hQinc n v hv
    have hlaws : stepLaw v = fun j => stepLaw t (Fin.revPerm j) := by
      funext j
      have hleV : (⟨v j.castSucc, (v j.castSucc).2.1⟩ : ℝ≥0) ≤
          ⟨v j.succ, (v j.succ).2.1⟩ := by
        exact_mod_cast hv.monotone (Fin.castSucc_le_succ j)
      have hleT : (⟨t (Fin.revPerm j).castSucc, (t (Fin.revPerm j).castSucc).2.1⟩ : ℝ≥0) ≤
          ⟨t (Fin.revPerm j).succ, (t (Fin.revPerm j).succ).2.1⟩ := by
        exact_mod_cast ht.monotone (Fin.castSucc_le_succ (Fin.revPerm j))
      simp only [stepLaw]
      rw [reversal_map_increment_eq hX hleV, reversal_map_increment_eq hX hleT]
      apply congrArg (fun u : ℝ≥0 => P.map (fun ω => DLoc.eval u (X ω)))
      apply Subtype.ext
      calc
        _ = (v j.succ : ℝ) - (v j.castSucc : ℝ) := NNReal.coe_sub hleV
        _ = (t (Fin.revPerm j).succ : ℝ) - (t (Fin.revPerm j).castSucc : ℝ) := by
          simp only [v, Fin.rev_castSucc, Fin.rev_succ, Fin.revPerm_apply]
          ring
        _ = _ := (NNReal.coe_sub hleT).symm
    change Measure.map incR (Measure.map (reverseIncrements s.2)
      (Q : Measure (D (s : ℝ) ℝ))) = Measure.pi (stepLaw t)
    calc
      Measure.map incR (Measure.map (reverseIncrements s.2) (Q : Measure _)) =
          Measure.map (incR ∘ reverseIncrements s.2) (Q : Measure _) :=
        Measure.map_map hincR (measurable_reverseIncrements s.2)
      _ = Measure.map (perm ∘ incV) (Q : Measure _) := Measure.map_congr hae
      _ = Measure.map perm (Measure.map incV (Q : Measure _)) :=
        (Measure.map_map perm.measurable hincV).symm
      _ = Measure.map perm (Measure.pi (stepLaw v)) := by rw [hsource]
      _ = Measure.map perm (Measure.pi (fun j => stepLaw t (Fin.revPerm j))) := by rw [← hlaws]
      _ = Measure.pi (stepLaw t) := Measure.pi_map_piCongrLeft Fin.revPerm (stepLaw t)
  have hRQ : R = Q := by
    apply BGW.Skorokhod.ext_of_finiteDimensional (S := Set.univ) dense_univ s.2 (Set.mem_univ _)
    intro u hu
    apply ProbabilityMeasure.toMeasure_injective
    exact reversal_map_eval_finset_eq hR0 hQ0 stepLaw hRinc hQinc u
  change Measure.map (reverseIncrements s.2 ∘ res) P = P.map res
  refine (Measure.map_map (measurable_reverseIncrements s.2) hres).symm.trans ?_
  change Measure.map (reverseIncrements s.2) (Q : Measure (D (s : ℝ) ℝ)) =
    (Q : Measure (D (s : ℝ) ℝ))
  exact congrArg ProbabilityMeasure.toMeasure hRQ

private lemma reversal_measurable_sup {U : ℝ≥0} :
    Measurable (fun f : D (U : ℝ) ℝ => ⨆ u, f u) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (U : ℝ)) := ⟨⟨0, le_rfl, U.2⟩⟩
  have hm := measurable_iSup_eval (T := (U : ℝ)) (J := Set.univ) Set.ordConnected_univ
  convert hm using 1
  funext f
  have hb := (isBounded_range f).bddAbove
  have hb' : BddAbove (Set.range (fun u : (Set.univ : Set (Set.Icc (0 : ℝ) (U : ℝ))) => f u)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact ciSup_le fun u => le_ciSup hb' ⟨u, Set.mem_univ _⟩
  · exact ciSup_le fun u => le_ciSup hb u.1

private lemma reversal_measurable_inf {U : ℝ≥0} :
    Measurable (fun f : D (U : ℝ) ℝ => ⨅ u, f u) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (U : ℝ)) := ⟨⟨0, le_rfl, U.2⟩⟩
  have hm := measurable_iInf_eval (T := (U : ℝ)) (J := Set.univ) Set.ordConnected_univ
  convert hm using 1
  funext f
  have hb := (isBounded_range f).bddBelow
  have hb' : BddBelow (Set.range (fun u : (Set.univ : Set (Set.Icc (0 : ℝ) (U : ℝ))) => f u)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact le_ciInf fun u => ciInf_le hb u.1
  · exact le_ciInf fun u => ciInf_le hb' ⟨u, Set.mem_univ _⟩

/-- The supremum on `[0, s]` and its distance to `X_s` have the joint law of the distance of `X_s`
to the infimum and the opposite of the infimum. -/
theorem IsLevyProcess.map_iSup_eq_map_iInf (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (s : ℝ≥0) :
    P.map (fun ω => ((⨆ u, DLoc.restrict s (X ω) u),
        (⨆ u, DLoc.restrict s (X ω) u) - DLoc.eval s (X ω))) =
      P.map (fun ω => (DLoc.eval s (X ω) - (⨅ u, DLoc.restrict s (X ω) u),
        -(⨅ u, DLoc.restrict s (X ω) u))) := by
  classical
  by_cases hs : s = 0
  · subst s
    apply Measure.map_congr
    filter_upwards [hX.start] with ω hω
    let _ : Subsingleton (Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) :=
      ⟨fun a b => Subtype.ext (by
        have ha := a.2.2
        have hb := b.2.2
        have ha0 := a.2.1
        have hb0 := b.2.1
        dsimp at ha hb ha0 hb0 ⊢
        linarith)⟩
    let z : Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ) := ⟨0, le_rfl, le_rfl⟩
    have hsup : (⨆ u, DLoc.restrict 0 (X ω) u) = DLoc.restrict 0 (X ω) z :=
      ciSup_subsingleton z _
    have hinf : (⨅ u, DLoc.restrict 0 (X ω) u) = DLoc.restrict 0 (X ω) z :=
      ciInf_subsingleton z _
    rw [hsup, hinf]
    change (DLoc.eval 0 (X ω), DLoc.eval 0 (X ω) - DLoc.eval 0 (X ω)) =
      (DLoc.eval 0 (X ω) - DLoc.eval 0 (X ω), -DLoc.eval 0 (X ω))
    rw [hω]
    simp
  · have hspos : 0 < s := lt_of_le_of_ne s.2 (Ne.symm hs)
    let res : Ω → D (s : ℝ) ℝ := fun ω => DLoc.restrict s (X ω)
    have hres : Measurable res := (DLoc.measurable_restrict s).comp hX.measurable
    let rev : Ω → D (s : ℝ) ℝ := fun ω => reverseIncrements s.2 (res ω)
    have hrev : Measurable rev := (measurable_reverseIncrements s.2).comp hres
    let top : Set.Icc (0 : ℝ) (s : ℝ) := ⟨s, s.2, le_rfl⟩
    let supDraw : D (s : ℝ) ℝ → ℝ × ℝ := fun f =>
      ((⨆ u, f u), (⨆ u, f u) - f top)
    let infPair : D (s : ℝ) ℝ → ℝ × ℝ := fun f =>
      (f top - (⨅ u, f u), -(⨅ u, f u))
    have hsup : Measurable (fun f : D (s : ℝ) ℝ => ⨆ u, f u) := reversal_measurable_sup
    have hsupDraw : Measurable supDraw :=
      hsup.prodMk (hsup.sub (measurable_eval top))
    change P.map (supDraw ∘ res) = P.map (infPair ∘ res)
    have hrevLaw : P.map rev = P.map res := hX.map_reverseIncrements hT hspos
    calc
      P.map (supDraw ∘ res) = Measure.map supDraw (P.map res) :=
        (Measure.map_map hsupDraw hres).symm
      _ = Measure.map supDraw (P.map rev) := congrArg (Measure.map supDraw) hrevLaw.symm
      _ = P.map (supDraw ∘ rev) := Measure.map_map hsupDraw hrev
      _ = P.map (infPair ∘ res) := by
        apply Measure.map_congr
        filter_upwards [hX.start, ae_leftLim_le hT hX] with ω hzero hnj
        have hnjres : ∀ t, Function.leftLim (res ω) t ≤ res ω t := by
          intro t
          dsimp [res]
          rw [reversal_leftLim_restrict]
          exact hnj ⟨t, t.2.1⟩
        apply Prod.ext
        · exact BGW.StableTrees.iSup_reverseIncrements s.2 (res ω) hnjres
        · dsimp [supDraw, infPair, rev]
          have hzero' : res ω ⟨0, le_rfl, s.2⟩ = 0 := hzero
          calc
            _ = ((res ω) top - (⨅ u, (res ω) u)) -
                ((res ω) top - (res ω) ⟨0, le_rfl, s.2⟩) :=
              congrArg₂ (fun a b : ℝ => a - b)
                (BGW.StableTrees.iSup_reverseIncrements s.2 (res ω) hnjres)
                (BGW.StableTrees.reverseIncrements_terminal s.2 (res ω))
            _ = _ := by rw [hzero']; ring

end LevyMaps
