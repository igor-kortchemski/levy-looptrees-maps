module

public import LevyMaps.Proofs.Levy.CharFun
public import BGW.Skorokhod.DLoc
public import BGW.Skorokhod.MeasurableLaws
public import Mathlib.Probability.Independence.Process.Basic

/-! # Uniqueness in law and the simple Markov property of the Lévy process -/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {T : LevyTriple} {X : Ω → DLoc} {X' : Ω' → DLoc}


private noncomputable def markovInitialSum {n : ℕ} (a : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if i.succ ≤ a then x i else 0

private lemma markovInitialSum_apply {n : ℕ} (a : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    markovInitialSum a (fun i => f i.succ - f i.castSucc) = f a - f 0 := by
  classical
  induction a using Fin.cases with
  | zero => simp [markovInitialSum]
  | succ a =>
      have hsum : markovInitialSum a.succ (fun i => f i.succ - f i.castSucc) =
          ∑ i ≤ a, (f i.succ - f i.castSucc) := by
        simp [markovInitialSum, Fin.succ_le_succ_iff, Finset.sum_ite, Finset.filter_ge_eq_Iic]
      rw [hsum, Fin.sum_Iic_sub]

private noncomputable def markovCumulative {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin i.val, x ⟨j.val, by omega⟩

private lemma markov_sum_range_sub_seq (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (g (j + 1) - g j)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma markov_eval_eq_initial_add_cumulative {T : ℝ≥0} {n : ℕ}
    (v : Fin (n + 1) → Set.Icc (0 : ℝ) (T : ℝ)) (f : D (T : ℝ) ℝ) (i : Fin (n + 1)) :
    f (v i) = f (v 0) + markovCumulative (fun j => f (v j.succ) - f (v j.castSucc)) i := by
  have hin : i.val ≤ n := by omega
  let g : ℕ → ℝ := fun j => f (v ⟨min j n, by omega⟩)
  let d : Fin n → ℝ := fun j => f (v j.succ) - f (v j.castSucc)
  have hsum :
      (∑ j ∈ Finset.range i.val, (g (j + 1) - g j)) = markovCumulative d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp [markovCumulative, d]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j.val < n := by omega
    have hj1n : j.val + 1 ≤ n := by omega
    simp only [g, min_eq_left hjn.le, min_eq_left hj1n]
  have htel := markov_sum_range_sub_seq g i.val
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

private def markovTimeOfIcc {T : ℝ≥0} (t : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 :=
  ⟨t, t.property.1⟩

omit [IsProbabilityMeasure P] in
private lemma markov_map_increments_restrict (hX : IsLevyProcess T X P) {U : ℝ≥0}
    {n : ℕ} (v : Fin (n + 1) → Set.Icc (0 : ℝ) (U : ℝ)) (hv : StrictMono v) :
    let inc : D (U : ℝ) ℝ → (Fin n → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
    Measure.map inc ((P.map X).map (DLoc.restrict U)) =
      Measure.pi (fun i : Fin n => (P.map X).map
        (fun p => DLoc.eval (markovTimeOfIcc (v i.succ)) p -
          DLoc.eval (markovTimeOfIcc (v i.castSucc)) p)) := by
  dsimp only
  let t : Fin (n + 1) → ℝ≥0 := fun i => markovTimeOfIcc (v i)
  let inc : D (U : ℝ) ℝ → (Fin n → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
  have hinc : Measurable inc := Measurable.of_eval fun i =>
    (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
  have hmeas (i : Fin n) : AEMeasurable
      (fun ω => DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω)) P :=
    (((DLoc.measurable_eval _).comp hX.measurable).sub
      ((DLoc.measurable_eval _).comp hX.measurable)).aemeasurable
  have ht : Monotone t := hv.monotone
  rw [Measure.map_map (DLoc.measurable_restrict U) hX.measurable,
    Measure.map_map hinc ((DLoc.measurable_restrict U).comp hX.measurable)]
  have hcomp : inc ∘ DLoc.restrict U ∘ X = fun ω i =>
      DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω) := by
    funext ω i
    rfl
  rw [hcomp, (hX.indep n t ht).map_fun_eq_pi_map hmeas]
  congr 1
  funext i
  have hm : Measurable (fun p : DLoc => DLoc.eval (t i.succ) p - DLoc.eval (t i.castSucc) p) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  change P.map (fun ω => DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω)) =
    (P.map X).map (fun p => DLoc.eval (t i.succ) p - DLoc.eval (t i.castSucc) p)
  rw [Measure.map_map hm hX.measurable]
  rfl

private lemma markov_map_eval_finset_eq (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hX' : IsLevyProcess T X' P') {U : ℝ≥0}
    (s : Finset (Set.Icc (0 : ℝ) (U : ℝ))) :
    Measure.map (fun f : D (U : ℝ) ℝ => fun q : s => f q)
        ((P.map X).map (DLoc.restrict U)) =
      Measure.map (fun f : D (U : ℝ) ℝ => fun q : s => f q)
        ((P'.map X').map (DLoc.restrict U)) := by
  classical
  let z : Set.Icc (0 : ℝ) (U : ℝ) := ⟨0, le_rfl, U.coe_nonneg⟩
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
  let inc : D (U : ℝ) ℝ → (Fin n → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
  let stepLaw : Fin n → Measure ℝ := fun i => (P.map X).map
    (fun p => DLoc.eval (markovTimeOfIcc (v i.succ)) p -
          DLoc.eval (markovTimeOfIcc (v i.castSucc)) p)
  let evalR : D (U : ℝ) ℝ → (r → ℝ) := fun f q => f q.val
  let recon : (Fin n → ℝ) → (r → ℝ) := fun y q => markovCumulative y (e.symm q)
  have hinc : Measurable inc := Measurable.of_eval fun i =>
    (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
  have hev : Measurable evalR := Measurable.of_eval fun q => measurable_eval q.val
  have hrec : Measurable recon := Measurable.of_eval fun q => by
    dsimp [recon, markovCumulative]
    fun_prop
  have hstep : ∀ i : Fin n, (P'.map X').map
      (fun p => DLoc.eval (markovTimeOfIcc (v i.succ)) p -
          DLoc.eval (markovTimeOfIcc (v i.castSucc)) p) =
      stepLaw i := by
    intro i
    have hle : markovTimeOfIcc (v i.castSucc) ≤ markovTimeOfIcc (v i.succ) :=
      hv.monotone (Fin.castSucc_le_succ i)
    let a := markovTimeOfIcc (v i.castSucc)
    let d := markovTimeOfIcc (v i.succ) - a
    have had : a + d = markovTimeOfIcc (v i.succ) := add_tsub_cancel_of_le hle
    dsimp only [stepLaw]
    have hm : Measurable (fun p : DLoc => DLoc.eval (markovTimeOfIcc (v i.succ)) p -
        DLoc.eval (markovTimeOfIcc (v i.castSucc)) p) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    rw [Measure.map_map hm hX'.measurable, Measure.map_map hm hX.measurable]
    calc
      P'.map (fun ω => DLoc.eval (markovTimeOfIcc (v i.succ)) (X' ω) -
          DLoc.eval (markovTimeOfIcc (v i.castSucc)) (X' ω)) =
          P'.map (fun ω => DLoc.eval d (X' ω)) := by
        simpa only [a, d, had] using (hX'.stationary a d).map_eq
      _ = P.map (fun ω => DLoc.eval d (X ω)) := by
        apply Measure.ext_of_charFun
        funext u
        rw [charFun_eval hT hX' d u, charFun_eval hT hX d u]
      _ = P.map (fun ω => DLoc.eval (markovTimeOfIcc (v i.succ)) (X ω) -
          DLoc.eval (markovTimeOfIcc (v i.castSucc)) (X ω)) := by
        simpa only [a, d, had] using (hX.stationary a d).map_eq.symm
  have hsource : Measure.map inc ((P.map X).map (DLoc.restrict U)) = Measure.pi stepLaw :=
    markov_map_increments_restrict hX v hv
  have hsource' : Measure.map inc ((P'.map X').map (DLoc.restrict U)) = Measure.pi stepLaw := by
    rw [markov_map_increments_restrict hX' v hv]
    exact congrArg Measure.pi (funext hstep)
  have hstart : ∀ᵐ f ∂((P.map X).map (DLoc.restrict U)), f z = 0 := by
    apply (ae_map_iff (DLoc.measurable_restrict U).aemeasurable
      (measurableSet_eq_fun (measurable_eval z) measurable_const)).2
    apply (ae_map_iff hX.measurable.aemeasurable
      (measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const)).2
    exact hX.start
  have hstart' : ∀ᵐ f ∂((P'.map X').map (DLoc.restrict U)), f z = 0 := by
    apply (ae_map_iff (DLoc.measurable_restrict U).aemeasurable
      (measurableSet_eq_fun (measurable_eval z) measurable_const)).2
    apply (ae_map_iff hX'.measurable.aemeasurable
      (measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const)).2
    exact hX'.start
  have hEval : ∀ (Q : Measure DLoc), ∀ (Ystart : ∀ᵐ f ∂(Q.map (DLoc.restrict U)), f z = 0),
      Measure.map inc (Q.map (DLoc.restrict U)) = Measure.pi stepLaw →
      Measure.map evalR (Q.map (DLoc.restrict U)) = Measure.map recon (Measure.pi stepLaw) := by
    intro Q Ystart hsource
    have hae : evalR =ᵐ[Q.map (DLoc.restrict U)] recon ∘ inc := by
      filter_upwards [Ystart] with f hf
      funext q
      have htime : v (e.symm q) = q.val := by
        change (e (e.symm q)).val = q.val
        rw [e.apply_symm_apply]
      have heval := markov_eval_eq_initial_add_cumulative v f (e.symm q)
      have hzero : f (v 0) = 0 := by rw [hv0]; exact hf
      rw [htime, hzero] at heval
      simpa [recon] using heval
    calc
      Measure.map evalR (Q.map (DLoc.restrict U)) =
          Measure.map (recon ∘ inc) _ := Measure.map_congr hae
      _ = Measure.map recon (Measure.map inc (Q.map (DLoc.restrict U))) :=
        (Measure.map_map hrec hinc).symm
      _ = Measure.map recon (Measure.pi stepLaw) := by rw [hsource]
  have hEvalEq := (hEval (P.map X) hstart hsource).trans (hEval (P'.map X') hstart' hsource').symm
  let proj : (r → ℝ) → (s → ℝ) := fun g q =>
    g ⟨q.val, Finset.mem_insert_of_mem q.property⟩
  let evalS : D (U : ℝ) ℝ → (s → ℝ) := fun f q => f q.val
  have hproj : Measurable proj := Measurable.of_eval fun q =>
    measurable_pi_apply (⟨q.val, Finset.mem_insert_of_mem q.property⟩ : r)
  change Measure.map evalS ((P.map X).map (DLoc.restrict U)) =
    Measure.map evalS ((P'.map X').map (DLoc.restrict U))
  rw [show evalS = proj ∘ evalR by funext f q; rfl,
    ← Measure.map_map hproj hev, ← Measure.map_map hproj hev, hEvalEq]

/-- The characteristics determine the law of the path. -/
theorem IsLevyProcess.map_eq (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hX' : IsLevyProcess T X' P') : P.map X = P'.map X' := by
  let μ : ProbabilityMeasure DLoc := ⟨P.map X, inferInstance⟩
  let ν : ProbabilityMeasure DLoc := ⟨P'.map X', inferInstance⟩
  apply DLoc.measure_ext_of_restrict
  intro n
  let μn : ProbabilityMeasure (D (n : ℝ≥0) ℝ) := μ.map (DLoc.restrict (n : ℝ≥0))
  let νn : ProbabilityMeasure (D (n : ℝ≥0) ℝ) := ν.map (DLoc.restrict (n : ℝ≥0))
  have hPQ : μn = νn := by
    apply BGW.Skorokhod.ext_of_finiteDimensional (S := Set.univ) dense_univ
      (n : ℝ≥0).coe_nonneg (by simp)
    intro s hs
    apply ProbabilityMeasure.toMeasure_injective
    exact markov_map_eval_finset_eq hT hX hX' s
  exact congrArg ProbabilityMeasure.toMeasure hPQ

private lemma markov_eval_shift (s u : ℝ≥0) (f : DLoc) :
    DLoc.eval u (DLoc.shift s f) = DLoc.eval (s + u) f - DLoc.eval s f := rfl

omit [IsProbabilityMeasure P] in
/-- The increments after time `s` form a Lévy process with the same characteristics. -/
theorem IsLevyProcess.shift (hX : IsLevyProcess T X P) (s : ℝ≥0) :
    IsLevyProcess T (fun ω => DLoc.shift s (X ω)) P := by
  have hshift : Measurable (DLoc.shift s) :=
    DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)
  have heval (u : ℝ≥0) : Measurable (fun ω => DLoc.eval u (DLoc.shift s (X ω))) :=
    (DLoc.measurable_eval u).comp (hshift.comp hX.measurable)
  refine ⟨hshift.comp hX.measurable, ?_, ?_, ?_, ?_⟩
  · filter_upwards [] with ω
    simp [markov_eval_shift]
  · intro n t ht
    have hst : Monotone (fun i => s + t i) := fun _ _ h => add_le_add (le_refl s) (ht h)
    simpa only [markov_eval_shift, sub_sub_sub_cancel_right] using
      hX.indep n (fun i => s + t i) hst
  · intro a b
    have h₁ := hX.stationary (s + a) b
    have h₂ := (hX.stationary s b).symm
    have h := h₁.trans h₂
    simpa only [markov_eval_shift, sub_sub_sub_cancel_right, ← add_assoc] using h
  · intro l hl
    have h := (hX.stationary s 1).comp (u := fun x : ℝ => Real.exp (-l * x)) (by fun_prop)
    have h' : IdentDistrib (fun ω => Real.exp (-l * DLoc.eval 1 (DLoc.shift s (X ω))))
        (fun ω => Real.exp (-l * DLoc.eval 1 (X ω))) P P := by
      simpa only [Function.comp_def, markov_eval_shift] using h
    have hbase := hX.laplace l hl
    constructor
    · exact (h'.integrable_iff).2 hbase.1
    · rw [h'.integral_eq]
      exact hbase.2


private noncomputable def markovIntervalSum {n : ℕ} (a b : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if a ≤ i.castSucc ∧ i.succ ≤ b then x i else 0

private lemma markovIntervalSum_eq {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) (x : Fin n → ℝ) :
    markovIntervalSum a b x = markovInitialSum b x - markovInitialSum a x := by
  classical
  simp only [markovIntervalSum, markovInitialSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Fin.succ_le_or_le_castSucc a i with hia | hai
  · have hib : i.succ ≤ b := hia.trans hab
    have hna : ¬a ≤ i.castSucc :=
      not_le_of_gt (lt_of_lt_of_le Fin.castSucc_lt_succ hia)
    simp [hia, hib, hna]
  · have hna : ¬i.succ ≤ a := by
      intro hia
      exact (not_lt_of_ge hia) (lt_of_le_of_lt hai Fin.castSucc_lt_succ)
    by_cases hib : i.succ ≤ b
    · simp [hai, hib, hna]
    · simp [hai, hib, hna]

omit [IsProbabilityMeasure P] in
private lemma markov_indepFun_finset_eval_shift (hX : IsLevyProcess T X P) (s : ℝ≥0)
    (I : Finset {t : ℝ≥0 // t ≤ s}) (J : Finset ℝ≥0) :
    IndepFun (fun ω (i : I) => DLoc.eval i.1.1 (X ω))
      (fun ω (j : J) => DLoc.eval j.1 (DLoc.shift s (X ω))) P := by
  classical
  let U : Finset ℝ≥0 := ({0, s} ∪ I.image (fun i => i.1)) ∪ J.image (fun j => s + j)
  have h0U : 0 ∈ U := by simp [U]
  have hsU : s ∈ U := by simp [U]
  have hIU (i : {t : ℝ≥0 // t ≤ s}) (hi : i ∈ I) : i.1 ∈ U := by
    simp only [U]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hJU (j : ℝ≥0) (hj : j ∈ J) : s + j ∈ U := by
    simp only [U]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hUcard : 0 < U.card := Finset.card_pos.mpr ⟨0, h0U⟩
  let n := U.card - 1
  have hcard : U.card = n + 1 := by
    dsimp [n]
    omega
  let t : Fin (n + 1) → ℝ≥0 := fun i => U.orderEmbOfFin hcard i
  have ht : StrictMono t := (U.orderEmbOfFin hcard).strictMono
  let index (x : ℝ≥0) (hx : x ∈ U) : Fin (n + 1) := (U.orderIsoOfFin hcard).symm ⟨x, hx⟩
  let a : I → Fin (n + 1) := fun i => index i.1.1 (hIU i.1 i.2)
  let b : J → Fin (n + 1) := fun j => index (s + j.1) (hJU j.1 j.2)
  let as : Fin (n + 1) := index s hsU
  have ht_index (x : ℝ≥0) (hx : x ∈ U) : t (index x hx) = x := by
    change ↑(U.orderIsoOfFin hcard ((U.orderIsoOfFin hcard).symm ⟨x, hx⟩)) = x
    rw [OrderIso.apply_symm_apply]
  have ht_a (i : I) : t (a i) = i.1.1 := ht_index _ _
  have ht_b (j : J) : t (b j) = s + j.1 := ht_index _ _
  have ht_as : t as = s := ht_index _ _
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have hle : t 0 ≤ t (index 0 h0U) := ht.monotone (Fin.zero_le _)
      rw [ht_index] at hle
      exact hle
    · exact bot_le
  let A : Set (Fin n) := {i | i.succ ≤ as}
  let B : Set (Fin n) := {i | as ≤ i.castSucc}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro i hiA hiB
    exact (not_lt_of_ge hiA) (lt_of_le_of_lt hiB Fin.castSucc_lt_succ)
  let inc : Ω → Fin n → ℝ := fun ω i =>
    DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω)
  have hinc (i : Fin n) : Measurable (fun ω => inc ω i) :=
    ((DLoc.measurable_eval _).comp hX.measurable).sub ((DLoc.measurable_eval _).comp hX.measurable)
  have hind : iIndepFun (fun i ω => inc ω i) P := hX.indep n t ht.monotone
  have hbase : IndepFun (fun ω (i : A) => inc ω i) (fun ω (i : B) => inc ω i) P :=
    hind.indepFun_set A B hAB hinc
  let pa : (A → ℝ) → (I → ℝ) := fun x i =>
    markovInitialSum (a i) (fun k => if hk : k ∈ A then x ⟨k, hk⟩ else 0)
  let fu : (B → ℝ) → (J → ℝ) := fun x j =>
    markovIntervalSum as (b j) (fun k => if hk : k ∈ B then x ⟨k, hk⟩ else 0)
  have hpa : Measurable pa := by
    apply Measurable.of_eval
    intro i
    simp only [pa, markovInitialSum]
    fun_prop
  have hfu : Measurable fu := by
    apply Measurable.of_eval
    intro j
    simp only [fu, markovIntervalSum]
    fun_prop
  have hpast : (fun ω => pa (fun i : A => inc ω i)) =ᵐ[P]
      (fun ω (i : I) => DLoc.eval i.1.1 (X ω)) := by
    filter_upwards [hX.start] with ω hω
    funext i
    have hai : a i ≤ as := by
      apply ht.le_iff_le.mp
      rw [ht_a, ht_as]
      exact i.1.2
    have hsum : markovInitialSum (a i)
        (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) =
        markovInitialSum (a i) (inc ω) := by
      unfold markovInitialSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hka : k.succ ≤ a i
      · have hkA : k ∈ A := hka.trans hai
        simp [hkA, hka]
      · simp [hka]
    change markovInitialSum (a i)
      (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum]
    change markovInitialSum (a i)
      (fun k => DLoc.eval (t k.succ) (X ω) - DLoc.eval (t k.castSucc) (X ω)) = _
    rw [markovInitialSum_apply (a i) (fun q => DLoc.eval (t q) (X ω)), ht0, ht_a, hω,
      sub_zero]
  have hfuture : (fun ω => fu (fun i : B => inc ω i)) =ᵐ[P]
      (fun ω (j : J) => DLoc.eval j.1 (DLoc.shift s (X ω))) := by
    filter_upwards [] with ω
    funext j
    have hab : as ≤ b j := by
      apply ht.le_iff_le.mp
      rw [ht_as, ht_b]
      exact le_add_of_nonneg_right bot_le
    have hsum : markovIntervalSum as (b j)
        (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) =
        markovIntervalSum as (b j) (inc ω) := by
      unfold markovIntervalSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkb : as ≤ k.castSucc ∧ k.succ ≤ b j
      · have hkB : k ∈ B := hkb.1
        simp [hkB, hkb]
      · simp [hkb]
    change markovIntervalSum as (b j)
      (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum, markovIntervalSum_eq _ _ hab]
    change markovInitialSum (b j)
        (fun k => DLoc.eval (t k.succ) (X ω) - DLoc.eval (t k.castSucc) (X ω)) -
      markovInitialSum as
        (fun k => DLoc.eval (t k.succ) (X ω) - DLoc.eval (t k.castSucc) (X ω)) = _
    rw [markovInitialSum_apply (b j) (fun q => DLoc.eval (t q) (X ω)),
      markovInitialSum_apply as (fun q => DLoc.eval (t q) (X ω)), ht_b, ht_as]
    simp only [markov_eval_shift]
    ring
  exact (hbase.comp hpa hfu).congr hpast hfuture

private lemma markov_indep_rawFiltration_shift_aux (hX : IsLevyProcess T X P) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap X (DLoc.rawFiltration s))
      (MeasurableSpace.comap (fun ω => DLoc.shift s (X ω)) inferInstance) P := by
  have hcoord : IndepFun
      (fun ω (i : {t : ℝ≥0 // t ≤ s}) => DLoc.eval i.1 (X ω))
      (fun ω (j : ℝ≥0) => DLoc.eval j (DLoc.shift s (X ω))) P := by
    refine IndepFun.process_indepFun_process
      (fun i => (DLoc.measurable_eval i.1).comp hX.measurable)
      (fun j => (DLoc.measurable_eval j).comp
        ((DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)).comp hX.measurable)) ?_
    intro I J
    exact markov_indepFun_finset_eval_shift hX s I J
  have hpast : MeasurableSpace.comap
      (fun ω (i : {t : ℝ≥0 // t ≤ s}) => DLoc.eval i.1 (X ω))
      (inferInstance : MeasurableSpace ({t : ℝ≥0 // t ≤ s} → ℝ)) =
      MeasurableSpace.comap X (DLoc.rawFiltration s) := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def]
    rw [iSup_subtype]
    change _ = MeasurableSpace.comap X (⨆ t : ℝ≥0, ⨆ (_ : t ≤ s),
      MeasurableSpace.comap (DLoc.eval t) inferInstance)
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  have hfuture : MeasurableSpace.comap
      (fun ω (j : ℝ≥0) => DLoc.eval j (DLoc.shift s (X ω)))
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) =
      MeasurableSpace.comap (fun ω => DLoc.shift s (X ω)) inferInstance := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def]
    change _ = MeasurableSpace.comap (fun ω => DLoc.shift s (X ω))
      (⨆ j : ℝ≥0, MeasurableSpace.comap (DLoc.eval j) inferInstance)
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [← hpast, ← hfuture]
  exact hcoord

private lemma markov_rawFiltration_eq_comap_restrict (s : ℝ≥0) :
    DLoc.rawFiltration s =
      MeasurableSpace.comap (DLoc.restrict s) (inferInstance : MeasurableSpace (D (s : ℝ) ℝ)) := by
  apply le_antisymm
  · apply iSup_le
    intro t
    apply iSup_le
    intro hts
    let t' : Set.Icc (0 : ℝ) (s : ℝ) := ⟨t, t.2, by exact_mod_cast hts⟩
    have heq : DLoc.eval t = (fun g : D (s : ℝ) ℝ => g t') ∘ DLoc.restrict s := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (BGW.Skorokhod.measurable_eval t').comap_le
  · change _ ≤ ⨆ t ≤ s, MeasurableSpace.comap (DLoc.eval t) inferInstance
    rw [BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval
      (T := (s : ℝ)) (E := ℝ) (S := Set.univ) dense_univ s.2 (by simp)]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, Set.mem_univ, iSup_true, iSup_le_iff]
    intro t
    let t' : ℝ≥0 := ⟨t, t.2.1⟩
    have hts : t' ≤ s := by exact_mod_cast t.2.2
    exact le_iSup_of_le t' (le_iSup_of_le hts le_rfl)

/-- The increments after time `s` are independent of the path up to time `s`. -/
theorem IsLevyProcess.indepFun_restrict_shift (hX : IsLevyProcess T X P) (s : ℝ≥0) :
    IndepFun (fun ω => DLoc.restrict s (X ω)) (fun ω => DLoc.shift s (X ω)) P := by
  have h := markov_indep_rawFiltration_shift_aux hX s
  rw [markov_rawFiltration_eq_comap_restrict, MeasurableSpace.comap_comp] at h
  exact h

/-- The increments after time `s` are independent of the σ-algebra of the path up to time `s`. -/
theorem IsLevyProcess.indep_rawFiltration_shift (hX : IsLevyProcess T X P) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap X (DLoc.rawFiltration s))
      (MeasurableSpace.comap (fun ω => DLoc.shift s (X ω)) inferInstance) P := by
  exact markov_indep_rawFiltration_shift_aux hX s

end LevyMaps
