module

public import CriticalCollapse.Proofs.LocexLean.Jets
public import CriticalCollapse.Proofs.LocexLean.JetScalar

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Graph node LOCEX-JET: a constant
centre jet has zero temporal partial, using only within-triangle differentiability. -/
theorem locexJet_centre_partialV_zero {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) {c : ℝ}
    (hz : ∀ t ∈ I, f (0,t) = c) {t : ℝ} (ht : t ∈ I) : partialV D f (0,t) = 0 := by
  rw [← locexJet_trace_derivWithin hI hm hf ht,derivWithin_congr hz (hz t ht)]
  simp

/-- Graph node LOCEX-JET, J-φ (arXiv v1 L.910):
the scalar centre recursion on the closed source triangle, at exactly the stated
finite regularity, with the r₂ term retained as in the reviewed derivation. -/
theorem locexJet_scalar {a δ : ℝ} (hδ : 0 < δ) (l : ℕ) {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l+2 : ℕ) r (deltaJ a δ))
    (hφ : ContDiffOn ℝ (l+3 : ℕ) φ (deltaJ a δ))
    (heq : ∀ p ∈ deltaJ a δ, 0 < p.1 →
      r p * (partialU (deltaJ a δ) (partialU (deltaJ a δ) φ) p -
        partialV (deltaJ a δ) (partialV (deltaJ a δ) φ) p) +
      partialU (deltaJ a δ) r p*partialU (deltaJ a δ) φ p =
      partialV (deltaJ a δ) r p*partialV (deltaJ a δ) φ p)
    (hc : ∀ t ∈ Icc a (a+δ), r (0,t) = 0 ∧ partialU (deltaJ a δ) r (0,t) = 1) :
    let D := deltaJ a δ
    let I := Icc a (a+δ)
    ∀ t ∈ I, (l+2 : ℝ)*centreJet D φ (l+2) t =
      (l+1 : ℝ)*derivWithin (derivWithin (centreJet D φ l) I) I t -
      (l+1 : ℝ)*centreJet D r 2 t*centreJet D φ (l+1) t -
      ∑ i ∈ range l, ((l+1).choose i : ℝ) *
        (centreJet D r (l+1-i) t *
          (centreJet D φ (i+2) t - derivWithin (derivWithin (centreJet D φ i) I) I t) +
        centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
        derivWithin (centreJet D r (l+1-i)) I t * derivWithin (centreJet D φ i) I t) := by
  intro D I t ht
  have hD := uniqueDiffOn_deltaJ a hδ
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D :=
    fun t ht => ⟨le_rfl,by linarith,by simpa using ht.1,by simpa using ht.2⟩
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by exact_mod_cast (by omega : 2 ≤ l+2))
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by exact_mod_cast (by omega : 2 ≤ l+3))
  have hru1 : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_dirD (e := (1,0)) hD hr2
  have hφu1 : ContDiffOn ℝ 1 (partialU D φ) D := contDiffOn_dirD (e := (1,0)) hD hφ2
  have hφv1 : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_dirD (e := (0,1)) hD hφ2
  have hφuu : ContinuousOn (partialU D (partialU D φ)) D :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hD hφu1).continuousOn
  have hφvv : ContinuousOn (partialV D (partialV D φ)) D :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hD hφv1).continuousOn
  have hrv : ContinuousOn (partialV D r) D :=
    (contDiffOn_dirD (e := (0,1)) (n := 1) hD hr2).continuousOn
  have he := locexJet_extend_equation hδ
    ((hr.continuousOn.mul hφuu).add (hru1.continuousOn.mul hφu1.continuousOn))
    ((hr.continuousOn.mul hφvv).add (hrv.mul hφv1.continuousOn))
    (fun p hp hρ => by
      dsimp only [Pi.add_apply,Pi.mul_apply,D]
      linear_combination heq p hp hρ)
  have hrt0 : partialV D r (0,t) = 0 := locexJet_centre_partialV_zero hI hm
    (hr2.differentiableOn (by norm_num)) (fun t ht => (hc t ht).1) ht
  have hrt1 : partialV D (partialU D r) (0,t) = 0 := locexJet_centre_partialV_zero hI hm
    (hru1.differentiableOn (by norm_num)) (fun t ht => (hc t ht).2) ht
  have hfield := locexJet_scalar_field hD (subset_closure_interior_deltaJ a hδ) l hr hφ he
    (hm t ht) (hc t ht).1 (hc t ht).2 hrt0 hrt1
  have hφtt : ∀ i ≤ l, derivWithin (derivWithin (centreJet D φ i) I) I t =
      partialV D (partialV D ((partialU D)^[i] φ)) (0,t) := by
    intro i hi
    exact locexJet_trace_second hD hI hm
      (contDiffOn_iterate_dirD (e := (1,0)) hD i 2
        (hφ.of_le (by exact_mod_cast (by omega : 2+i ≤ l+3)))) ht
  have hrt : ∀ i ≤ l+1, derivWithin (centreJet D r i) I t =
      partialV D ((partialU D)^[i] r) (0,t) := by
    intro i hi
    exact locexJet_trace_derivWithin hI hm
      ((contDiffOn_iterate_dirD (e := (1,0)) hD i 1
        (hr.of_le (by exact_mod_cast (by omega : 1+i ≤ l+2)))).differentiableOn (by norm_num)) ht
  have hφt : ∀ i ≤ l, derivWithin (centreJet D φ i) I t =
      partialV D ((partialU D)^[i] φ) (0,t) := by
    intro i hi
    exact locexJet_trace_derivWithin hI hm
      ((contDiffOn_iterate_dirD (e := (1,0)) hD i 1
        (hφ.of_le (by exact_mod_cast (by omega : 1+i ≤ l+3)))).differentiableOn (by norm_num)) ht
  rw [hφtt l le_rfl]
  have hsum : (∑ i ∈ range l, ((l+1).choose i : ℝ) *
        (centreJet D r (l+1-i) t *
          (centreJet D φ (i+2) t - derivWithin (derivWithin (centreJet D φ i) I) I t) +
        centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
        derivWithin (centreJet D r (l+1-i)) I t * derivWithin (centreJet D φ i) I t)) =
      ∑ i ∈ range l, ((l+1).choose i : ℝ) *
        (centreJet D r (l+1-i) t *
          (centreJet D φ (i+2) t - partialV D (partialV D ((partialU D)^[i] φ)) (0,t)) +
        centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
        partialV D ((partialU D)^[l+1-i] r) (0,t)*partialV D ((partialU D)^[i] φ) (0,t)) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hφtt i (by omega),hrt (l+1-i) (by omega),hφt i (by omega)]
  rw [hsum]
  exact hfield

end CriticalCollapse.LocexLean
