module

public import CriticalCollapse.Proofs.LocexJet2.DomainRadius

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset Loc4 Loc4b LocexLean

/-- Graph node LOCEX-JET, J-φ (arXiv v1 L.910):
the scalar centre recursion on a regular local half-domain, at exactly the stated
finite regularity, with the r₂ term retained as in the reviewed derivation. -/
theorem locexJet_scalar_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) (l : ℕ) {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l+2 : ℕ) r D)
    (hφ : ContDiffOn ℝ (l+3 : ℕ) φ D)
    (heq : ∀ p ∈ D, 0 < p.1 →
      r p * (partialU D (partialU D φ) p -
        partialV D (partialV D φ) p) +
      partialU D r p*partialU D φ p =
      partialV D r p*partialV D φ p)
    (hc : ∀ t ∈ I, r (0,t) = 0 ∧ partialU D r (0,t) = 1) :
    ∀ t ∈ I, (l+2 : ℝ)*centreJet D φ (l+2) t =
      (l+1 : ℝ)*derivWithin (derivWithin (centreJet D φ l) I) I t -
      (l+1 : ℝ)*centreJet D r 2 t*centreJet D φ (l+1) t -
      ∑ i ∈ range l, ((l+1).choose i : ℝ) *
        (centreJet D r (l+1-i) t *
          (centreJet D φ (i+2) t - derivWithin (derivWithin (centreJet D φ i) I) I t) +
        centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
        derivWithin (centreJet D r (l+1-i)) I t * derivWithin (centreJet D φ i) I t) := by
  intro t ht
  have hD := hd.unique_diff
  have hI := hd.unique_interval
  have hm := hd.centre_mem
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
  have he := locexJet_extend_domain hd
    ((hr.continuousOn.mul hφuu).add (hru1.continuousOn.mul hφu1.continuousOn))
    ((hr.continuousOn.mul hφvv).add (hrv.mul hφv1.continuousOn))
    (fun p hp hρ => by
      dsimp only [Pi.add_apply,Pi.mul_apply]
      linear_combination heq p hp hρ)
  have hrt0 : partialV D r (0,t) = 0 := locexJet_centre_partialV_zero hI hm
    (hr2.differentiableOn (by norm_num)) (fun t ht => (hc t ht).1) ht
  have hrt1 : partialV D (partialU D r) (0,t) = 0 := locexJet_centre_partialV_zero hI hm
    (hru1.differentiableOn (by norm_num)) (fun t ht => (hc t ht).2) ht
  have hfield := locexJet_scalar_field hD hd.dense_interior l hr hφ he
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

end CriticalCollapse.LocexJet2
