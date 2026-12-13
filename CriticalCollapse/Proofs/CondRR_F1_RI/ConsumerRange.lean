module

public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRange

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RrChainA Rrx294 GarfExact

set_option autoImplicit false

noncomputable def rrF1RI_timeCutoff {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) : ℝ :=
  min (rrP_source hn hΛ hη).choose (rrF1L1_source hn hΛ).choose_spec.2.choose

noncomputable def rrF1RI_epsilonCutoff {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) : ℝ :=
  min (rrP_source hn hΛ hη).choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2.choose
    (rrF1L1_source hn hΛ).choose_spec.2.choose_spec.2.choose

/-- Evaluate a fixed-range estimate using the two inherited cutoff values. -/
theorem rrF1RI_applyOnRange {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) {P : ℝ → ℝ → ℝ → Prop}
    (h : let L1 := rrF1L1_source hn hΛ
         let params := rrP_source hn hΛ hη.1
         let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
         let U := min params.choose L1.choose_spec.2.choose
         let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
         ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
         ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)), P c uIn eps)
    (c : ℝ) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (uIn : ℝ) (hu : uIn ∈ Ico (-(rrF1RI_timeCutoff hn hΛ hη.1)) 0)
    (eps : ℝ) (he : eps ∈ Ioo (0 : ℝ) (min (rrF1RI_epsilonCutoff hn hΛ hη.1) (eps1 uIn))) :
    P c uIn eps :=
  h c hc uIn hu eps he

private theorem timeLeOne {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    rrF1RI_timeCutoff hn hΛ hη.1 ≤ 1 :=
  (rrF1RI_inheritedRange hn hΛ hη).2.1

private theorem epsilonLeSixteenth {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    rrF1RI_epsilonCutoff hn hΛ hη.1 ≤ 1/16 :=
  (rrF1RI_inheritedRange hn hΛ hη).2.2.2.1

private theorem epsilonLeP4 {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    rrF1RI_epsilonCutoff hn hΛ hη.1 ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) :=
  (rrF1RI_inheritedRange hn hΛ hη).2.2.2.2.1

private theorem anomalyLeEpsilon {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps →
      eps ≤ rrF1RI_epsilonCutoff hn hΛ hη.1 → eps*|uEps eps|^(2-c^2*(c^2+1)) ≤ eps :=
  fun c eps hc hepos hsmall => ((rrF1RI_inheritedRange hn hΛ hη).2.2.2.2.2 c eps hc hepos hsmall).1

/-- Numerical bounds and the anomaly factor on the intersection of RR-P and RR-F1-L1. -/
theorem rrF1RI_cutoffBounds {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    let U := rrF1RI_timeCutoff hn hΛ hη.1
    let e := rrF1RI_epsilonCutoff hn hΛ hη.1
    U ≤ 1 ∧ e ≤ 1/16 ∧ e ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) ∧
    U ≤ (rrF1L1_source hn hΛ).choose_spec.2.choose ∧
    e ≤ (rrF1L1_source hn hΛ).choose_spec.2.choose_spec.2.choose ∧
    ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ e →
      eps*|uEps eps|^(2-c^2*(c^2+1)) ≤ eps :=
  ⟨timeLeOne hn hΛ hη, epsilonLeSixteenth hn hΛ hη, epsilonLeP4 hn hΛ hη,
    min_le_right _ _, min_le_right _ _, anomalyLeEpsilon hn hΛ hη⟩

end CriticalCollapse.Cond
