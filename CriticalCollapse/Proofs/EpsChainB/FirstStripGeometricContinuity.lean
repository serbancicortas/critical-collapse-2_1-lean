module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.RiiOwnerA.GeometricContinuity

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem

/-- RR-64-B1 (RII-MAIN-GAPS §6.2), continuity of the normalized
geometric bootstrap quantities on the physical epsilon strip.
The lapse uses the positive slope floor of the continuation
argument, and agrees with the physical lapse wherever that floor
is inactive. -/
theorem firstStrip_bootstrapCoefficientContinuity {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (ha : 0 < (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    {D T : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ) (hTD : T ⊆ D) :
    let d := cEps c eps
    let a := d^2
    let β := 2-alphaC d
    let t := uEps eps
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let γ := fun p => Ω p / max (partialV D r p) (1/8)
    T ⊆ S →
    ContinuousOn (fun p => |p.1|^(-β/2) *
      (|p.2|^a*|p.1|^(-a)+|p.1|^2) * |γ p-gammaA d Λ p|) T ∧
    ContinuousOn (fun p => |p.1|^(-β/2) *
      (1+|p.1|^(a+2)*|p.2|^(-a))⁻¹ * |partialV D r p-dvRA d Λ p|) T ∧
    (∀ p ∈ T, 1/8 ≤ partialV D r p → γ p = Model2.renormLapse D Ω r p) := by
  intro d a β t S γ hTS
  have ht := uEps_neg he
  have hv := vCurveEps_neg c Λ eps t hΛ (sq_pos_iff.mp ha) ht
  have hRegion (p : ℝ × ℝ) (hp : p ∈ T) : p ∈ regionII d Λ uIn :=
    Eps290.regionIIEps_mem_regionII ht (hTS hp).1 ((hTS hp).2.trans_lt hv)
  have H := RiiOwnerA.geometric_bootstrap_functionals_continuous ha ha₁ hΛ hSol hTD hRegion
  exact ⟨H.1,H.2,fun p _ hp => by simp only [γ,max_eq_left hp,Model2.renormLapse]⟩

end CriticalCollapse.EpsChainB
