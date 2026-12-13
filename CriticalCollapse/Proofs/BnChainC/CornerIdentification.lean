module

public import CriticalCollapse.Proofs.Bnc293.RpIdentification

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt GGGou2

/-- Graph node BNC09-Rp-ID, route-rloc-class
: identification with the chosen R'-LOC
solution uses the source comparison class, and assumes the complete
R'-LOC conclusion, including its top jets, left-triangle agreement,
prescribed cone data and uniqueness. The top-jet conclusion is used
verbatim rather than replaced by an assumed full Ck norm bound. -/
theorem bnc09RpId_of_inputs
    {Λ c η C : ℝ} {a : ℝ → ℝ}
    {rX ωX φX rS ωS φS rB ωB φB : ℝ × ℝ → ℝ}
    {rCone ωCone φCone : ℝ → ℝ}
    (hBnc09RpLoc : 0 < η ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-η) c (c+η))
        (fun p => Real.exp (ωX p)) rX φX ∧
      ContDiffOn ℝ 3 ωX (bnc04Domain (c-η) c (c+η)) ∧
      (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
        ∀ p ∈ bnc09Quadrant c η,
          |wordPartial (bnc04Domain (c-η) c (c+η)) wp φX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) ww ωX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) wr rX p| ≤ C) ∧
      EqOn rX rS (centreTriangle (c-η) c) ∧
      EqOn ωX ωS (centreTriangle (c-η) c) ∧
      EqOn φX φS (centreTriangle (c-η) c) ∧
      (∀ v ∈ Icc c (c+η), rX (c,v)=rCone v ∧
        ωX (c,v)=ωCone v ∧ φX (c,v)=φCone v) ∧
      ∀ r' ω' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle (c-η) c)
          (fun p => Real.exp (ω' p)) r' φ' →
        (∀ p ∈ centreTriangle (c-η) c, p.1 < p.2 → 0 < r' p) →
        (∀ t ∈ Icc (c-η) c, r' (t,t)=0 ∧
          partialV (centreTriangle (c-η) c) r' (t,t)=1/2 ∧
          ω' (t,t)=0 ∧ φ' (t,t)=a t) →
        bnc09QuadrantClass Λ c η r' ω' φ' →
        (∀ v ∈ Icc c (c+η), r' (c,v)=rCone v ∧
          ω' (c,v)=ωCone v ∧ φ' (c,v)=φCone v) →
        ∀ p ∈ bnc04Domain (c-η) c (c+η),
          r' p=rX p ∧ ω' p=ωX p ∧ φ' p=φX p)
    (hB : IsDoubleNullSolution 2 Λ (centreTriangle (c-η) c)
      (fun p => Real.exp (ωB p)) rB φB)
    (hpos : ∀ p ∈ centreTriangle (c-η) c, p.1 < p.2 → 0 < rB p)
    (hcen : ∀ t ∈ Icc (c-η) c, rB (t,t)=0 ∧
      partialV (centreTriangle (c-η) c) rB (t,t)=1/2 ∧
      ωB (t,t)=0 ∧ φB (t,t)=a t)
    (hQ : bnc09QuadrantClass Λ c η rB ωB φB)
    (hCone : ∀ v ∈ Icc c (c+η), rB (c,v)=rCone v ∧
      ωB (c,v)=ωCone v ∧ φB (c,v)=φCone v) :
    EqOn rB rX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn ωB ωX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn φB φX (bnc04Domain (c-η) c (c+η)) := by
  obtain ⟨_, hs, hw, _, er, ew, ef, hcone, hu⟩ := hBnc09RpLoc
  exact Bnc293.bnc09RpId_routeRlocClass_of_inputs
    ⟨hs, hw, le_rfl, er, ew, ef, hcone, hu⟩ hB hpos hcen hQ hCone

end CriticalCollapse.BnChainC
