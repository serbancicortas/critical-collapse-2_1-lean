module

public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.B05274.Root

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Bnc181 CentreExt B03265

/-- Graph node BNC09-Rp-ID/route-rloc-class:
the actual backward member lies in the stated uniqueness class. The named
predecessor hypothesis states all the R'-LOC conclusions directly for its
chosen solution: C³/C⁴ regularity, uniform bound, left-triangle identification,
prescribed cone data, and uniqueness. No stronger regularity of B is assumed. -/
theorem bnc09RpId_routeRlocClass_of_inputs
    {Λ c η C : ℝ} {a : ℝ → ℝ}
    {rX ωX φX rS ωS φS rB ωB φB : ℝ × ℝ → ℝ}
    {rCone ωCone φCone : ℝ → ℝ}
    (hBnc09RpLoc :
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-η) c (c+η))
        (fun p => Real.exp (ωX p)) rX φX ∧
      ContDiffOn ℝ 3 ωX (bnc04Domain (c-η) c (c+η)) ∧
      Inv.fieldCkNorm 3 (bnc09Quadrant c η) φX+
        Inv.fieldCkNorm 3 (bnc09Quadrant c η) ωX+
        Inv.fieldCkNorm 4 (bnc09Quadrant c η) rX ≤ C ∧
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
  obtain ⟨_,_,_,_,_,_,_,huniq⟩ := hBnc09RpLoc
  have he := huniq rB ωB φB hB hpos hcen hQ hCone
  exact ⟨fun p hp => (he p hp).1, fun p hp => (he p hp).2.1,
    fun p hp => (he p hp).2.2⟩

end CriticalCollapse.Bnc293
