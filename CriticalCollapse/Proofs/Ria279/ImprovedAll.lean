module

public import CriticalCollapse.Proofs.Ria279.ImprovedLapse

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c1-improved-r-weights
(arXiv v1 L.1213–1223): all seven source clauses in node order, including
the two lapse estimates, both scalar minima and fifth-order energy.
The common constant and cutoff precede the initial time and solution. -/
theorem mainPropositionRegionI_c1_improvedRWeights (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let f := fun q => φ q-garfinklePhi c q
    let L := fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |f p| ≤ Q*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialU D f p| ≤ Q*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialV D f p| ≤ Q*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU D (partialV D f) p| ≤ Q*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialV D L p| ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
      |Ω p-garfinkleOmega2 c p| ≤ Q*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) ∧
      energy D f p ≤ Q*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 := by
  obtain ⟨S,hS,US,hUS,H⟩ := mainPropositionRegionI_improvedScalarWeights c Λ hΛ hc hc1
  obtain ⟨B,hB,UB,hUB,J⟩ := mainPropositionRegionI_improvedLapseWeights c Λ hΛ hc hc1
  let Q := max S B
  let U := min US UB
  have hQ : 0 < Q := hS.trans_le (le_max_left _ _)
  have hU : 0 < U := lt_min hUS hUB
  refine ⟨Q,hQ,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata f L p hp
  have huS : uIn ∈ Ico (-US) 0 := ⟨by have hh := min_le_left US UB; linarith only [huIn.1,hh],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by have hh := min_le_right US UB; linarith only [huIn.1,hh],huIn.2⟩
  have h := H uIn huS Ω r φ hs hdata p hp
  have j := J uIn huB Ω r φ hs hdata p hp
  have hr := (hdata.1 p hp).1
  have scale {a w : ℝ} (hw : 0 ≤ w) (ha : a ≤ S*w) : a ≤ Q*w :=
    ha.trans (mul_le_mul_of_nonneg_right (le_max_left S B) hw)
  have scaleB {a w : ℝ} (hw : 0 ≤ w) (ha : a ≤ B*w) : a ≤ Q*w :=
    ha.trans (mul_le_mul_of_nonneg_right (le_max_right S B) hw)
  refine ⟨scale (by positivity) h.2.1,scale (by positivity) h.2.2.1,?_,?_,?_,?_,?_⟩
  · have hh := scale (show 0 ≤ (r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) by positivity)
      (show |partialV D f p| ≤ S*((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) from by
        nlinarith only [h.2.2.2.1])
    nlinarith only [hh]
  · have hh := scale (show 0 ≤ r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) by positivity)
      (show |partialU D (partialV D f) p| ≤ S*(r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) from by
        nlinarith only [h.2.2.2.2])
    nlinarith only [hh]
  · have hh := scaleB (show 0 ≤ r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) by positivity)
      (show |partialV D L p| ≤ B*(r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2))) from by nlinarith only [j.1])
    nlinarith only [hh]
  · have hh := scaleB (show 0 ≤ r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) by positivity)
      (show |Ω p-garfinkleOmega2 c p| ≤ B*(r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2))) from by nlinarith only [j.2])
    nlinarith only [hh]
  · have hh := scale (show 0 ≤ (r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 by positivity)
      (show energy D f p ≤ S*((r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2) from by nlinarith only [h.1])
    nlinarith only [hh]

end CriticalCollapse.Ria279
