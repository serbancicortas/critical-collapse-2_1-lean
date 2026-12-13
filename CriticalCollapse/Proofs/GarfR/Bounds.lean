module

public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section

namespace CriticalCollapse.GarfR

open GarfExact

/-- Graph node P:garfinkle-approximation-proposition#bounds-from-explicit-formulas
(arXiv v1 L.1083-1087; GARF-CLOSE L270-L304): the eight printed inequalities,
with constant one simultaneously for every point of D0 and the whole source parameter range. -/
theorem garfinkleApproximationProposition_boundsFromExplicitFormulas (c : ℝ) (hc : 3/4 ≤ c^2 ∧ c^2 < 1)
    {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialU D0 (phi c) p| ≤ |p.1|^(-1:ℝ) ∧
    |partialV D0 (phi c) p| ≤ |p.1*p.2|^(-(1:ℝ)/2) ∧
    |partialU D0 (partialV D0 (phi c)) p| ≤
      |p.1|^(-(3:ℝ)/2) * |p.2|^(-(1:ℝ)/2) ∧
    |partialV D0 (partialV D0 (phi c)) p| ≤
      |p.1|^(-(1:ℝ)/2) * |p.2|^(-(3:ℝ)/2) ∧
    |partialU D0 (partialV D0 (partialV D0 (phi c))) p| ≤
      |p.1*p.2|^(-(3:ℝ)/2) ∧
    |partialV D0 (partialV D0 (partialV D0 (phi c))) p| ≤
      |p.1|^(-(1:ℝ)/2) * |p.2|^(-(5:ℝ)/2) ∧
    |partialV D0 (fun q => Real.log (lapse c q)) p| ≤ |p.2|^(-1:ℝ) ∧
    |partialV D0 (partialV D0 (fun q => Real.log (lapse c q))) p| ≤ |p.2|^(-2:ℝ) := by
  apply GarfEight.garfEight_sourceBounds c
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (c - 1), sq_nonneg (c + 1), hc.2]
  · exact hp

end CriticalCollapse.GarfR
