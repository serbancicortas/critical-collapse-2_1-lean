module

public import CriticalCollapse.Proofs.Rij276.Jets
public import CriticalCollapse.Proofs.Riabc272.GlobalBounds

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 DoubleNull
open scoped ContDiff

/-- Graph node P:main-proposition-region-i#jets-and-smoothness
(arXiv v1 L.1177–1181), existence form: the RIA-BC centre-data solution exists
and has all three smooth fields and the exact centre difference jets.
All constants and the small-data threshold are fixed before the fields. -/
theorem regionI_jetsAndSmoothness_exists {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ ∧
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ ∧
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) ∧
      ContDiffOn ℝ ∞ Ω (regionK (c^2) K uIn) ∧
      ContDiffOn ℝ ∞ r (regionK (c^2) K uIn) ∧
      ContDiffOn ℝ ∞ φ (regionK (c^2) K uIn) ∧
      (∀ t ∈ Ico uIn 0, ∀ i j : ℕ, i+j ≤ 2 →
        (partialU (regionK (c^2) K uIn))^[i]
          ((partialV (regionK (c^2) K uIn))^[j] (fun q => r q-garfinkleR q)) (t,t) = 0) ∧
      (∀ t ∈ Ico uIn 0, ∀ i j : ℕ, i+j ≤ 3 →
        (partialU (regionK (c^2) K uIn))^[i]
          ((partialV (regionK (c^2) K uIn))^[j] (fun q => φ q-garfinklePhi c q)) (t,t) = 0) := by
  obtain ⟨Ω,r,φ,hs,hpos,hcentre,_⟩ := riaBc_exists_unique hΛ hc hc1 hK huIn hcut
  exact ⟨Ω,r,φ,hs,riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre,
    hpos,regionI_jetsAndSmoothness hΛ hc hc1 hK huIn hcut hs hpos hcentre⟩

end CriticalCollapse.Rij276
