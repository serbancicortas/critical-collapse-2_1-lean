module

public import CriticalCollapse.Proofs.Ria279.HigherSourceSetup

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276
open scoped ContDiff

/-- Graph node P:main-proposition-region-i#jets-and-smoothness,
qualitative higher-input export (arXiv v1 L.1177–1181): all fields are
smooth within frozen Region I, with a uniform cutoff before uIn. -/
theorem regionI_higherSmoothness5 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
    HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
    ContDiffOn ℝ ∞ Ω (regionI c Λ uIn) ∧
    ContDiffOn ℝ ∞ r (regionI c Λ uIn) ∧ ContDiffOn ℝ ∞ φ (regionI c Λ uIn) := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  refine ⟨bootstrapThreshold Λ (c^2) K,riaBc_threshold_positive hΛ hc hc1 hK,?_⟩
  intro uIn huIn Ω r φ hs hdata
  have heD : regionI c Λ uIn = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  rw [heD] at hs hdata ⊢
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1]
  have hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have H := regionI_jetsAndSmoothness hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  exact ⟨H.1,H.2.1,H.2.2.1⟩

end CriticalCollapse.Ria279
