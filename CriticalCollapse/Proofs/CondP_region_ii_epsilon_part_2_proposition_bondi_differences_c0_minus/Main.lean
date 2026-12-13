module

public import CriticalCollapse.Proofs.Skel.BD_CONST
public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.BD_K
public import CriticalCollapse.Proofs.Skel.BD_NPHI
public import CriticalCollapse.Proofs.Skel.RR_65_7
public import CriticalCollapse.Proofs.Skel.RR_F3b
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus

public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData Gt36 Rrx294 BdFam

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- RR-65-7 supplies the weighted families and γ̄ at the endpoint. For the
scalar family, BD-CONST supplies the cutoff and coefficient for restricting
RR-F3b to the zero ray. The signature retains the reviewed family predecessors. -/
theorem P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus_of_skel
    (h_BD_CONST : Skel.BD_CONST) (h_BD_GBAR : Skel.BD_GBAR) (h_BD_K : Skel.BD_K)
    (h_BD_NPHI : Skel.BD_NPHI) (h_RR_65_7 : Skel.RR_65_7) (h_RR_F3b : Skel.RR_F3b) :
    Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus := by
  intro n hn Λ hΛ η hη KV hKV κ₂ hκ₂ C₄ hC₄ C₆ hC₆ C₈ hC₈ B hB Cr hCr
    εP₁ hεP₁ εP₄ hεP₄ εR hεR εS hεS c C₉ C₁₀ C₁₁ C₁₂ εBD' εRR
    uRR huRR ε hε uIn huIn hεIn V₀ hV₀ Ωb rb φb DB Dv Ω r φ I vε Vε χ Wε
    hBg D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ hSol₂ hMaps SB S₂ hSB hS₂ hWε hWidth hRatio
    f f₂ diff hSeamK hMetricB hMetric₂ hSeamG hDec hSlope hAtZero hPowers hMixedB
    hScalar₂ hSeamN CBD
  have hEndpoint := h_RR_65_7 n hn Λ hΛ η hη KV hKV κ₂ hκ₂ C₄ hC₄ C₆ hC₆ C₈ hC₈
    B hB Cr hCr εP₁ hεP₁ εP₄ hεP₄ εR hεR εS hεS uRR huRR ε hε uIn huIn hεIn
    V₀ hV₀ Ωb rb φb hBg D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ hSol₂ hMaps hSB hS₂
    hWε hWidth hRatio hSeamK hMetricB hMetric₂ hSeamG hDec hSlope hAtZero
  have hC₉ : 1 ≤ C₉ := by
    dsimp only [C₉]
    exact le_add_of_nonneg_right (by positivity)
  have hC₁₀ : 1 ≤ C₁₀ := by
    dsimp only [C₁₀]
    exact le_add_of_nonneg_right (by positivity)
  have hC₁₁ : 1 ≤ C₁₁ := by
    dsimp only [C₁₁]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hC₁₀])
      (one_le_pow₀ (by linarith only [hκ₂]))
  have hC₁₂ : 1 ≤ C₁₂ := by
    dsimp only [C₁₂]
    exact one_le_mul_of_one_le_of_one_le hC₁₁
      (hKV.trans (by linarith only [show 0 ≤ 2 * KV ^ n by positivity,
        show 0 ≤ 4 * KV ^ (2 * n) by positivity]))
  obtain ⟨_, _, hCoeff, _, _, _, _, hCut₁₆, _, _, _, hCutN, _⟩ :=
    h_BD_CONST n hn Λ hΛ η hη.1 KV κ₂ C₄ C₆ C₈ C₉ C₁₂ εR εS
      hKV hκ₂ hC₄.le hC₆ hC₈ hC₉ hC₁₂ hεR hεS
  have hεBD' : ε ≤ εBD' := hε.2.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεN : ε ∈ Ioc 0 (min (1 / 16) (BdSmall2.epsBarSup (1 / (n : ℝ)) C₁₂)) :=
    ⟨hε.1, le_min (hεBD'.trans hCut₁₆) (hεBD'.trans hCutN)⟩
  have huIn' : uIn ∈ Ico (-1 : ℝ) 0 := ⟨(neg_le_neg huRR.2).trans huIn.1, huIn.2⟩
  have hScalarStrip := h_RR_F3b n hn Λ hΛ η hη.1.le KV hKV κ₂ hκ₂ C₄ hC₄ B hB Cr hCr
    ε hεN uIn huIn' V₀ hV₀ Ωb rb φb hBg D₁ D₂ Ω₂ φ₁ r₂ φ₂ hSol₂ hMaps hSB hS₂
    ⟨hWidth, hPowers.1, hPowers.2, hRatio⟩ hMixedB
    (fun p hp => ⟨(hMetric₂ p hp).1, (hMetric₂ p hp).2.1, hScalar₂ p hp⟩) hSeamN
  have hZero : (0 : ℝ) ∈ Icc Vε 0 := by
    refine ⟨?_, le_rfl⟩
    change -(|vε| ^ (1 / (2 * (n : ℝ)))) ≤ 0
    exact neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg vε) _)
  have hχ₀ : χ 0 = 0 := by simp [χ, tildeV]
  intro u hu
  obtain ⟨hK, hG⟩ := hEndpoint u hu
  have hN := hScalarStrip u hu 0 hZero
  change |partialU D₂ φ₂ (u, χ 0) - (1 - ε) * partialU DB φb (u, 0)| ≤
    (C₄ + 1) * ε * |u| ^ (1 - alphaC c - η) at hN
  rw [hχ₀] at hN
  exact ⟨hK, hG, hN.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoeff hε.1.le) (Real.rpow_nonneg (abs_nonneg u) _))⟩

end CriticalCollapse.Cond
