module

public import CriticalCollapse.Proofs.Skel.BD_CONST
public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.BD_K
public import CriticalCollapse.Proofs.Skel.RR_65_7

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BdFam Gt36 Rrx294

set_option autoImplicit false

/-- Assemble the Bondi differences on the zero ray with the corrected cutoff
and the common coefficient from BD-CONST. -/
theorem RR_65_7_of_skel (h_BD_CONST : Skel.BD_CONST) (h_BD_GBAR : Skel.BD_GBAR)
    (h_BD_K : Skel.BD_K) : Skel.RR_65_7 := by
  intro n hn Λ hΛ η hη KV hKV κ₂ hκ₂ C₄ hC₄ C₆ hC₆ C₈ hC₈ B hB Cr hCr
    εP₁ hεP₁ εP₄ hεP₄ εR hεR εS hεS c C₉ C₁₀ C₁₁ C₁₂ εBD' εRR
    uRR huRR ε hε uIn huIn hεIn
  have hB₀ := zero_le_one.trans hB
  have hCr₀ := zero_le_one.trans hCr
  have hKV₀ := zero_le_one.trans hKV
  have hC₉ : 1 ≤ C₉ := le_add_of_nonneg_right (by positivity)
  have hC₁₀ : 1 ≤ C₁₀ := le_add_of_nonneg_right (by positivity)
  have hC₁₁ : 1 ≤ C₁₁ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hC₁₀)
      (one_le_pow₀ (le_add_of_nonneg_right hκ₂))
  have hC₁₂ : 1 ≤ C₁₂ :=
    one_le_mul_of_one_le_of_one_le hC₁₁
      ((hKV.trans (le_add_of_nonneg_right (by positivity))).trans
        (le_add_of_nonneg_right (by positivity)))
  obtain ⟨_, hCoeffK, hCoeffGbar, _, _, _, _, hCut16, hCutK₁, hCutK₂, hCutGbar, _⟩ :=
    h_BD_CONST n hn Λ hΛ η hη.1 KV κ₂ C₄ C₆ C₈ C₉ C₁₂ εR εS
      hKV hκ₂ hC₄.le hC₆ hC₈ hC₉ hC₁₂ hεR hεS
  have hεBD' : ε ≤ εBD' :=
    hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεK : ε ∈ Ioc 0 (min (1 / 16) (min
      (BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (KV ^ (1 / 2 : ℝ)))
      (BdSmall2.epsBarSup (η / (200 * (n : ℝ))) (C₈ * KV)))) :=
    ⟨hε.1, le_min (hεBD'.trans hCut16)
      (le_min (hεBD'.trans hCutK₁) (hεBD'.trans hCutK₂))⟩
  have hεGbar : ε ∈ Ioc 0 (min (1 / 16)
      (BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (C₉ * (κ₂ + 1) * KV))) :=
    ⟨hε.1, le_min (hεBD'.trans hCut16) (hεBD'.trans hCutGbar)⟩
  have huIn' : uIn ∈ Ico (-1 : ℝ) 0 :=
    ⟨(neg_le_neg huRR.2).trans huIn.1, huIn.2⟩
  intro V₀ hV₀ Ωb rb φb DB Dv Ω r φ I vε Vε χ Wε hSolB
    D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ hSol₂ hMap SB S₂ hSB hS₂ hWε hWidthV hWidthW
    f f₂ diff hSeamK hBoundsB hBounds₂ hSeamGbar hTransport hSlope hAtZero CBD
  have hK := h_BD_K n hn Λ hΛ η hη KV hKV κ₂ hκ₂ C₄ hC₄ C₆ hC₆ C₈ hC₈
    ε hεK uIn huIn' V₀ hV₀ Ωb rb φb D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂
    hWε hWidthV hWidthW hSeamK hTransport hSlope hAtZero
  have hGbar := h_BD_GBAR n hn Λ hΛ η hη.1.le KV hKV κ₂ hκ₂ C₄ hC₄ B hB Cr hCr
    ε hεGbar uIn huIn' V₀ hV₀ Ωb rb φb hSolB D₁ D₂ Ω₂ r₁ r₂ φ₂ hSol₂ hMap
    hSB hS₂ hWidthV hWidthW hBoundsB hBounds₂ hSeamGbar
  have hVZero : (0 : ℝ) ∈ Icc Vε 0 :=
    ⟨neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg vε) _), le_rfl⟩
  have hχZero : χ 0 = 0 := by simp only [χ, tildeV, intervalIntegral.integral_same]
  intro u hu
  have enlarge {a b : ℝ} (hab : a ≤ b) (p : ℝ) :
      a * ε * |u| ^ p ≤ b * ε * |u| ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hε.1.le)
      (Real.rpow_nonneg (abs_nonneg u) p)
  refine ⟨fun q => (hK u hu q).trans (enlarge hCoeffK _), ?_⟩
  have hg := hGbar u hu 0 hVZero
  change |bondiGammabar D₂ r₂ (u, χ 0) - bondiGammabar DB rb (u, 0)| ≤
    (C₄ + 1) * ε * |u| ^ (2 - η) at hg
  rw [hχZero] at hg
  exact hg.trans (enlarge hCoeffGbar _)

end CriticalCollapse.Cond
