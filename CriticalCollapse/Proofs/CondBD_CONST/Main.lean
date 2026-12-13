module

public import CriticalCollapse.Proofs.Skel.BD_CONST
public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.BD_K
public import CriticalCollapse.Proofs.Skel.BD_NPHI
import CriticalCollapse.Proofs.BdFam.Constants
import CriticalCollapse.Proofs.BdSmall2.BdSmall

@[expose] public section

namespace CriticalCollapse.Cond

open BdFam

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Assemble the common Bondi threshold and enlarge the three family bounds.
The audited target already takes the pointwise outputs of the family estimates
as premises. The predecessor parameters give the requested interface. -/
theorem BD_CONST_of_skel (h_BD_GBAR : Skel.BD_GBAR) (h_BD_K : Skel.BD_K)
    (h_BD_NPHI : Skel.BD_NPHI) : Skel.BD_CONST := by
  intro n hn Λ hΛ η hη KV κ₂ C₄ C₆ C₈ C₉ C₁₂ εR εS
    hKV hκ₂ hC₄ hC₆ hC₈ hC₉ hC₁₂ hεR hεS
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hExponent : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hFirst := (BdSmall2.bdSmall_supremum hExponent
    (Real.one_le_rpow hKV (by norm_num : 0 ≤ (1 / 2 : ℝ)))).1
  have hSecond := (BdSmall2.bdSmall_supremum
    (by positivity : 0 < η / (200 * (n : ℝ)))
    (one_le_mul_of_one_le_of_one_le hC₈ hKV)).1
  have hThird := (BdSmall2.bdSmall_supremum hExponent
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC₉ (by linarith : 1 ≤ κ₂ + 1)) hKV)).1
  have hFourth := (BdSmall2.bdSmall_supremum (by positivity : 0 < 1 / (n : ℝ)) hC₁₂).1
  have hPrime : 0 < epsilonBDPrime (n : ℝ) η KV κ₂ C₈ C₉ C₁₂ εR εS := by
    simp only [epsilonBDPrime, epsilonBD, lt_min_iff]
    exact ⟨⟨by norm_num, hFirst, hSecond, hThird, hFourth⟩, hεR, hεS⟩
  have hCoeffK : C₄ + c7 C₄ C₆ κ₂ + 1 ≤ cBD C₄ C₆ κ₂ := le_max_left _ _
  have hCoeffStrip : C₄ + 1 ≤ cBD C₄ C₆ κ₂ := le_max_right _ _
  have hCBD : 0 < cBD C₄ C₆ κ₂ := (by linarith : 0 < C₄ + 1).trans_le hCoeffStrip
  refine ⟨hCBD, hCoeffK, hCoeffStrip, hPrime, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  any_goals (solve | simp only [epsilonBDPrime, epsilonBD, min_le_iff, le_refl, true_or, or_true])
  intro ε hε uIn huIn V₀ hV₀ Ωb rb φb D₂ Ω₂ r₂ φ₂
  dsimp only
  intro hk hg hφ u hu
  have enlarge {a b : ℝ} (hab : a ≤ b) (p : ℝ) :
      a * ε * |u| ^ p ≤ b * ε * |u| ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hε.1.le)
      (Real.rpow_nonneg (abs_nonneg u) p)
  refine ⟨fun q => (hk u hu q).trans (enlarge hCoeffK _), ?_⟩
  intro V hV
  exact ⟨(hg u hu V hV).trans (enlarge hCoeffStrip _),
    (hφ u hu V hV).trans (enlarge hCoeffStrip _)⟩

end CriticalCollapse.Cond
