module

public import CriticalCollapse.Proofs.Skel.BN_21
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.P_r_double_null_difference_on_c0

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The fixed BN-21 interface supplies the radial chart and zero-edge estimate
as pointwise premises. The predecessor arguments give the requested signature. -/
theorem BN_21_of_skel
    (h_BN_10 : Skel.BN_10)
    (h_P_r_double_null_difference_on_c0 : Skel.P_r_double_null_difference_on_c0) :
    Skel.BN_21 := by
  unfold Skel.BN_21
  intro n hn Λ hΛ CE hCE uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg
    q κ κ₁ VSharp VFlat rIn μ hGap η hη Cc hCc εFam hεFam ε₃ T cut
    K r X hChart hRadius hDiff ε hε G Wc W₀
  have hεMember : ε ∈ Ioo 0 εFam := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨huc, hc0, hCut, hKmono, hKcont⟩ := hChart ε hεMember
  obtain ⟨hMargin, hRdiff, hRmono, hCentre⟩ := hRadius ε hεMember

  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκ : 0 < κ := by
    dsimp only [κ, kappaLN]
    have hAbsΛ : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := by
    dsimp only [κ₁]
    positivity
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hFlat : 0 < VFlat := by
    dsimp only [VFlat]
    positivity
  have hWidth : 0 < VSharp - VFlat := by
    dsimp only [VFlat]
    linarith
  have hAbs : 0 < |uIn| := abs_pos.mpr huIn.2.ne
  have hμ : 0 < μ := by
    dsimp only [μ]
    positivity

  -- The cutoff makes the zero-edge error at most half the background gap.
  have hεBound : ε ≤ ε₃ := hε.2.le.trans (min_le_right _ _)
  have hScaled : Cc * ε ≤ κ * VFlat * |uIn| ^ η / 8 := by
    change ε ≤ κ * VFlat * |uIn| ^ η / (8 * Cc) at hεBound
    have h := (le_div_iff₀ (by positivity : 0 < 8 * Cc)).mp hεBound
    linarith
  have hPow : |uIn| ^ η * |uIn| ^ (q + 2 - η) = |uIn| ^ (q + 2) := by
    rw [← Real.rpow_add hAbs]
    congr 1
    ring
  have hError : |r ε (uIn, K ε 0) - rbg (uIn, 0)| ≤
      κ * VFlat * |uIn| ^ (q + 2) / 8 := calc
    _ ≤ Cc * ε * |uIn| ^ (q + 2 - η) := hDiff ε hεMember
    _ ≤ (κ * VFlat * |uIn| ^ η / 8) * |uIn| ^ (q + 2 - η) :=
      mul_le_mul_of_nonneg_right hScaled (Real.rpow_pos_of_pos hAbs _).le
    _ = _ := by rw [div_mul_eq_mul_div, mul_assoc, hPow]
  have hGapPos : 0 < κ * VFlat * |uIn| ^ (q + 2) := by positivity
  have hW₀ : W₀ < 2 * rIn := by
    change 2 * r ε (uIn, K ε 0) < 2 * rIn
    linarith [(abs_le.mp hError).2]

  have hCutEnds : 0 ∈ Icc 0 (cut ε) ∧ cut ε ∈ Icc 0 (cut ε) :=
    ⟨left_mem_Icc.mpr hCut.1, right_mem_Icc.mpr hCut.1⟩
  have hK₀X : K ε 0 ≤ X ε := hKmono.monotoneOn hCutEnds.1 hCutEnds.2 hCut.1
  have h0X : uIn ≤ X ε := huc.le.trans (hc0.le.trans hK₀X)
  have hcMem : Elem.uEps ε ∈ Icc uIn (X ε) := ⟨huc.le, hc0.le.trans hK₀X⟩
  have hK₀Mem : K ε 0 ∈ Icc uIn (X ε) := ⟨huc.le.trans hc0.le, hK₀X⟩
  have hWc : 0 < Wc := by
    have h := hRmono (left_mem_Icc.mpr h0X) hcMem huc
    rw [hCentre] at h
    exact mul_pos (by norm_num) h
  have hWc₀ : Wc < W₀ := mul_lt_mul_of_pos_left (hRmono hcMem hK₀Mem hc0) (by norm_num)
  have hTop : 2 * rIn ≤ G (X ε) := by
    change 2 * rIn ≤ 2 * r ε (uIn, X ε)
    linarith

  have hKmaps : MapsTo (K ε) (Icc 0 (cut ε)) (Icc uIn (X ε)) := by
    intro V hV
    exact ⟨hK₀Mem.1.trans (hKmono.monotoneOn hCutEnds.1 hV hV.1),
      hKmono.monotoneOn hV hCutEnds.2 hV.2⟩
  have hGcont : ContinuousOn G (Icc uIn (X ε)) :=
    continuousOn_const.mul hRdiff.continuousOn
  have hFcont : ContinuousOn (fun V => G (K ε V)) (Icc 0 (cut ε)) :=
    hGcont.comp hKcont hKmaps
  refine ⟨⟨hWc, hWc₀, hW₀⟩, ?_, ?_⟩
  · intro t ht htc
    exact ⟨htc.le, le_rfl, ht.2.trans hTop⟩
  · apply Set.ext
    intro p
    constructor
    · rintro ⟨t, ht, rfl, V, hV, hVt⟩
      refine ⟨rfl, ?_, ht.2⟩
      rw [← hVt]
      exact mul_le_mul_of_nonneg_left
        (hRmono.monotoneOn hK₀Mem (hKmaps hV) (hKmono.monotoneOn hCutEnds.1 hV hV.1))
        (by norm_num)
    · rintro ⟨hp, hlo, hhi⟩
      have ht : p.1 ∈ Icc 0 (2 * rIn) := ⟨(hWc.trans hWc₀).le.trans hlo, hhi⟩
      have hRange : p.1 ∈ Icc W₀ (G (X ε)) := ⟨hlo, hhi.trans hTop⟩
      obtain ⟨V, hV, hVt⟩ := intermediate_value_Icc hCut.1 hFcont hRange
      exact ⟨p.1, ht, Prod.ext rfl hp.symm, V, hV, hVt⟩

end CriticalCollapse.Cond
