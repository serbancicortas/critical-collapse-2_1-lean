module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.GoursatMap

@[expose] public section

/-!
# Ball invariance and Bielecki contraction for the Goursat map

Graph node GT-10#bielecki-contraction ( GT-10 (iii),
L.338-350). For `a = |u₁ - u₀| ≤ a_*` the map `Φ` sends the ball `𝔅` into itself
(`goursatMap_inBall`) and contracts by `1/2` in the weighted norm
`max(Θ sup|ΔX|, sup e^{-L|v-v₀|}|ΔA|, Θ sup|ΔB|)` (`goursatMap_contract`).
-/

namespace CriticalCollapse
namespace Goursat

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Generic helpers -/

lemma le_mul_exp_of_exp_neg_mul_le {x y M : ℝ} (h : Real.exp (-x) * y ≤ M) :
    y ≤ M * Real.exp x := by
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  calc y = Real.exp x * (Real.exp (-x) * y) := by rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp x * M := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    _ = M * Real.exp x := mul_comm _ _

lemma exp_neg_mul_affine_le {x c₁ c₂ : ℝ} (hx : 0 ≤ x) (hc₁ : 0 ≤ c₁) :
    Real.exp (-x) * (c₁ + c₂ * Real.exp x) ≤ c₁ + c₂ := by
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have : Real.exp (-x) * (c₁ + c₂ * Real.exp x) = Real.exp (-x) * c₁ + c₂ := by
    rw [mul_add, mul_comm c₂, ← mul_assoc, he, one_mul]
  rw [this]
  have : Real.exp (-x) * c₁ ≤ 1 * c₁ := mul_le_mul_of_nonneg_right h1 hc₁
  linarith

lemma norm_double_integral_le {H : ℝ × ℝ → E} {u₀ u v₀ v C : ℝ}
    (h : ∀ x ∈ uIcc u₀ u, ∀ y ∈ uIcc v₀ v, ‖H (x, y)‖ ≤ C) :
    ‖∫ x in u₀..u, ∫ y in v₀..v, H (x, y)‖ ≤ C * |v - v₀| * |u - u₀| :=
  norm_integral_le_of_norm_le_const fun x hx =>
    norm_integral_le_of_norm_le_const fun y hy =>
      h x (uIoc_subset_uIcc hx) y (uIoc_subset_uIcc hy)

lemma double_integral_sub {H H' : ℝ × ℝ → E} (hH : Continuous H) (hH' : Continuous H')
    (u₀ u v₀ v : ℝ) :
    (∫ x in u₀..u, ∫ y in v₀..v, H (x, y)) - ∫ x in u₀..u, ∫ y in v₀..v, H' (x, y) =
      ∫ x in u₀..u, ∫ y in v₀..v, (H (x, y) - H' (x, y)) := by
  rw [← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun x _ => ?_
    rw [intervalIntegral.integral_sub]
    · exact (hH.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _
    · exact (hH'.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _
  · apply Continuous.intervalIntegrable
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => H (x, y)) (hH.comp (by fun_prop)) _ _
  · apply Continuous.intervalIntegrable
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => H' (x, y)) (hH'.comp (by fun_prop)) _ _

lemma line_integral_sub_u {H H' : ℝ × ℝ → E} (hH : Continuous H) (hH' : Continuous H')
    (u₀ u v : ℝ) :
    (∫ x in u₀..u, H (x, v)) - ∫ x in u₀..u, H' (x, v) = ∫ x in u₀..u, (H (x, v) - H' (x, v)) :=
  (intervalIntegral.integral_sub
    ((hH.comp (by fun_prop : Continuous fun x : ℝ => (x, v))).intervalIntegrable _ _)
    ((hH'.comp (by fun_prop : Continuous fun x : ℝ => (x, v))).intervalIntegrable _ _)).symm

lemma line_integral_sub_v {H H' : ℝ × ℝ → E} (hH : Continuous H) (hH' : Continuous H')
    (u v₀ v : ℝ) :
    (∫ y in v₀..v, H (u, y)) - ∫ y in v₀..v, H' (u, y) = ∫ y in v₀..v, (H (u, y) - H' (u, y)) :=
  (intervalIntegral.integral_sub
    ((hH.comp (by fun_prop : Continuous fun y : ℝ => (u, y))).intervalIntegrable _ _)
    ((hH'.comp (by fun_prop : Continuous fun y : ℝ => (u, y))).intervalIntegrable _ _)).symm

/-! ### The estimates -/

section estimates

variable {u₀ u₁ v₀ v₁ η K D bb : ℝ} {XB XB' XL XL' : ℝ → E} {G : E × E × E → E}

omit [NormedSpace ℝ E] in
/-- Pointwise bound of the integrand on the ball: `|G(Y)| ≤ K + K M e^{L|v-v₀|}`. -/
lemma norm_G_le_of_inBall (hG : GoursatStructure v₀ v₁ XL XL' η K G) (hK : 0 ≤ K) {L M : ℝ}
    {Y : ℝ × ℝ → E × E × E} (hball : InGoursatBall u₀ u₁ v₀ v₁ XL XL' η L M Y) {q : ℝ × ℝ}
    (hq : q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :
    ‖G (Y q)‖ ≤ K + K * M * Real.exp (L * |q.2 - v₀|) := by
  have h1 := hG.bound q.2 hq.2 (Y q) (hball q hq).1
  have h2 := le_mul_exp_of_exp_neg_mul_le (hball q hq).2
  calc ‖G (Y q)‖ ≤ K * (1 + ‖(Y q).2.1‖) := h1
    _ ≤ K * (1 + M * Real.exp (L * |q.2 - v₀|)) := by gcongr
    _ = _ := by ring

omit [NormedSpace ℝ E] in
/-- On the ball, `|G(Y)| ≤ P = K(1 + M e^{L b})`. -/
lemma norm_G_le_gP (hG : GoursatStructure v₀ v₁ XL XL' η K G) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hbb : |v₁ - v₀| ≤ bb) {Y : ℝ × ℝ → E × E × E}
    (hball : InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb) Y) {q : ℝ × ℝ}
    (hq : q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) : ‖G (Y q)‖ ≤ gP K D bb := by
  have hb0 : 0 ≤ bb := (abs_nonneg _).trans hbb
  refine (norm_G_le_of_inBall hG hK hball hq).trans ?_
  have hM := gM_pos hK hD hb0
  have hL := gL_pos hK
  have hq2 : |q.2 - v₀| ≤ bb := (abs_sub_le_of_mem_uIcc hq.2).trans hbb
  have : Real.exp (gL K * |q.2 - v₀|) ≤ Real.exp (gL K * bb) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq2 hL.le)
  unfold gP
  have : K * gM K D bb * Real.exp (gL K * |q.2 - v₀|) ≤ K * gM K D bb * Real.exp (gL K * bb) :=
    mul_le_mul_of_nonneg_left this (by positivity)
  nlinarith

/-- **Ball invariance** (GT-10 (iii), L.343-347): for `|u₁ - u₀| ≤ a_*`, `Φ(𝔅) ⊆ 𝔅`. -/
theorem goursatMap_inBall (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    (hG : GoursatStructure v₀ v₁ XL XL' η K G) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hbb : |v₁ - v₀| ≤ bb) (ha : |u₁ - u₀| ≤ aStarCore η K D bb) {Y : ℝ × ℝ → E × E × E}
    (hball : InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb) Y) :
    InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb)
      (goursatMap u₀ v₀ XB XB' XL XL' G Y) := by
  have hb0 : 0 ≤ bb := (abs_nonneg _).trans hbb
  have hP := gP_nonneg hK hD hb0
  have hM := gM_pos hK hD hb0
  have hL := gL_pos hK
  have hsmall := aStarCore_inv (abs_nonneg _) ha hK hD hb0
  set a := |u₁ - u₀|
  intro p hp
  obtain ⟨hpu, hpv⟩ := hp
  have hua : |p.1 - u₀| ≤ a := abs_sub_le_of_mem_uIcc hpu
  have hvb : |p.2 - v₀| ≤ bb := (abs_sub_le_of_mem_uIcc hpv).trans hbb
  have hGP : ∀ x ∈ uIcc u₀ p.1, ∀ y ∈ uIcc v₀ p.2, ‖G (Y (x, y))‖ ≤ gP K D bb :=
    fun x hx y hy => norm_G_le_gP hG hK hD hbb hball
      ⟨mem_uIcc_of_mem_uIcc_left hpu hx, mem_uIcc_of_mem_uIcc_left hpv hy⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the `X` component
    simp only [goursatMap]
    have e1 : XB p.1 + XL p.2 - XL v₀ + (∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y))) - XL p.2 =
        (XB p.1 - XB u₀) + ∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y)) := by
      rw [hdat.corner]; abel
    rw [e1]
    have hmv : ‖XB p.1 - XB u₀‖ ≤ D * ‖p.1 - u₀‖ :=
      (convex_uIcc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le hdat.derivB
        hdat.boundB' left_mem_uIcc hpu
    rw [Real.norm_eq_abs] at hmv
    have hint := norm_double_integral_le (H := fun q => G (Y q)) hGP
    have h1 : D * |p.1 - u₀| ≤ D * a := mul_le_mul_of_nonneg_left hua hD
    have h2 : gP K D bb * |p.2 - v₀| * |p.1 - u₀| ≤ gP K D bb * bb * a :=
      mul_le_mul (mul_le_mul_of_nonneg_left hvb hP) hua (abs_nonneg _) (by positivity)
    calc _ ≤ ‖XB p.1 - XB u₀‖ + ‖∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y))‖ := norm_add_le _ _
      _ ≤ D * a + gP K D bb * bb * a := by linarith
      _ ≤ η := by
          have : 0 ≤ a * gP K D bb := mul_nonneg (abs_nonneg _) hP
          have e : D * a + gP K D bb * bb * a = a * D + a * bb * gP K D bb := by ring
          linarith
  · -- the `B` component
    simp only [goursatMap]
    rw [add_sub_cancel_left]
    have hint : ‖∫ x in u₀..p.1, G (Y (x, p.2))‖ ≤ gP K D bb * |p.1 - u₀| :=
      norm_integral_le_of_norm_le_const fun x hx =>
        hGP x (uIoc_subset_uIcc hx) p.2 right_mem_uIcc
    have : gP K D bb * |p.1 - u₀| ≤ gP K D bb * a := mul_le_mul_of_nonneg_left hua hP
    nlinarith [mul_nonneg (abs_nonneg (u₁ - u₀)) hD, mul_nonneg (mul_nonneg
      (abs_nonneg (u₁ - u₀)) hb0) hP]
  · -- the weighted `A` component
    simp only [goursatMap]
    have hGexp : ∀ y ∈ uIcc v₀ p.2, ‖G (Y (p.1, y))‖ ≤
        K + K * gM K D bb * Real.exp (gL K * |y - v₀|) := fun y hy =>
      norm_G_le_of_inBall hG hK hball ⟨hpu, mem_uIcc_of_mem_uIcc_left hpv hy⟩
    have hint := norm_integral_le_affine_exp hL hK (by positivity) hGexp
    have hB' := hdat.boundB' p.1 hpu
    have hnorm : ‖XB' p.1 + ∫ y in v₀..p.2, G (Y (p.1, y))‖ ≤
        (D + K * |p.2 - v₀|) + (K * gM K D bb / gL K) * Real.exp (gL K * |p.2 - v₀|) := by
      refine (norm_add_le _ _).trans ?_
      have : K * gM K D bb * (Real.exp (gL K * |p.2 - v₀|) / gL K) =
          (K * gM K D bb / gL K) * Real.exp (gL K * |p.2 - v₀|) := by ring
      linarith
    have hx0 : 0 ≤ gL K * |p.2 - v₀| := by positivity
    have hstep := exp_neg_mul_affine_le (c₂ := K * gM K D bb / gL K) hx0
      (by positivity : 0 ≤ D + K * |p.2 - v₀|)
    have hKL : K * gM K D bb / gL K ≤ gM K D bb / 4 := by
      rw [div_le_div_iff₀ hL (by norm_num)]
      unfold gL; nlinarith
    have hDK : D + K * |p.2 - v₀| ≤ D + K * bb := by
      have := mul_le_mul_of_nonneg_left hvb hK; linarith
    calc Real.exp (-(gL K * |p.2 - v₀|)) * ‖XB' p.1 + ∫ y in v₀..p.2, G (Y (p.1, y))‖
        ≤ Real.exp (-(gL K * |p.2 - v₀|)) * ((D + K * |p.2 - v₀|) +
            (K * gM K D bb / gL K) * Real.exp (gL K * |p.2 - v₀|)) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ ≤ (D + K * |p.2 - v₀|) + K * gM K D bb / gL K := hstep
      _ ≤ gM K D bb := by
          have : 0 ≤ K * bb := mul_nonneg hK hb0
          unfold gM at hKL ⊢; linarith

/-- **Contraction** (GT-10 (iii), L.347-350): for `|u₁ - u₀| ≤ a_*`, if two continuous elements
`Y, Y'` of the ball (with values in the `(X, B)` part of the ball everywhere) satisfy
`Θ|ΔX| ≤ ν`, `e^{-L|v-v₀|}|ΔA| ≤ ν`, `Θ|ΔB| ≤ ν` on `Q`, then their images satisfy the same
bounds with `ν/2`. -/
theorem goursatMap_contract (hG : GoursatStructure v₀ v₁ XL XL' η K G) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hbb : |v₁ - v₀| ≤ bb) (ha : |u₁ - u₀| ≤ aStarCore η K D bb)
    {Y Y' : ℝ × ℝ → E × E × E} (hY : Continuous Y) (hY' : Continuous Y')
    (hrange : ∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' η t (Y p))
    (hrange' : ∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' η t (Y' p))
    (hball : InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb) Y)
    (hball' : InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb) Y')
    {ν : ℝ} (hν : 0 ≤ ν)
    (hdiff : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      gTheta K D bb * ‖(Y p).1 - (Y' p).1‖ ≤ ν ∧
      Real.exp (-(gL K * |p.2 - v₀|)) * ‖(Y p).2.1 - (Y' p).2.1‖ ≤ ν ∧
      gTheta K D bb * ‖(Y p).2.2 - (Y' p).2.2‖ ≤ ν) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      gTheta K D bb * ‖(goursatMap u₀ v₀ XB XB' XL XL' G Y p).1 -
        (goursatMap u₀ v₀ XB XB' XL XL' G Y' p).1‖ ≤ ν / 2 ∧
      Real.exp (-(gL K * |p.2 - v₀|)) * ‖(goursatMap u₀ v₀ XB XB' XL XL' G Y p).2.1 -
        (goursatMap u₀ v₀ XB XB' XL XL' G Y' p).2.1‖ ≤ ν / 2 ∧
      gTheta K D bb * ‖(goursatMap u₀ v₀ XB XB' XL XL' G Y p).2.2 -
        (goursatMap u₀ v₀ XB XB' XL XL' G Y' p).2.2‖ ≤ ν / 2 := by
  have hb0 : 0 ≤ bb := (abs_nonneg _).trans hbb
  have hM := gM_pos hK hD hb0
  have hL := gL_pos hK
  have hT := gTheta_pos hK hD hb0
  have hC := gC_nonneg hK hD hb0
  have hsmall := aStarCore_contr (abs_nonneg _) ha hK hD hb0
  set a := |u₁ - u₀|
  set L := gL K
  set M := gM K D bb
  set Θ := gTheta K D bb
  set EL := Real.exp (L * bb)
  set δ := ν / Θ with hδ_def
  have hδΘ : Θ * δ = ν := by rw [hδ_def]; field_simp
  have hδ : 0 ≤ δ := div_nonneg hν hT.le
  have hH := continuous_comp_of_range hG hY hrange
  have hH' := continuous_comp_of_range hG hY' hrange'
  -- pointwise Lipschitz bound of the integrand difference
  have hdH : ∀ q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      ‖G (Y q) - G (Y' q)‖ ≤ 2 * K * δ + (2 * K * M * δ + K * ν) * Real.exp (L * |q.2 - v₀|) := by
    intro q hq
    have hl := hG.lip q.2 hq.2 (Y q) (Y' q) (hball q hq).1 (hball' q hq).1
    obtain ⟨d1, d2, d3⟩ := hdiff q hq
    have hX : ‖(Y q).1 - (Y' q).1‖ ≤ δ := by
      rw [← hδΘ] at d1; exact le_of_mul_le_mul_left d1 hT
    have hB : ‖(Y q).2.2 - (Y' q).2.2‖ ≤ δ := by
      rw [← hδΘ] at d3; exact le_of_mul_le_mul_left d3 hT
    have hA : ‖(Y q).2.1 - (Y' q).2.1‖ ≤ ν * Real.exp (L * |q.2 - v₀|) :=
      le_mul_exp_of_exp_neg_mul_le d2
    have hA0 : ‖(Y q).2.1‖ ≤ M * Real.exp (L * |q.2 - v₀|) :=
      le_mul_exp_of_exp_neg_mul_le (hball q hq).2
    have he : 0 ≤ Real.exp (L * |q.2 - v₀|) := (Real.exp_pos _).le
    calc _ ≤ K * (1 + ‖(Y q).2.1‖) * (‖(Y q).1 - (Y' q).1‖ + ‖(Y q).2.2 - (Y' q).2.2‖) +
          K * ‖(Y q).2.1 - (Y' q).2.1‖ := hl
      _ ≤ K * (1 + M * Real.exp (L * |q.2 - v₀|)) * (δ + δ) +
          K * (ν * Real.exp (L * |q.2 - v₀|)) := by gcongr
      _ = _ := by ring
  have hEL : ∀ q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, Real.exp (L * |q.2 - v₀|) ≤ EL := by
    intro q hq
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((abs_sub_le_of_mem_uIcc hq.2).trans hbb) hL.le)
  have hEL1 : 1 ≤ EL := Real.one_le_exp (by positivity)
  -- uniform bound of the integrand difference
  have hdHC : ∀ q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      ‖G (Y q) - G (Y' q)‖ ≤ gC K D bb * (δ + ν) := by
    intro q hq
    refine (hdH q hq).trans ?_
    have h1 : (2 * K * M * δ + K * ν) * Real.exp (L * |q.2 - v₀|) ≤
        (2 * K * M * δ + K * ν) * EL := mul_le_mul_of_nonneg_left (hEL q hq) (by positivity)
    have h2 : 2 * K * δ + (2 * K * M * δ + K * ν) * EL ≤ gC K D bb * (δ + ν) := by
      unfold gC
      have : 0 ≤ K * δ * EL := by positivity
      have : 0 ≤ K * ν := by positivity
      have : 0 ≤ K * M * ν * EL := by positivity
      have : 0 ≤ K * ν * EL := by positivity
      nlinarith
    linarith
  have hkey : gC K D bb * (δ + ν) * Θ = gC K D bb * (1 + Θ) * ν := by
    rw [← hδΘ]; ring
  intro p hp
  obtain ⟨hpu, hpv⟩ := hp
  have hua : |p.1 - u₀| ≤ a := abs_sub_le_of_mem_uIcc hpu
  have hvb : |p.2 - v₀| ≤ bb := (abs_sub_le_of_mem_uIcc hpv).trans hbb
  have hsub : ∀ x ∈ uIcc u₀ p.1, ∀ y ∈ uIcc v₀ p.2, (x, y) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ :=
    fun x hx y hy => ⟨mem_uIcc_of_mem_uIcc_left hpu hx, mem_uIcc_of_mem_uIcc_left hpv hy⟩
  have hX0 : 0 ≤ gC K D bb * (1 + Θ) := mul_nonneg hC (by linarith)
  have haX : 0 ≤ a * (gC K D bb * (1 + Θ)) := mul_nonneg (abs_nonneg _) hX0
  have habX : 0 ≤ a * bb * (gC K D bb * (1 + Θ)) := mul_nonneg (mul_nonneg (abs_nonneg _) hb0) hX0
  have hsplit : a * (1 + bb) * gC K D bb * (1 + Θ) =
      a * (gC K D bb * (1 + Θ)) + a * bb * (gC K D bb * (1 + Θ)) := by ring
  have hCνa : gC K D bb * (1 + Θ) * ν * (bb * a) ≤ ν / 2 := by
    have h1 : a * bb * (gC K D bb * (1 + Θ)) ≤ 1 / 2 := by linarith
    calc gC K D bb * (1 + Θ) * ν * (bb * a) = ν * (a * bb * (gC K D bb * (1 + Θ))) := by ring
      _ ≤ ν * (1 / 2) := mul_le_mul_of_nonneg_left h1 hν
      _ = ν / 2 := by ring
  have hCνa' : gC K D bb * (1 + Θ) * ν * a ≤ ν / 2 := by
    have h1 : a * (gC K D bb * (1 + Θ)) ≤ 1 / 2 := by linarith
    calc gC K D bb * (1 + Θ) * ν * a = ν * (a * (gC K D bb * (1 + Θ))) := by ring
      _ ≤ ν * (1 / 2) := mul_le_mul_of_nonneg_left h1 hν
      _ = ν / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- `X`
    simp only [goursatMap]
    have e1 : XB p.1 + XL p.2 - XL v₀ + (∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y))) -
        (XB p.1 + XL p.2 - XL v₀ + ∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y' (x, y))) =
        (∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y))) -
          ∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y' (x, y)) := by abel
    rw [e1, double_integral_sub (H := fun q => G (Y q)) (H' := fun q => G (Y' q)) hH hH']
    have hint := norm_double_integral_le (H := fun q => G (Y q) - G (Y' q))
      (C := gC K D bb * (δ + ν)) fun x hx y hy => hdHC _ (hsub x hx y hy)
    have h0 : 0 ≤ gC K D bb * (δ + ν) := by positivity
    have h2 : gC K D bb * (δ + ν) * |p.2 - v₀| * |p.1 - u₀| ≤ gC K D bb * (δ + ν) * (bb * a) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul hvb hua (abs_nonneg _) hb0) h0
    calc Θ * ‖_‖ ≤ Θ * (gC K D bb * (δ + ν) * (bb * a)) :=
          mul_le_mul_of_nonneg_left (hint.trans h2) hT.le
      _ = gC K D bb * (1 + Θ) * ν * (bb * a) := by rw [← hkey]; ring
      _ ≤ ν / 2 := hCνa
  · -- weighted `A`
    simp only [goursatMap]
    rw [add_sub_add_left_eq_sub,
      line_integral_sub_v (H := fun q => G (Y q)) (H' := fun q => G (Y' q)) hH hH']
    have hint := norm_integral_le_affine_exp (f := fun y => G (Y (p.1, y)) - G (Y' (p.1, y)))
      hL (by positivity : 0 ≤ 2 * K * δ) (by positivity : 0 ≤ 2 * K * M * δ + K * ν)
      fun y hy => hdH _ (hsub p.1 right_mem_uIcc y hy)
    have hx0 : 0 ≤ L * |p.2 - v₀| := by positivity
    have hstep := exp_neg_mul_affine_le (c₂ := (2 * K * M * δ + K * ν) / L) hx0
      (by positivity : 0 ≤ 2 * K * δ * |p.2 - v₀|)
    have hL1 : 1 ≤ L := by simp only [L, gL]; linarith
    have hfin : 2 * K * δ * |p.2 - v₀| + (2 * K * M * δ + K * ν) / L ≤ ν / 2 := by
      have t1 : 2 * K * δ * |p.2 - v₀| ≤ 2 * K * δ * bb :=
        mul_le_mul_of_nonneg_left hvb (by positivity)
      have t2 : (2 * K * M * δ) / L ≤ 2 * K * M * δ := div_le_self (by positivity) hL1
      have t3 : (K * ν) / L ≤ ν / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        simp only [L, gL]; nlinarith
      have t4 : 8 * K * (bb + M) * δ ≤ ν := by
        rw [← hδΘ]; simp only [Θ, gTheta]; nlinarith
      rw [add_div]
      nlinarith
    calc Real.exp (-(L * |p.2 - v₀|)) * ‖_‖
        ≤ Real.exp (-(L * |p.2 - v₀|)) * (2 * K * δ * |p.2 - v₀| +
            (2 * K * M * δ + K * ν) / L * Real.exp (L * |p.2 - v₀|)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          refine hint.trans (le_of_eq ?_)
          ring
      _ ≤ 2 * K * δ * |p.2 - v₀| + (2 * K * M * δ + K * ν) / L := hstep
      _ ≤ ν / 2 := hfin
  · -- `B`
    simp only [goursatMap]
    rw [add_sub_add_left_eq_sub,
      line_integral_sub_u (H := fun q => G (Y q)) (H' := fun q => G (Y' q)) hH hH']
    have hint : ‖∫ x in u₀..p.1, (G (Y (x, p.2)) - G (Y' (x, p.2)))‖ ≤
        gC K D bb * (δ + ν) * |p.1 - u₀| :=
      norm_integral_le_of_norm_le_const fun x hx =>
        hdHC _ (hsub x (uIoc_subset_uIcc hx) p.2 right_mem_uIcc)
    have h0 : 0 ≤ gC K D bb * (δ + ν) := by positivity
    calc Θ * ‖_‖ ≤ Θ * (gC K D bb * (δ + ν) * a) :=
          mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hua h0)) hT.le
      _ = gC K D bb * (1 + Θ) * ν * a := by rw [← hkey]; ring
      _ ≤ ν / 2 := hCνa'

end estimates

end Goursat
end CriticalCollapse
