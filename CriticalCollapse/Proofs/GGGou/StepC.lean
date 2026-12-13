module

public import Mathlib
public import CriticalCollapse.Proofs.GGGou.VolterraBound
public import CriticalCollapse.Proofs.GGGou.DerivOfCauchy

@[expose] public section

/-!
# GG-GOU, Step C: pure derivatives by difference quotients and the linear Grönwall lemma

 §2.1, Step C, L.115-162. Abstract form of the step: the "top"
component `g` (in the application `g = ∂_u^m X`) satisfies the integral identity
`g(u,v) = e(u) + ∫_{v₀}^v Φ(W(u,v'), g(u,v')) dv'`
on `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any size, any corner), where `W` collects the lower and mixed
jet components (which have continuous `u`-derivatives `W'` on `Q`, Step B), `e` is the edge datum
(with continuous derivative `e'`), and `Φ` (in the application `Ψ_m`) is `C¹` on a convex open set
`U` containing the values of `(W, g)` on `Q`. Then `∂_u g` exists on `Q` and is continuous.

The proof is that of the derivation: (C1) quotients of the lower components and of the edge datum
(mean value inequality); (C2) the integral identity for the quotient `Δ_h` and the uniform bound by
the linear Grönwall lemma; (C3) the Cauchy property by Grönwall again (uniform continuity of `DΦ`
on the compact set swept by the segments, `𝒦`); (C4) limit and continuity
(`exists_continuous_deriv_of_uniformCauchy`). No Volterra equation is solved.
-/

namespace CriticalCollapse
namespace GGGou

open Set Filter Topology Metric

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Mean value inequality for a slope ( (C1)): if `‖f' c - L‖ ≤ C` on the segment
`uIcc u x`, then `‖slope f u x - L‖ ≤ C`. -/
lemma norm_slope_sub_le {f f' : ℝ → E} {s : Set ℝ} {u x : ℝ} {L : E} {C : ℝ}
    (hus : u ∈ s) (hxs : x ∈ s) (hs : s.OrdConnected)
    (hf : ∀ c ∈ s, HasDerivWithinAt f (f' c) s c) (hC : ∀ c ∈ uIcc u x, ‖f' c - L‖ ≤ C)
    (hxu : x ≠ u) : ‖slope f u x - L‖ ≤ C := by
  have hsub : uIcc u x ⊆ s := hs.uIcc_subset hus hxs
  have hmvt : ‖(f x - x • L) - (f u - u • L)‖ ≤ C * ‖x - u‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun c => f c - c • L)
      (f' := fun c => f' c - L) (fun c hc => ?_) hC (convex_uIcc u x) left_mem_uIcc
      right_mem_uIcc
    have h1 := (hf c (hsub hc)).mono hsub
    exact (h1.sub ((hasDerivWithinAt_id c (uIcc u x)).smul_const L)).congr_deriv (by simp)
  have hxu' : x - u ≠ 0 := sub_ne_zero.2 hxu
  have e : slope f u x - L = (x - u)⁻¹ • ((f x - x • L) - (f u - u • L)) := by
    rw [slope_def_module]
    have : L = (x - u)⁻¹ • ((x - u) • L) := by rw [smul_smul, inv_mul_cancel₀ hxu', one_smul]
    conv_lhs => rw [this]
    rw [← smul_sub, sub_smul]
    congr 1; abel
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at hmvt
  have hpos : 0 < |x - u| := abs_pos.2 hxu'
  rw [inv_mul_le_iff₀ hpos]
  linarith

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- The norm on a product is bounded by the sum of the norms. -/
lemma norm_prod_le_add (a : E') (b : E) : ‖(a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **GG-GOU Step C (C1)-(C3)**: the `u`-difference quotients of the top component are uniformly
Cauchy. -/
theorem stepC_uniformCauchy [CompleteSpace E] {u₀ u₁ v₀ v₁ : ℝ}
    {g : ℝ × ℝ → E} {W W' : ℝ × ℝ → E'} {e e' : ℝ → E} {Φ : E' × E → E} {U : Set (E' × E)}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hg : ContinuousOn g (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hW : ContinuousOn W (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hW' : ContinuousOn W' (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hWd : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => W (s, p.2)) (W' p) (uIcc u₀ u₁) p.1)
    (he' : ContinuousOn e' (uIcc u₀ u₁))
    (hed : ∀ u ∈ uIcc u₀ u₁, HasDerivWithinAt e (e' u) (uIcc u₀ u₁) u)
    (hZU : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, (W p, g p) ∈ U)
    (hid : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      g p = e p.1 + ∫ y in v₀..p.2, Φ (W (p.1, y), g (p.1, y))) :
    ∀ ε > 0, ∃ δ > 0, ∀ u ∈ uIcc u₀ u₁, ∀ v ∈ uIcc v₀ v₁, ∀ x ∈ uIcc u₀ u₁,
      ∀ x' ∈ uIcc u₀ u₁, x ≠ u → x' ≠ u → |x - u| < δ → |x' - u| < δ →
      ‖slope (fun s => g (s, v)) u x - slope (fun s => g (s, v)) u x'‖ ≤ ε := by
  set I := uIcc u₀ u₁ with hI
  set J := uIcc v₀ v₁ with hJ
  set Q := I ×ˢ J with hQ
  have hQc : IsCompact Q := isCompact_uIcc.prod isCompact_uIcc
  set Z : ℝ × ℝ → E' × E := fun p => (W p, g p) with hZ
  have hZc : ContinuousOn Z Q := hW.prodMk hg
  -- the derivative of `Φ`
  have hΦc : ContinuousOn Φ U := hΦ.continuousOn
  have hDΦ : ∀ z ∈ U, HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z hz =>
    (((hΦ.differentiableOn one_ne_zero) z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hDc : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen hU le_rfl
  -- the compact set `𝒦` swept by the segments
  set seg : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → E' × E := fun t => Z t.1 + t.2.2 • (Z t.2.1 - Z t.1)
    with hseg
  set 𝒦 := seg '' (Q ×ˢ Q ×ˢ Icc (0 : ℝ) 1) with h𝒦
  have h𝒦c : IsCompact 𝒦 := by
    refine (hQc.prod (hQc.prod isCompact_Icc)).image_of_continuousOn ?_
    have h1 : ContinuousOn (fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => Z t.1) (Q ×ˢ Q ×ˢ Icc (0 : ℝ) 1) :=
      hZc.comp continuous_fst.continuousOn (fun t ht => ht.1)
    have h2 : ContinuousOn (fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => Z t.2.1)
        (Q ×ˢ Q ×ˢ Icc (0 : ℝ) 1) :=
      hZc.comp (continuous_fst.comp continuous_snd).continuousOn (fun t ht => ht.2.1)
    exact h1.add ((continuous_snd.comp continuous_snd).continuousOn.smul (h2.sub h1))
  have h𝒦U : 𝒦 ⊆ U := by
    rintro _ ⟨t, ⟨ht1, ht2, ht3⟩, rfl⟩
    exact hUc.add_smul_sub_mem (hZU _ ht1) (hZU _ ht2) ht3
  have hseg𝒦 : ∀ p ∈ Q, ∀ q ∈ Q, segment ℝ (Z p) (Z q) ⊆ 𝒦 := by
    intro p hp q hq w hw
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    exact ⟨(p, q, θ), ⟨hp, hq, hθ⟩, rfl⟩
  have hZ𝒦 : ∀ p ∈ Q, Z p ∈ 𝒦 := fun p hp => hseg𝒦 p hp p hp (left_mem_segment ℝ _ _)
  -- constants
  obtain ⟨C, hC⟩ := h𝒦c.exists_bound_of_continuousOn (hDc.mono h𝒦U)
  set K := max C 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ z ∈ 𝒦, ‖fderiv ℝ Φ z‖ ≤ K := fun z hz => (hC z hz).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁⟩ := hQc.exists_bound_of_continuousOn hW'
  set K₁ := max C₁ 0 with hK₁def
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  have hK₁ : ∀ p ∈ Q, ‖W' p‖ ≤ K₁ := fun p hp => (hC₁ p hp).trans (le_max_left _ _)
  obtain ⟨C₂, hC₂⟩ := isCompact_uIcc.exists_bound_of_continuousOn he'
  set K₂ := max C₂ 0 with hK₂def
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  have hK₂ : ∀ u ∈ I, ‖e' u‖ ≤ K₂ := fun u hu => (hC₂ u hu).trans (le_max_left _ _)
  set b := |v₁ - v₀| with hb
  have hb0 : 0 ≤ b := abs_nonneg _
  set C₀ := (K₂ + b * (K * K₁)) * Real.exp (K * b) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  -- the quotients
  set dg : ℝ → ℝ → ℝ → E := fun x u y => slope (fun s => g (s, y)) u x with hdg
  set dW : ℝ → ℝ → ℝ → E' := fun x u y => slope (fun s => W (s, y)) u x with hdW
  set G : ℝ → ℝ → ℝ → E := fun x u y => (x - u)⁻¹ • (Φ (Z (x, y)) - Φ (Z (u, y))) with hG
  -- `(x - u)⁻¹ • (Z(x,y) - Z(u,y)) = (dW, dg)`
  have hZq : ∀ x u y, (x - u)⁻¹ • (Z (x, y) - Z (u, y)) = (dW x u y, dg x u y) := by
    intro x u y
    simp only [hZ, hdW, hdg, slope_def_module, Prod.mk_sub_mk, Prod.smul_mk]
  -- continuity of the slices
  have hΦZ : ContinuousOn (fun p => Φ (Z p)) Q := hΦc.comp hZc (fun p hp => hZU p hp)
  have hsliceΦ : ∀ x ∈ I, ContinuousOn (fun y => Φ (Z (x, y))) J := fun x hx =>
    hΦZ.comp (Continuous.continuousOn (by fun_prop)) (fun y hy => ⟨hx, hy⟩)
  have hsliceg : ∀ x ∈ I, ContinuousOn (fun y => g (x, y)) J := fun x hx =>
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun y hy => ⟨hx, hy⟩)
  have hdgc : ∀ x ∈ I, ∀ u ∈ I, ContinuousOn (fun y => dg x u y) J := by
    intro x hx u hu
    simp only [hdg, slope_def_module]
    exact ((hsliceg x hx).sub (hsliceg u hu)).const_smul _
  have hGc : ∀ x ∈ I, ∀ u ∈ I, ContinuousOn (fun y => G x u y) J := by
    intro x hx u hu
    exact ((hsliceΦ x hx).sub (hsliceΦ u hu)).const_smul _
  -- (C2) the integral identity for the quotient
  have hdgid : ∀ x ∈ I, ∀ u ∈ I, ∀ v ∈ J,
      dg x u v = slope e u x + ∫ y in v₀..v, G x u y := by
    intro x hx u hu v hv
    have hsub : uIcc v₀ v ⊆ J := uIcc_subset_uIcc left_mem_uIcc hv
    have i1 : IntervalIntegrable (fun y => Φ (Z (x, y))) MeasureTheory.volume v₀ v :=
      ((hsliceΦ x hx).mono hsub).intervalIntegrable
    have i2 : IntervalIntegrable (fun y => Φ (Z (u, y))) MeasureTheory.volume v₀ v :=
      ((hsliceΦ u hu).mono hsub).intervalIntegrable
    simp only [hdg, hG, slope_def_module]
    rw [hid (x, v) ⟨hx, hv⟩, hid (u, v) ⟨hu, hv⟩, intervalIntegral.integral_smul,
      intervalIntegral.integral_sub i1 i2, ← smul_add]
    congr 1
    simp only [hZ]
    abel
  -- (C1) bounds on the lower quotients
  have hdWb : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ J, x ≠ u → ‖dW x u y‖ ≤ K₁ := by
    intro x hx u hu y hy hxu
    have := norm_slope_sub_le (f := fun s => W (s, y)) (f' := fun s => W' (s, y)) (L := 0)
      hu hx ordConnected_uIcc (fun c hc => hWd (c, y) ⟨hc, hy⟩)
      (fun c hc => by
        rw [sub_zero]
        exact hK₁ (c, y) ⟨ordConnected_uIcc.uIcc_subset hu hx hc, hy⟩) hxu
    simpa using this
  have hdeb : ∀ x ∈ I, ∀ u ∈ I, x ≠ u → ‖slope e u x‖ ≤ K₂ := by
    intro x hx u hu hxu
    have := norm_slope_sub_le (f := e) (f' := e') (L := 0) hu hx ordConnected_uIcc hed
      (fun c hc => by rw [sub_zero]; exact hK₂ c (ordConnected_uIcc.uIcc_subset hu hx hc)) hxu
    simpa using this
  -- mean value inequality for `Φ` along a segment
  have hGb : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ J, ‖G x u y‖ ≤ K * (‖dW x u y‖ + ‖dg x u y‖) := by
    intro x hx u hu y hy
    have hs := hseg𝒦 (u, y) ⟨hu, hy⟩ (x, y) ⟨hx, hy⟩
    have hmvt : ‖Φ (Z (x, y)) - Φ (Z (u, y))‖ ≤ K * ‖Z (x, y) - Z (u, y)‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw => (hDΦ w (h𝒦U (hs hw))).hasFDerivWithinAt) (fun w hw => hK w (hs hw))
        (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have e1 : G x u y = (x - u)⁻¹ • (Φ (Z (x, y)) - Φ (Z (u, y))) := rfl
    rw [e1, norm_smul]
    calc ‖(x - u)⁻¹‖ * ‖Φ (Z (x, y)) - Φ (Z (u, y))‖
        ≤ ‖(x - u)⁻¹‖ * (K * ‖Z (x, y) - Z (u, y)‖) := by gcongr
      _ = K * ‖(x - u)⁻¹ • (Z (x, y) - Z (u, y))‖ := by rw [norm_smul]; ring
      _ = K * ‖(dW x u y, dg x u y)‖ := by rw [hZq]
      _ ≤ K * (‖dW x u y‖ + ‖dg x u y‖) := by gcongr; exact norm_prod_le_add _ _
  -- (C2) uniform bound by Grönwall
  have hdgb : ∀ x ∈ I, ∀ u ∈ I, ∀ v ∈ J, x ≠ u → ‖dg x u v‖ ≤ C₀ := by
    intro x hx u hu v hv hxu
    refine volterra_norm_bound (D := fun y => dg x u y) (G := fun y => G x u y) hK0
      (by positivity : 0 ≤ K * K₁) (hdeb x hx u hu hxu) (hdgc x hx u hu) (hGc x hx u hu)
      (fun v hv => hdgid x hx u hu v hv) (fun y hy => ?_) v hv
    calc ‖G x u y‖ ≤ K * (‖dW x u y‖ + ‖dg x u y‖) := hGb x hx u hu y hy
      _ ≤ K * (K₁ + ‖dg x u y‖) := by gcongr; exact hdWb x hx u hu y hy hxu
      _ = K * ‖dg x u y‖ + K * K₁ := by ring
  -- (C3) the Cauchy property
  intro ε hε
  set c := (2 + b * (2 * K + 2 * (K₁ + C₀))) * Real.exp (K * b) with hc
  have hc0 : 0 < c := by positivity
  set ε₁ := ε / c with hε₁
  have hε₁0 : 0 < ε₁ := div_pos hε hc0
  -- uniform continuity moduli
  obtain ⟨δe, hδe, hUe⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_uIcc.uniformContinuousOn_of_continuous he') ε₁ hε₁0
  obtain ⟨δW, hδW, hUW⟩ := Metric.uniformContinuousOn_iff.1
    (hQc.uniformContinuousOn_of_continuous hW') ε₁ hε₁0
  obtain ⟨η, hη, hUD⟩ := Metric.uniformContinuousOn_iff.1
    (h𝒦c.uniformContinuousOn_of_continuous (hDc.mono h𝒦U)) ε₁ hε₁0
  obtain ⟨δZ, hδZ, hUZ⟩ := Metric.uniformContinuousOn_iff.1
    (hQc.uniformContinuousOn_of_continuous hZc) η hη
  refine ⟨min δe (min δW δZ), lt_min hδe (lt_min hδW hδZ), ?_⟩
  intro u hu v hv x hx x' hx' hxu hx'u hxd hx'd
  have hdist : ∀ {x}, |x - u| < min δe (min δW δZ) → ∀ c ∈ uIcc u x, |c - u| < δe ∧
      |c - u| < δW ∧ |c - u| < δZ := by
    intro x hxd c hc
    have h1 : |c - u| ≤ |x - u| := abs_sub_left_of_mem_uIcc hc
    exact ⟨by linarith [min_le_left δe (min δW δZ)],
      by linarith [min_le_left δW δZ, min_le_right δe (min δW δZ)],
      by linarith [min_le_right δW δZ, min_le_right δe (min δW δZ)]⟩
  -- edge quotient close to `e' u`
  have hde : ∀ {x}, x ∈ I → x ≠ u → |x - u| < min δe (min δW δZ) →
      ‖slope e u x - e' u‖ ≤ ε₁ := by
    intro x hx hxu hxd
    refine norm_slope_sub_le hu hx ordConnected_uIcc hed (fun c hc => ?_) hxu
    have hcI := ordConnected_uIcc.uIcc_subset hu hx hc
    have := hUe c hcI u hu (by rw [Real.dist_eq]; exact (hdist hxd c hc).1)
    rw [dist_eq_norm] at this
    exact this.le
  -- lower quotients close to `W' (u, y)`
  have hdW' : ∀ {x}, x ∈ I → x ≠ u → |x - u| < min δe (min δW δZ) → ∀ y ∈ J,
      ‖dW x u y - W' (u, y)‖ ≤ ε₁ := by
    intro x hx hxu hxd y hy
    refine norm_slope_sub_le (f := fun s => W (s, y)) (f' := fun s => W' (s, y)) hu hx
      ordConnected_uIcc (fun c hc => hWd (c, y) ⟨hc, hy⟩) (fun c hc => ?_) hxu
    have hcI := ordConnected_uIcc.uIcc_subset hu hx hc
    have := hUW (c, y) ⟨hcI, hy⟩ (u, y) ⟨hu, hy⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact (hdist hxd c hc).2.1)
    rw [dist_eq_norm] at this
    exact this.le
  -- linearisation remainder
  have hrem : ∀ {x}, x ∈ I → x ≠ u → |x - u| < min δe (min δW δZ) → ∀ y ∈ J,
      ‖G x u y - fderiv ℝ Φ (Z (u, y)) (dW x u y, dg x u y)‖ ≤ ε₁ * (K₁ + C₀) := by
    intro x hx hxu hxd y hy
    have hs := hseg𝒦 (u, y) ⟨hu, hy⟩ (x, y) ⟨hx, hy⟩
    have hzx : dist (Z (x, y)) (Z (u, y)) < η := hUZ (x, y) ⟨hx, hy⟩ (u, y) ⟨hu, hy⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact (hdist hxd x right_mem_uIcc).2.2)
    have hmvt : ‖Φ (Z (x, y)) - Φ (Z (u, y)) -
        fderiv ℝ Φ (Z (u, y)) (Z (x, y) - Z (u, y))‖ ≤ ε₁ * ‖Z (x, y) - Z (u, y)‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun w hw => (hDΦ w (h𝒦U (hs hw))).hasFDerivWithinAt) (fun w hw => ?_)
        (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      have hw𝒦 := hs hw
      have hwd : dist w (Z (u, y)) < η := by
        rw [segment_eq_image'] at hw
        obtain ⟨θ, hθ, rfl⟩ := hw
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hθ.1, ← dist_eq_norm]
        calc θ * dist (Z (x, y)) (Z (u, y)) ≤ 1 * dist (Z (x, y)) (Z (u, y)) := by
              gcongr; exact hθ.2
          _ < η := by rw [one_mul]; exact hzx
      have := hUD w hw𝒦 (Z (u, y)) (hZ𝒦 _ ⟨hu, hy⟩) hwd
      rw [dist_eq_norm] at this
      exact this.le
    have hxu' : x - u ≠ 0 := sub_ne_zero.2 hxu
    have e1 : G x u y - fderiv ℝ Φ (Z (u, y)) (dW x u y, dg x u y) =
        (x - u)⁻¹ • (Φ (Z (x, y)) - Φ (Z (u, y)) -
          fderiv ℝ Φ (Z (u, y)) (Z (x, y) - Z (u, y))) := by
      rw [← hZq, map_smul, smul_sub]
    rw [e1, norm_smul]
    calc ‖(x - u)⁻¹‖ * ‖Φ (Z (x, y)) - Φ (Z (u, y)) -
          fderiv ℝ Φ (Z (u, y)) (Z (x, y) - Z (u, y))‖
        ≤ ‖(x - u)⁻¹‖ * (ε₁ * ‖Z (x, y) - Z (u, y)‖) := by gcongr
      _ = ε₁ * ‖(x - u)⁻¹ • (Z (x, y) - Z (u, y))‖ := by rw [norm_smul]; ring
      _ = ε₁ * ‖(dW x u y, dg x u y)‖ := by rw [hZq]
      _ ≤ ε₁ * (‖dW x u y‖ + ‖dg x u y‖) := by gcongr; exact norm_prod_le_add _ _
      _ ≤ ε₁ * (K₁ + C₀) := by
          gcongr
          · exact hdWb x hx u hu y hy hxu
          · exact hdgb x hx u hu y hy hxu
  -- the Grönwall estimate for the difference of two quotients
  have hfin := volterra_norm_bound (D := fun y => dg x u y - dg x' u y)
    (G := fun y => G x u y - G x' u y) (a := slope e u x - slope e u x')
    (A := 2 * ε₁) (B := 2 * K * ε₁ + 2 * ε₁ * (K₁ + C₀)) (K := K) (v₀ := v₀) (v₁ := v₁) hK0
    (by positivity)
    (by
      have h1 := hde hx hxu hxd
      have h2 := hde hx' hx'u hx'd
      calc ‖slope e u x - slope e u x'‖ = ‖(slope e u x - e' u) - (slope e u x' - e' u)‖ := by
            congr 1; abel
        _ ≤ ‖slope e u x - e' u‖ + ‖slope e u x' - e' u‖ := norm_sub_le _ _
        _ ≤ 2 * ε₁ := by linarith)
    ((hdgc x hx u hu).sub (hdgc x' hx' u hu)) ((hGc x hx u hu).sub (hGc x' hx' u hu))
    (by
      intro w hw
      rw [hdgid x hx u hu w hw, hdgid x' hx' u hu w hw,
        intervalIntegral.integral_sub
          (((hGc x hx u hu).mono (uIcc_subset_uIcc left_mem_uIcc hw)).intervalIntegrable)
          (((hGc x' hx' u hu).mono (uIcc_subset_uIcc left_mem_uIcc hw)).intervalIntegrable)]
      abel)
    (by
      intro y hy
      set L := fderiv ℝ Φ (Z (u, y)) with hL
      have hLb : ‖L‖ ≤ K := hK _ (hZ𝒦 _ ⟨hu, hy⟩)
      have r1 := hrem hx hxu hxd y hy
      have r2 := hrem hx' hx'u hx'd y hy
      have w1 := hdW' hx hxu hxd y hy
      have w2 := hdW' hx' hx'u hx'd y hy
      have hWW : ‖dW x u y - dW x' u y‖ ≤ 2 * ε₁ := by
        calc ‖dW x u y - dW x' u y‖ = ‖(dW x u y - W' (u, y)) - (dW x' u y - W' (u, y))‖ := by
              congr 1; abel
          _ ≤ ‖dW x u y - W' (u, y)‖ + ‖dW x' u y - W' (u, y)‖ := norm_sub_le _ _
          _ ≤ 2 * ε₁ := by linarith
      have hsplit : G x u y - G x' u y =
          (G x u y - L (dW x u y, dg x u y)) - (G x' u y - L (dW x' u y, dg x' u y)) +
            L (dW x u y - dW x' u y, dg x u y - dg x' u y) := by
        rw [← Prod.mk_sub_mk, map_sub]; abel
      have hLp : ‖L (dW x u y - dW x' u y, dg x u y - dg x' u y)‖ ≤
          K * (2 * ε₁ + ‖dg x u y - dg x' u y‖) := by
        calc ‖L (dW x u y - dW x' u y, dg x u y - dg x' u y)‖
            ≤ ‖L‖ * ‖(dW x u y - dW x' u y, dg x u y - dg x' u y)‖ := L.le_opNorm _
          _ ≤ K * (‖dW x u y - dW x' u y‖ + ‖dg x u y - dg x' u y‖) := by
              gcongr; exact norm_prod_le_add _ _
          _ ≤ K * (2 * ε₁ + ‖dg x u y - dg x' u y‖) := by gcongr
      rw [hsplit]
      calc ‖(G x u y - L (dW x u y, dg x u y)) - (G x' u y - L (dW x' u y, dg x' u y)) +
            L (dW x u y - dW x' u y, dg x u y - dg x' u y)‖
          ≤ ‖G x u y - L (dW x u y, dg x u y)‖ + ‖G x' u y - L (dW x' u y, dg x' u y)‖ +
            ‖L (dW x u y - dW x' u y, dg x u y - dg x' u y)‖ := by
            refine (norm_add_le _ _).trans ?_
            gcongr
            exact norm_sub_le _ _
        _ ≤ ε₁ * (K₁ + C₀) + ε₁ * (K₁ + C₀) + K * (2 * ε₁ + ‖dg x u y - dg x' u y‖) := by
            gcongr
        _ = K * ‖dg x u y - dg x' u y‖ + (2 * K * ε₁ + 2 * ε₁ * (K₁ + C₀)) := by ring)
    v hv
  have hfin' : ‖dg x u v - dg x' u v‖ ≤ ε := by
    refine hfin.trans (le_of_eq ?_)
    calc _ = ε₁ * c := by rw [hc]; ring
      _ = ε := div_mul_cancel₀ ε hc0.ne'
  exact hfin'

/-- **GG-GOU Step C** ( §2.1, Step C, L.115-162; abstract form):
on `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any lengths, any corner `(u₀, v₀)`), let the top component `g`
satisfy `g(u,v) = e(u) + ∫_{v₀}^v Φ(W(u,v'), g(u,v')) dv'`, where `W` (the lower and mixed jet
components) has a continuous `u`-derivative `W'` on `Q`, the edge datum `e` has a continuous
derivative `e'`, and `Φ` is `C¹` on a convex open set `U ∋ (W, g)`. Then `∂_u g` exists on `Q`
(one-sided at the endpoints) and is continuous on `Q`. -/
theorem stepC_pure_derivative [CompleteSpace E] {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁)
    {g : ℝ × ℝ → E} {W W' : ℝ × ℝ → E'} {e e' : ℝ → E} {Φ : E' × E → E} {U : Set (E' × E)}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hg : ContinuousOn g (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hW : ContinuousOn W (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hW' : ContinuousOn W' (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hWd : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => W (s, p.2)) (W' p) (uIcc u₀ u₁) p.1)
    (he' : ContinuousOn e' (uIcc u₀ u₁))
    (hed : ∀ u ∈ uIcc u₀ u₁, HasDerivWithinAt e (e' u) (uIcc u₀ u₁) u)
    (hZU : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, (W p, g p) ∈ U)
    (hid : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      g p = e p.1 + ∫ y in v₀..p.2, Φ (W (p.1, y), g (p.1, y))) :
    ∃ Y : ℝ × ℝ → E, ContinuousOn Y (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => g (s, p.2)) (Y p) (uIcc u₀ u₁) p.1 :=
  exists_continuous_deriv_of_uniformCauchy hu hg
    (stepC_uniformCauchy hU hUc hΦ hg hW hW' hWd he' hed hZU hid)

end GGGou
end CriticalCollapse
