module

public import CriticalCollapse.Proofs.RiiOwnerA.RadiusProduct

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory Riixi300

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1683–1685):
relative exponential perturbations of a nonnegative source kernel can be bounded
before integration, uniformly in the entire source interval. -/
lemma positive_kernel_perturbation {a b k D δ : ℝ} {f z : ℝ → ℝ}
    (hab : a ≤ b) (hk : 0 ≤ k) (hf : ContinuousOn f (Icc a b))
    (hz : ContinuousOn z (Icc a b)) (hfn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hbound : ∀ t ∈ Icc a b, |z t| ≤ D * δ) (hsmall : D * δ ≤ 1) :
    |(1 / 2 + k * ∫ t in a..b, f t * Real.exp (z t)) -
      (1 / 2 + k * ∫ t in a..b, f t)| ≤
      (2 * D * δ) * (k * ∫ t in a..b, f t) := by
  have hfi := hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hfzi : IntervalIntegrable (fun t => f t * Real.exp (z t)) volume a b :=
    (hf.mul hz.rexp).intervalIntegrable_of_Icc (μ := volume) hab
  have hdiff : (∫ t in a..b, f t * Real.exp (z t)) - (∫ t in a..b, f t) =
      ∫ t in a..b, f t * (Real.exp (z t) - 1) := by
    rw [← intervalIntegral.integral_sub hfzi hfi]
    exact intervalIntegral.integral_congr (fun _ _ => by ring)
  have hmajor : (∫ t in a..b, |f t * (Real.exp (z t) - 1)|) ≤
      (2 * (D * δ)) * ∫ t in a..b, f t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
      ((hf.mul (hz.rexp.sub continuousOn_const)).abs.intervalIntegrable_of_Icc hab)
      (hfi.const_mul _)
    intro t ht
    change |f t * (Real.exp (z t) - 1)| ≤ _
    have he := A3g306.abs_exp_sub_one_le_two_mul (hbound t ht) hsmall
    rw [abs_mul, abs_of_nonneg (hfn t ht)]
    nlinarith [mul_le_mul_of_nonneg_left he (hfn t ht)]
  calc
    _ = k * |∫ t in a..b, f t * (Real.exp (z t) - 1)| := by
      rw [show 1 / 2 + k * (∫ t in a..b, f t * Real.exp (z t)) -
          (1 / 2 + k * ∫ t in a..b, f t) =
        k * ((∫ t in a..b, f t * Real.exp (z t)) - ∫ t in a..b, f t) by ring,
        hdiff, abs_mul, abs_of_nonneg hk]
    _ ≤ k * (∫ t in a..b, |f t * (Real.exp (z t) - 1)|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab) hk
    _ ≤ k * ((2 * (D * δ)) * ∫ t in a..b, f t) := mul_le_mul_of_nonneg_left hmajor hk
    _ = _ := by ring

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1683–1685):
the actual displayed J-kernel is a relative O(|u|^(2-alpha)) perturbation of
dvRA. The lower matching-curve endpoint term is retained and bounded explicitly. -/
theorem outgoing_kernel_relative_error {c Λ u v CJ : ℝ} (hc : c ≠ 0)
    (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (hv : v < 0) (hu : u ≤ uCurve c Λ v)
    (hCJ : 0 ≤ CJ) (J : ℝ → ℝ)
    (hJcont : ContinuousOn J (Icc u (uCurve c Λ v)))
    (hJ : ∀ t ∈ Icc u (uCurve c Λ v), |J t| ≤ CJ * |t| ^ (2 - alphaC c))
    (hsmall : (1 / (2 - alphaC c) + CJ) * |u| ^ (2 - alphaC c) ≤ 1) :
    let α := alphaC c
    let K : ℝ := 1 / 2 + (|Λ| / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) *
      ∫ t in u..uCurve c Λ v, (|t| ^ (c ^ 2 + 1) / |v| ^ (c ^ 2)) *
        Real.exp ((|t| ^ (2 - α) - |uCurve c Λ v| ^ (2 - α)) / (2 - α) + J t)
    1 / 2 ≤ K ∧ ∃ e : ℝ,
      |e| ≤ (2 * (1 / (2 - α) + CJ) + 1 / (c ^ 2 + 2)) * |u| ^ (2 - α) ∧
      K = dvRA c Λ (u, v) * (1 + e) := by
  intro α K
  let s := uCurve c Λ v
  let β := 2 - α
  let D := 1 / β + CJ
  let δ := |u| ^ β
  let k := (|Λ| / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2)
  let f : ℝ → ℝ := fun t => |t| ^ (c ^ 2 + 1) / |v| ^ (c ^ 2)
  let z : ℝ → ℝ := fun t => (|t| ^ β - |s| ^ β) / β + J t
  let K₀ := 1 / 2 + k * ∫ t in u..s, f t
  have hβ : 0 < β := sub_pos.mpr (RiiX2.regionAlpha_lt_two (sq_pos_of_ne_zero hc) hc1)
  have hs : s < 0 := xi_uCurve_neg_of_neg hc hΛ hv
  have hu0 : u < 0 := hu.trans_lt hs
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hf : Continuous f := by
    exact (((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 1)).comp continuous_abs).div_const _)
  have hz : ContinuousOn z (Icc u s) :=
    (((continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hs).ne))).sub
      continuousOn_const).div_const β).add hJcont
  have hfn : ∀ t ∈ Icc u s, 0 ≤ f t := fun _ _ => by dsimp [f]; positivity
  have hbound : ∀ t ∈ Icc u s, |z t| ≤ D * δ := by
    intro t ht
    have ht0 := ht.2.trans_lt hs
    have htU : |t| ≤ |u| := by rw [abs_of_neg ht0, abs_of_neg hu0]; linarith [ht.1]
    have hsT : |s| ≤ |t| := by rw [abs_of_neg hs, abs_of_neg ht0]; linarith [ht.2]
    have hpowU := Real.rpow_le_rpow (abs_nonneg t) htU hβ.le
    have hpowS := Real.rpow_le_rpow (abs_nonneg s) hsT hβ.le
    have hpos : 0 ≤ (|t| ^ β - |s| ^ β) / β := div_nonneg (sub_nonneg.mpr hpowS) hβ.le
    have hdiff : (|t| ^ β - |s| ^ β) / β ≤ δ / β :=
      div_le_div_of_nonneg_right (by dsimp [δ]; linarith [Real.rpow_nonneg (abs_nonneg s) β]) hβ.le
    have hJ' := (hJ t ht).trans (mul_le_mul_of_nonneg_left hpowU hCJ)
    calc
      |z t| ≤ |(|t| ^ β - |s| ^ β) / β| + |J t| := abs_add_le ..
      _ ≤ δ / β + CJ * δ := by rw [abs_of_nonneg hpos]; exact add_le_add hdiff hJ'
      _ = D * δ := by dsimp [D]; ring
  have hpert : |K - K₀| ≤ (2 * D * δ) * (k * ∫ t in u..s, f t) :=
    positive_kernel_perturbation hu hk hf.continuousOn hz hfn hbound hsmall
  have hda : K₀ = dvRA c Λ (u, v) - 1 / (2 * (c ^ 2 + 2)) * |s| ^ β := by
    have hcq := sq_pos_of_ne_zero hc
    have hp := Rii153.gamma_power_integral hcq hs hu
    have hC := Rii295.dvRA_on_curveC hc hΛ.ne hs
    have hvc := Riid288.vCurve_uCurve hcq hΛ hv
    rw [hvc] at hC
    have hC' : 1 / (2 * (c ^ 2 + 2)) * |s| ^ β = dvRA c Λ (s, v) - 1 / 2 := by linarith
    rw [hC']
    dsimp [K₀, f]
    rw [intervalIntegral.integral_div, hp]
    simp only [dvRA, Real.rpow_neg (abs_nonneg v)]
    dsimp [k]
    ring
  have hda0 : 0 < dvRA c Λ (u, v) := Phias301.dvRA_pos
  have hdaHalf : 1 / 2 ≤ dvRA c Λ (u, v) := by
    change 1 / 2 ≤ 1 / 2 + _
    exact le_add_of_nonneg_right (by positivity)
  have hsU : |s| ^ β ≤ δ := by
    apply Real.rpow_le_rpow (abs_nonneg s) _ hβ.le
    rw [abs_of_neg hs, abs_of_neg hu0]
    linarith
  have hbasele : k * (∫ t in u..s, f t) ≤ dvRA c Λ (u, v) := by
    have H : 0 ≤ 1 / (2 * (c ^ 2 + 2)) * |s| ^ β := by positivity
    dsimp [K₀] at hda
    linarith
  have hfinal : |K - dvRA c Λ (u, v)| ≤
      (2 * D + 1 / (c ^ 2 + 2)) * δ * dvRA c Λ (u, v) := by
    have hp1 := hpert.trans (mul_le_mul_of_nonneg_left hbasele (by dsimp [D, δ]; positivity))
    have hp2 : |K₀ - dvRA c Λ (u, v)| ≤ δ / (2 * (c ^ 2 + 2)) := by
      rw [hda, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_left hsU (show 0 ≤ 1 / (2 * (c ^ 2 + 2)) by positivity)
    have H := (abs_sub_le K K₀ (dvRA c Λ (u, v))).trans (add_le_add hp1 hp2)
    have H' := mul_le_mul_of_nonneg_left hdaHalf (show 0 ≤ δ / (c ^ 2 + 2) by positivity)
    apply H.trans
    have he : δ / (2 * (c ^ 2 + 2)) = δ / (c ^ 2 + 2) * (1 / 2) := by field_simp
    rw [he]
    have H'' := add_le_add_left H' (2 * D * δ * dvRA c Λ (u, v))
    convert H'' using 1 <;> ring
  have hKHalf : 1 / 2 ≤ K := by
    have H := intervalIntegral.integral_nonneg_of_forall (μ := volume) (a := u) (b := s) hu
      (fun t => show 0 ≤ f t * Real.exp (z t) by dsimp [f]; positivity)
    change 1 / 2 ≤ 1 / 2 + k * ∫ t in u..s, f t * Real.exp (z t)
    exact le_add_of_nonneg_right (mul_nonneg hk H)
  refine ⟨hKHalf, K / dvRA c Λ (u, v) - 1, ?_, ?_⟩
  · have he : |K / dvRA c Λ (u, v) - 1| = |K - dvRA c Λ (u, v)| / dvRA c Λ (u, v) := by
      have heq : K / dvRA c Λ (u, v) - 1 = (K - dvRA c Λ (u, v)) / dvRA c Λ (u, v) := by
        field_simp [hda0.ne']
      rw [heq, abs_div, abs_of_pos hda0]
    rw [he]
    exact (div_le_iff₀ hda0).2 (by simpa only [D, δ, β, mul_assoc] using hfinal)
  · field_simp [hda0.ne']
    ring

end CriticalCollapse.RiiOwnerA
