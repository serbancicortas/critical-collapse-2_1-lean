module

public import CriticalCollapse.Proofs.Core239.VcConstants

@[expose] public section

/-!
# GT-CT-PERS-L#J-open, obligation (O2): the CTX-VC threshold `η̄(K₂)` is positive and does not
increase with `K₂`

Source: L.780 ("`η̄(K₂)` does not shrink with `η₀`") and the CTX-VC
threshold L.613 (`Core239.vcDelta`, a minimum of reciprocals and negative powers of constants that
are increasing in `K₂′ = K₂ + 1`). Positivity is the `Core239.vc_constants_pos`.
-/

namespace CriticalCollapse.Pers251

open Set YClass GAb1 ReadyD179 Ctr220 Inv216 GtCt14 Core239

/-- A negative real power is antitone on `(0,∞)`. -/
theorem gtCtPersL_jOpen_rpow_neg_anti {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z :=
  Real.rpow_le_rpow_of_nonpos hx hxy hz

/-- GT-CT-14 source constant (GtCt14d) is monotone on `[0,∞)`. -/
theorem gtCtPersL_jOpen_sourceConstant_mono {M₁ M₂ : ℝ} (h0 : 0 ≤ M₁) (h : M₁ ≤ M₂) :
    sourceConstant M₁ ≤ sourceConstant M₂ := by
  unfold sourceConstant radiusJetConstant lapseJetConstant scalarJetConstant
  have h1 : 0 ≤ M₂ := h0.trans h
  have hp3 : (M₁ + 1) ^ 3 ≤ (M₂ + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hp2 : (M₁ + 1) ^ 2 ≤ (M₂ + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hsq : M₁ ^ 2 ≤ M₂ ^ 2 := pow_le_pow_left₀ h0 h 2
  have e1 : 32 * M₁ * (M₁ + 1) ^ 3 ≤ 32 * M₂ * (M₂ + 1) ^ 3 :=
    mul_le_mul (by linarith) hp3 (by positivity) (by linarith)
  have e2 : 8 * M₁ * (M₁ + 1) ^ 2 ≤ 8 * M₂ * (M₂ + 1) ^ 2 :=
    mul_le_mul (by linarith) hp2 (by positivity) (by linarith)
  have e3 : (64 * M₁ + 160 * M₁ ^ 2) * (M₁ + 1) ≤ (64 * M₂ + 160 * M₂ ^ 2) * (M₂ + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  linarith

/-- `δ₁₄` (GT-CT-14) is antitone on `(0,∞)`. -/
theorem gtCtPersL_jOpen_delta14_anti {M₁ M₂ : ℝ} (h0 : 0 < M₁) (h : M₁ ≤ M₂) :
    delta14 M₂ ≤ delta14 M₁ := by
  unfold delta14
  have hs := gtCtPersL_jOpen_sourceConstant_mono h0.le h
  have hs0 : 0 < sourceConstant M₁ := by
    unfold sourceConstant radiusJetConstant lapseJetConstant scalarJetConstant
    positivity
  refine min_le_min (one_div_le_one_div_of_le (by positivity) (by linarith))
    (min_le_min (one_div_le_one_div_of_le (by positivity) ?_)
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have := pow_le_pow_left₀ h0.le h 3
  linarith

/-- `𝐌 = bigM2` is monotone in `κ₂ ≥ 0`. -/
theorem gtCtPersL_jOpen_bigM2_mono (Λ : ℝ) {K₁ K₂ : ℝ} (h0 : 0 ≤ K₁) (h : K₁ ≤ K₂) :
    bigM2 Λ K₁ ≤ bigM2 Λ K₂ := by
  unfold bigM2
  have := pow_le_pow_left₀ h0 h 2
  linarith

/-- `𝔩₂ = smallL2` is monotone in `κ₂ ≥ 0`. -/
theorem gtCtPersL_jOpen_smallL2_mono (Λ : ℝ) {K₁ K₂ : ℝ} (h0 : 0 ≤ K₁) (h : K₁ ≤ K₂) :
    smallL2 Λ K₁ ≤ smallL2 Λ K₂ := by
  unfold smallL2 bigL2
  have hM := gtCtPersL_jOpen_bigM2_mono Λ h0 h
  have hM0 : 0 ≤ bigM2 Λ K₁ := by unfold bigM2; positivity
  have : (bigM2 Λ K₁ + 1) ^ 2 ≤ (bigM2 Λ K₂ + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- `δ_{H2}` is antitone in `κ₂ ≥ 0`. -/
theorem gtCtPersL_jOpen_deltaH2_anti (Λ α : ℝ) (hα : 1/2 < α ∧ α < 1) {K₁ K₂ : ℝ}
    (h0 : 0 ≤ K₁) (h : K₁ ≤ K₂) : deltaH2 Λ α K₂ ≤ deltaH2 Λ α K₁ := by
  unfold deltaH2
  have hM := gtCtPersL_jOpen_bigM2_mono Λ h0 h
  have hM0 : 0 < bigM2 Λ K₁ := by unfold bigM2; positivity
  have hs := gtCtPersL_jOpen_smallL2_mono Λ h0 h
  have hs0 : 0 < smallL2 Λ K₁ := by unfold smallL2 bigL2 bigM2; positivity
  refine min_le_min le_rfl (min_le_min (gtCtPersL_jOpen_delta14_anti hM0 hM) (min_le_min ?_ ?_))
  · exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  · have hs40 : 0 < smallL2 Λ K₁ ^ 4 := pow_pos hs0 4
    apply gtCtPersL_jOpen_rpow_neg_anti (by linarith)
    · have : smallL2 Λ K₁ ^ 4 ≤ smallL2 Λ K₂ ^ 4 := pow_le_pow_left₀ hs0.le hs 4
      linarith
    · have : 0 ≤ 1 / (1 - (α - 1 / 2)) := div_nonneg zero_le_one (by linarith)
      linarith

/-- `k′ = vcK` is monotone in `K`. -/
theorem gtCtPersL_jOpen_vcK_mono (Λ : ℝ) {K₁ K₂ : ℝ} (h : K₁ ≤ K₂) : vcK Λ K₁ ≤ vcK Λ K₂ := by
  unfold vcK
  exact max_le_max le_rfl (max_le_max le_rfl (by linarith))

/-- `l′ = vcL` is monotone in `K ≥ 0`. -/
theorem gtCtPersL_jOpen_vcL_mono (Λ α : ℝ) (hα1 : α < 1) {K₁ K₂ : ℝ} (h : K₁ ≤ K₂) :
    vcL Λ α K₁ ≤ vcL Λ α K₂ := by
  unfold vcL
  have hk := gtCtPersL_jOpen_vcK_mono Λ h
  have hc : 0 < cA α := cA_pos hα1
  nlinarith

/-- GT-CT-PERS-L#J-open, obligation (O2): the CTX-VC
threshold `η̄` does not increase with its argument `K₂′ ≥ 1`. -/
theorem gtCtPersL_jOpen_vcEtaBar_anti (Λ α : ℝ) (hα : 1/2 < α ∧ α < 1) {K₁ K₂ : ℝ}
    (h1 : 1 ≤ K₁) (h : K₁ ≤ K₂) : vcEtaBar Λ α K₂ ≤ vcEtaBar Λ α K₁ := by
  unfold vcEtaBar
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold vcDelta
  have h0 : 0 ≤ K₁ := by linarith
  have hM := gtCtPersL_jOpen_bigM2_mono Λ h0 h
  have hM0 : 0 < bigM2 Λ K₁ := by unfold bigM2; positivity
  have hk := gtCtPersL_jOpen_vcK_mono Λ h
  have hk0 : 0 < vcK Λ K₁ := by unfold vcK; have := abs_nonneg Λ; positivity
  have hl := gtCtPersL_jOpen_vcL_mono Λ α hα.2 h
  have hc : 0 < cA α := cA_pos hα.2
  have hl0 : 0 < vcL Λ α K₁ := by
    unfold vcL
    have := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hc) (by linarith : 0 < K₁)
    linarith
  have hz : -(1 / (1 - (α - 1 / 2))) ≤ 0 := by
    have : 0 ≤ 1 / (1 - (α - 1 / 2)) := div_nonneg zero_le_one (by linarith)
    linarith
  have hz' : -1 / (1 - (α - 1 / 2)) ≤ 0 := by
    rw [neg_div]; exact hz
  have hA : 0 < cA2 α := by linarith [cA2_ge_four hα.1]
  have hA1 : 0 < ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2
  have hs := gtCtPersL_jOpen_smallL2_mono Λ h0 h
  have hs0 : 0 < smallL2 Λ K₁ := by unfold smallL2 bigL2 bigM2; positivity
  refine min_le_min (one_div_le_one_div_of_le hM0 hM)
    (min_le_min (gtCtPersL_jOpen_delta14_anti hM0 hM)
      (min_le_min (gtCtPersL_jOpen_deltaH2_anti Λ α hα h0 h)
        (min_le_min ?_ (min_le_min ?_ (min_le_min ?_ ?_)))))
  · -- deltaL1
    unfold deltaL1
    have hk50 : 0 < vcK Λ K₁ ^ 5 := pow_pos hk0 5
    refine min_le_min le_rfl (gtCtPersL_jOpen_rpow_neg_anti (by linarith) ?_ hz)
    have : vcK Λ K₁ ^ 5 ≤ vcK Λ K₂ ^ 5 := pow_le_pow_left₀ hk0.le hk 5
    linarith
  · -- deltaX1
    unfold GtMisc.deltaX1
    have hk4 : vcK Λ K₁ ^ 4 ≤ vcK Λ K₂ ^ 4 := pow_le_pow_left₀ hk0.le hk 4
    have hl2 : vcL Λ α K₁ ^ 2 ≤ vcL Λ α K₂ ^ 2 := pow_le_pow_left₀ hl0.le hl 2
    have hk40 : 0 < vcK Λ K₁ ^ 4 := pow_pos hk0 4
    have hl20 : 0 < vcL Λ α K₁ ^ 2 := pow_pos hl0 2
    refine min_le_min le_rfl (min_le_min (inv_anti₀ (by linarith) (by linarith))
      (gtCtPersL_jOpen_rpow_neg_anti (by nlinarith) ?_ hz'))
    have := mul_le_mul hk4 hl2 hl20.le (pow_nonneg (hk0.le.trans hk) 4)
    nlinarith
  · -- vcC1 power
    have hc1 : 0 < vcC1 Λ α K₁ := by
      unfold vcC1
      exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hs0 2)) (by linarith)) hc
    apply gtCtPersL_jOpen_rpow_neg_anti (mul_pos (mul_pos (by norm_num) hA) hc1) _ hz
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hA.le)
    unfold vcC1
    have hs2 : smallL2 Λ K₁ ^ 2 ≤ smallL2 Λ K₂ ^ 2 := pow_le_pow_left₀ hs0.le hs 2
    refine mul_le_mul_of_nonneg_right ?_ hc.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs2 (by norm_num)) (by linarith) (by linarith)
      (mul_nonneg (by norm_num) (sq_nonneg _))
  · -- vcCX power
    have hx0 : 0 < vcCX Λ α K₁ := by
      unfold vcCX
      exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hk0 4)) (pow_pos hl0 2)
    apply gtCtPersL_jOpen_rpow_neg_anti (mul_pos (mul_pos (by norm_num) hA1) hx0) _ hz
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hA1.le)
    unfold vcCX
    have hk4 : vcK Λ K₁ ^ 4 ≤ vcK Λ K₂ ^ 4 := pow_le_pow_left₀ hk0.le hk 4
    have hl2 : vcL Λ α K₁ ^ 2 ≤ vcL Λ α K₂ ^ 2 := pow_le_pow_left₀ hl0.le hl 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk4 (by linarith)) hl2 (sq_nonneg _)
      (mul_nonneg (by linarith) (pow_nonneg (hk0.le.trans hk) 4))

/-- GT-CT-PERS-L#J-open, obligation (O2): positivity of `η̄` for `K₂′ ≥ 1`
(the `Core239.vc_constants_pos`). -/
theorem gtCtPersL_jOpen_vcEtaBar_pos (Λ α : ℝ) (hα : 1/2 < α ∧ α < 1) {K : ℝ} (hK : 1 ≤ K) :
    0 < vcEtaBar Λ α K :=
  (vc_constants_pos hα hK).2.2.2.2.2

end CriticalCollapse.Pers251
