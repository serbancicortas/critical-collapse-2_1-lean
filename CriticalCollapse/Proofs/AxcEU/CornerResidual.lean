module

public import CriticalCollapse.Proofs.AxcEU.IFSystem

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Constant punctured fields used to subtract the corner scalar values,
CTMAIN-ORDER §B.4 step 7 L.333. -/
noncomputable def constantField (η value : ℝ) : Field η := BoundedContinuousFunction.const _ value

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333):
the scalar corner relation makes the coefficient mismatch first order
in the deviations A-a and B-b. -/
theorem compatible_coefficient_bound {a b A B p₀ q₀ d m : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) (hA : m / 2 ≤ A)
    (hcompat : b * q₀ = a * p₀) (hΔA : |A - a| ≤ d) (hΔB : |B - b| ≤ d) :
    |p₀ * A - q₀ * B| ≤ (2 * (|p₀| + |q₀|) * d / m) * A := by
  have heq : p₀ * A - q₀ * B = p₀ * (A - a) - q₀ * (B - b) := by nlinarith [hcompat]
  have hh : |p₀ * A - q₀ * B| ≤ (|p₀| + |q₀|) * d := by
    rw [heq]
    calc
      _ ≤ |p₀ * (A - a)| + |q₀ * (B - b)| := abs_sub _ _
      _ = |p₀| * |A - a| + |q₀| * |B - b| := by rw [abs_mul, abs_mul]
      _ ≤ |p₀| * d + |q₀| * d := add_le_add
        (mul_le_mul_of_nonneg_left hΔA (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hΔB (abs_nonneg _))
      _ = _ := by ring
  have hC : 0 ≤ (|p₀| + |q₀|) * d := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hd
  have hmul := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * ((|p₀| + |q₀|) * d))
  apply hh.trans
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    m * ((|p₀| + |q₀|) * d) ≤ 2 * ((|p₀| + |q₀|) * d) * A := by nlinarith
    _ = m * ((2 * (|p₀| + |q₀|) * d / m) * A) := by field_simp

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333-L.334):
subtracting compatible constant scalar values from the vertical transport
has residual at most the edge error plus the coefficient mismatch bound.
This is the source's sigma_P/sqrt(r) estimate in derivative-weight form. -/
theorem vertical_corner_residual {η a b p₀ q₀ E M : ℝ}
    (R : Radius η a b (1 / 50)) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (z : Domain η) (data : ℝ)
    (hdata : |data - p₀| ≤ E)
    (hmismatch : ∀ t ∈ Ioo 0 z.1.2,
      |p₀ * radiusA η R.r (z.1.1, t) - q₀ * radiusB η R.r (z.1.1, t)| ≤
        M * radiusA η R.r (z.1.1, t)) :
    |p₀ - Real.sqrt (R.r (z.1.1, 0) / R.r z.1) * data -
      pField R (constantField η q₀) z| ≤ E + M := by
  let x := z.1.1
  let y := z.1.2
  let r := fun t => R.r (x, t)
  let A := fun t => radiusA η R.r (x, t)
  let B := fun t => radiusB η R.r (x, t)
  have hm : MapsTo (fun t : ℝ => (x, t)) (Icc 0 y) (quadrant η) :=
    fun t ht => ⟨z.2.1.1, ⟨ht.1, ht.2.trans z.2.1.2.2⟩⟩
  have hr : ContinuousOn r (Icc 0 y) :=
    R.regular.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hA : ContinuousOn A (Icc 0 y) :=
    R.continuous_A.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hB : ContinuousOn B (Icc 0 y) :=
    R.continuous_B.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hd : ∀ t ∈ Ioo 0 y, HasDerivAt r (A t) t := by
    intro t ht
    exact (R.hasDerivWithinAt_y z.2.1.1 ⟨ht.1.le, ht.2.le.trans z.2.1.2.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le z.2.1.2.2))
  have hpos : ∀ t ∈ Ioo 0 y, 0 < r t := by
    intro t ht
    exact R.pos (hm ⟨ht.1.le, ht.2.le⟩) (fun he => ht.1.ne' (congrArg Prod.snd he))
  have hAn : ∀ t ∈ Ioo 0 y, 0 ≤ A t :=
    fun t ht => (R.coefficients_pos (hm ⟨ht.1.le, ht.2.le⟩)).1.le
  have hkernel := gtAxc_sqrt_weight_integral z.2.1.2.1 hr hd hpos hAn
  let f := fun t => (p₀ * A t - q₀ * B t) / (2 * Real.sqrt (r t))
  have hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 y)) :=
    (((continuousOn_const.mul (hA.mono Ioo_subset_Icc_self)).sub
      (continuousOn_const.mul (hB.mono Ioo_subset_Icc_self))).div
      (continuousOn_const.mul (hr.mono Ioo_subset_Icc_self).sqrt)
      (fun t ht => (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hpos t ht))).ne')).aestronglyMeasurable
        measurableSet_Ioo
  have hbound : ∀ t ∈ Ioo 0 y, |f t| ≤ M * (A t / (2 * Real.sqrt (r t))) := by
    intro t ht
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hpos t ht)))]
    exact (div_le_div_of_nonneg_right (hmismatch t ht) (by positivity)).trans_eq (by ring)
  have hsig := gtAxc_dominated_sqrt_integral z.2.1.2.1 hr hd hpos hAn hf hbound
  have hs : 0 < Real.sqrt (R.r z.1) := Real.sqrt_pos.mpr (R.pos z.2.1 z.2.2)
  have hr0 : 0 ≤ R.r (x, 0) := R.nonneg ⟨z.2.1.1, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hqB : IntervalIntegrable (fun t => q₀ * B t / (2 * Real.sqrt (r t))) volume 0 y := by
    convert (hkernel.1.const_mul p₀).sub hsig.1 using 1
    funext t
    dsimp [f]
    ring
  have hsum : (∫ t in (0 : ℝ)..y, f t) =
      p₀ * (Real.sqrt (r y) - Real.sqrt (r 0)) -
        ∫ t in (0 : ℝ)..y, q₀ * B t / (2 * Real.sqrt (r t)) := by
    have heq : f = fun t => p₀ * (A t / (2 * Real.sqrt (r t))) -
      q₀ * B t / (2 * Real.sqrt (r t)) := by funext t; dsimp [f]; ring
    rw [heq, intervalIntegral.integral_sub (hkernel.1.const_mul p₀) hqB,
      intervalIntegral.integral_const_mul, hkernel.2]
  have hTP : pField R (constantField η q₀) z =
      (∫ t in (0 : ℝ)..y, q₀ * B t / (2 * Real.sqrt (r t))) / Real.sqrt (r y) := by
    rw [pField_apply]
    unfold transportP
    congr 1
    apply intervalIntegral.integral_congr_ae
    exact Filter.Eventually.of_forall fun t ht => by
      rw [uIoc_of_le z.2.1.2.1] at ht
      have hw : (x, t) ∈ quadrant η := hm ⟨ht.1.le, ht.2⟩
      have hn : (x, t) ≠ (0, 0) := fun he => ht.1.ne' (congrArg Prod.snd he)
      simp [representative, hw, hn, constantField, B, r, x, mul_comm]
  have hw : 0 ≤ Real.sqrt (R.r (x, 0) / R.r z.1) ∧
      Real.sqrt (R.r (x, 0) / R.r z.1) ≤ 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    exact (div_le_one (R.pos z.2.1 z.2.2)).mpr (R.edge_le z.2.1.1 z.2.1.2).2
  have hid : p₀ - Real.sqrt (R.r (x, 0) / R.r z.1) * data -
      pField R (constantField η q₀) z =
      (∫ t in (0 : ℝ)..y, f t) / Real.sqrt (r y) +
        Real.sqrt (R.r (x, 0) / R.r z.1) * (p₀ - data) := by
    rw [hTP, hsum, Real.sqrt_div hr0]
    have hsn : Real.sqrt (r y) ≠ 0 := hs.ne'
    field_simp
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  have hfirst : |(∫ t in (0 : ℝ)..y, f t) / Real.sqrt (r y)| ≤ M := by
    rw [abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    have hh := hsig.2
    have hzero := Real.sqrt_nonneg (r 0)
    nlinarith
  have hsecond : |Real.sqrt (R.r (x, 0) / R.r z.1) * (p₀ - data)| ≤ E := by
    rw [abs_mul, abs_of_nonneg hw.1, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hdata hw.1).trans (mul_le_of_le_one_left hE hw.2)
  linarith

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.334):
constant-field residuals respect interchange of the two null directions. -/
theorem pField_transpose_constant {η a b value : ℝ}
    (R : Radius η a b (1 / 50)) (z : Domain η) :
    pField (transposeRadius R) (constantField η value) (swapPoint z) =
      qField R (constantField η value) z := by
  have hc : swapField (constantField η value) = constantField η value := by ext; rfl
  have hr (w : ℝ × ℝ) : representative (constantField η value) (w.2, w.1) =
      representative (constantField η value) w := by
    have hh := congrFun (representative_swapField (constantField η value)) w
    rw [hc] at hh
    exact hh.symm
  rw [pField_apply, qField_apply]
  unfold transportP transportQ
  apply congrArg (fun v => v / Real.sqrt (R.r z.1))
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only [swapPoint] at ht
  rw [uIcc_of_le z.2.1.1.1] at ht
  dsimp only [transposeRadius, swapPoint]
  rw [radiusB_swap R (z := (z.1.2, t)) ⟨z.2.1.2, ⟨ht.1, ht.2.trans z.2.1.1.2⟩⟩,
    hr (t, z.1.2)]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333-L.334):
the symmetric sigma_Q/sqrt(r) residual is bounded by the outgoing edge
error plus the horizontal coefficient mismatch. -/
theorem horizontal_corner_residual {η a b p₀ q₀ E M : ℝ}
    (R : Radius η a b (1 / 50)) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (z : Domain η) (data : ℝ) (hdata : |data - q₀| ≤ E)
    (hmismatch : ∀ t ∈ Ioo 0 z.1.1,
      |q₀ * radiusB η R.r (t, z.1.2) - p₀ * radiusA η R.r (t, z.1.2)| ≤
        M * radiusB η R.r (t, z.1.2)) :
    |q₀ - Real.sqrt (R.r (0, z.1.2) / R.r z.1) * data -
      qField R (constantField η p₀) z| ≤ E + M := by
  have hm : ∀ t ∈ Ioo 0 (swapPoint z).1.2,
      |q₀ * radiusA η (transposeRadius R).r ((swapPoint z).1.1, t) -
        p₀ * radiusB η (transposeRadius R).r ((swapPoint z).1.1, t)| ≤
          M * radiusA η (transposeRadius R).r ((swapPoint z).1.1, t) := by
    intro t ht
    dsimp only [transposeRadius, swapPoint]
    rw [radiusA_swap R (z := (z.1.2, t)) ⟨z.2.1.2, ⟨ht.1.le, ht.2.le.trans z.2.1.1.2⟩⟩,
      radiusB_swap R (z := (z.1.2, t)) ⟨z.2.1.2, ⟨ht.1.le, ht.2.le.trans z.2.1.1.2⟩⟩]
    exact hmismatch t ht
  have hh := vertical_corner_residual (transposeRadius R) hE hM (swapPoint z) data hdata hm
  rw [pField_transpose_constant] at hh
  exact hh

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.335-L.337):
the two-step contraction bounds deviations from any constant scalar pair
by its two affine residuals. This is the quantitative version of the
closed-subspace argument at c; all operator estimates are landed Lemma K. -/
theorem corner_loop_bound {η a b γ : ℝ} (R : Radius η a b (1 / 50))
    (hγ : 0 ≤ γ) (hab : a / b ≤ γ) (hba : b / a ≤ γ)
    (P Q eP eQ cP cQ : Field η)
    (hP : P = eP + pField R Q) (hQ : Q = eQ + qField R P) :
    ‖P - cP‖ ≤ 3 * (‖cP - eP - pField R cQ‖ + 2 * γ * ‖cQ - eQ - qField R cP‖) ∧
      ‖Q - cQ‖ ≤ ‖cQ - eQ - qField R cP‖ + 2 * γ * ‖P - cP‖ := by
  let dP := P - cP
  let dQ := Q - cQ
  let ep := cP - eP - pField R cQ
  let eq := cQ - eQ - qField R cP
  have hq : dQ = -eq + qField R dP := by
    dsimp [dQ, eq, dP]
    rw [qField_sub, hQ]
    abel
  have hp : dP = -ep + pField R dQ := by
    dsimp [dP, ep, dQ]
    rw [pField_sub, hP]
    abel
  have hloop : dP = -ep - pField R eq + pField R (qField R dP) := by
    calc
      dP = -ep + pField R dQ := hp
      _ = -ep + pField R (-eq + qField R dP) := congrArg (fun v => -ep + pField R v) hq
      _ = -ep - pField R eq + pField R (qField R dP) := by
        have hneg : -eq + qField R dP = qField R dP - eq := by abel
        rw [hneg, pField_sub]
        abel
  have hnp : ‖dP‖ ≤ ‖ep‖ + 2 * γ * ‖eq‖ + (2 / 3) * ‖dP‖ := by
    have h1 := norm_add_le (-ep - pField R eq) (pField R (qField R dP))
    have h2 := norm_sub_le (-ep) (pField R eq)
    have h3 := pField_norm_le R hγ hba eq
    have h4 := pField_qField_norm_le R dP
    rw [← hloop] at h1
    rw [norm_neg] at h2
    linarith
  have hnq : ‖dQ‖ ≤ ‖eq‖ + 2 * γ * ‖dP‖ := by
    have h1 := norm_add_le (-eq) (qField R dP)
    have h2 := qField_norm_le R hγ hab dP
    rw [← hq, norm_neg] at h1
    linarith
  constructor
  · change ‖dP‖ ≤ 3 * (‖ep‖ + 2 * γ * ‖eq‖)
    linarith
  · exact hnq

end CriticalCollapse.AxcEU
