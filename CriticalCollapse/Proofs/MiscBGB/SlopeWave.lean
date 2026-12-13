module

public import CriticalCollapse.Proofs.MiscBGB.SlopeCalculus

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- S2-SLOPE-E (BDFAM-CLOSE section 2.2): differentiate the multiplied
scalar wave equation once in the outgoing direction. This supplies the
mixed second-outgoing scalar derivative from the solution equations. -/
theorem outgoing_null_wave_two {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hi : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * r p * partialV D (partialV D (partialU D phi)) p =
      -3 * partialV D r p * partialV D (partialU D phi) p -
      partialV D (partialU D r) p * partialV D phi p -
      partialU D r p * partialV D (partialV D phi) p -
      partialV D (partialV D r) p * partialU D phi p := by
  have hD := hs.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hp3 : ContDiffOn ℝ 3 phi D := hs.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 2 phi D := hp3.of_le (by norm_num)
  have dr := hr3.differentiableOn (by norm_num) p hp
  have dru := DoubleNull.differentiableWithinAt_partialU hr2 hD hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have dpu := DoubleNull.differentiableWithinAt_partialU hp2 hD hp
  have dpv := DoubleNull.differentiableWithinAt_partialV hp2 hD hp
  have dX := DoubleNull.differentiableWithinAt_partialV
    (Calc.contDiffOn_partialU hD hp3) hD hp
  have heq : EqOn
      (fun q => 2 * r q * partialV D (partialU D phi) q +
        partialU D r q * partialV D phi q + partialV D r q * partialU D phi q)
      (fun _ => (0 : ℝ)) D := by
    intro q hq
    have he := (hs.2.2.2.2.2.2 q hq).1
    rw [DoubleNull.partialU_partialV_comm hp2 hD hq (hi hq)] at he
    linarith
  have he := Calc.partialV_congr heq hp
  rw [DoubleNull.partialV_add
      (f := fun q => 2 * r q * partialV D (partialU D phi) q + partialU D r q * partialV D phi q)
      (g := fun q => partialV D r q * partialU D phi q) (hD p hp) (by fun_prop) (by fun_prop),
    DoubleNull.partialV_add
      (f := fun q => 2 * r q * partialV D (partialU D phi) q)
      (g := fun q => partialU D r q * partialV D phi q) (hD p hp) (by fun_prop) (by fun_prop),
    DoubleNull.partialV_mul (f := fun q => 2 * r q)
      (g := partialV D (partialU D phi)) (hD p hp) (by fun_prop) dX,
    GT03.partialV_const_mul 2 (hD p hp) dr,
    DoubleNull.partialV_mul (hD p hp) dru dpv,
    DoubleNull.partialV_mul (hD p hp) drv dpu] at he
  have hz : partialV D (fun _ => (0 : ℝ)) p = 0 := by simp [partialV]
  rw [hz] at he
  linarith

/-- S2-SLOPE-E weighted algebra (BDFAM-CLOSE section 2.2): the two
multiplied wave equations imply the crude U^-2 and U^-3 mixed bounds.
These are proof intermediates, with primitive jet inputs only. -/
theorem null_mixed_bounds {U M r ru rv ruv rvv pu pv pvv X Y : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hM : 1 ≤ M)
    (hr : M⁻¹ * U ≤ r) (hru : |ru| ≤ M) (hrv : |rv| ≤ M)
    (hruv : |ruv| ≤ M) (hrvv : |rvv| ≤ M)
    (hpu : |pu| ≤ M * U ^ (-1 : ℝ))
    (hpv : |pv| ≤ M * U ^ (-1 / 2 : ℝ))
    (hpvv : |pvv| ≤ M * U ^ (-1 / 2 : ℝ))
    (he : 2 * r * X = -(ru * pv + rv * pu))
    (he2 : 2 * r * Y = -3 * rv * X - ruv * pv - ru * pvv - rvv * pu) :
    |X| ≤ M ^ 3 * U ^ (-2 : ℝ) ∧
    |Y| ≤ (3 * M ^ 5) * U ^ (-3 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < r := (by positivity : 0 < M⁻¹ * U).trans_le hr
  have hUr : U ≤ M * r := by
    have h := mul_le_mul_of_nonneg_left hr hM0.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul] using h
  have hw {a b : ℝ} (hab : b ≤ a) : U ^ a ≤ U ^ b :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 hab
  have hpv1 : |pv| ≤ M * U ^ (-1 : ℝ) :=
    hpv.trans (mul_le_mul_of_nonneg_left (hw (by norm_num)) hM0.le)
  have hpvv1 : |pvv| ≤ M * U ^ (-1 : ℝ) :=
    hpvv.trans (mul_le_mul_of_nonneg_left (hw (by norm_num)) hM0.le)
  have hXm : 2 * r * |X| ≤ 2 * M ^ 2 * U ^ (-1 : ℝ) := by
    calc
      _ = |2 * r * X| := by rw [abs_mul, abs_of_pos (show 0 < 2 * r by positivity)]
      _ = |ru * pv + rv * pu| := by rw [he, abs_neg]
      _ ≤ |ru| * |pv| + |rv| * |pu| := by simpa [abs_mul] using abs_add_le (ru * pv) (rv * pu)
      _ ≤ M * (M * U ^ (-1 : ℝ)) + M * (M * U ^ (-1 : ℝ)) := by gcongr
      _ = _ := by ring
  have hX : |X| ≤ M ^ 3 * U ^ (-2 : ℝ) := by
    have hpow : U * U ^ (-2 : ℝ) = U ^ (-1 : ℝ) := by
      calc
        _ = U ^ (1 : ℝ) * U ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ ((1 : ℝ) + (-2)) := (Real.rpow_add hU _ _).symm
        _ = _ := by norm_num
    have h := mul_le_mul_of_nonneg_right hUr (by positivity : 0 ≤ 2 * M ^ 2 * U ^ (-2 : ℝ))
    rw [show U * (2 * M ^ 2 * U ^ (-2 : ℝ)) = 2 * M ^ 2 * U ^ (-1 : ℝ) by rw [← mul_assoc]; nlinarith [hpow]] at h
    nlinarith
  have hpv2 : |pv| ≤ M * U ^ (-2 : ℝ) :=
    hpv1.trans (mul_le_mul_of_nonneg_left (hw (by norm_num)) hM0.le)
  have hpvv2 : |pvv| ≤ M * U ^ (-2 : ℝ) :=
    hpvv1.trans (mul_le_mul_of_nonneg_left (hw (by norm_num)) hM0.le)
  have hpu2 : |pu| ≤ M * U ^ (-2 : ℝ) :=
    hpu.trans (mul_le_mul_of_nonneg_left (hw (by norm_num)) hM0.le)
  have hYm : 2 * r * |Y| ≤ (3 * M ^ 4 + 3 * M ^ 2) * U ^ (-2 : ℝ) := by
    calc
      _ = |2 * r * Y| := by rw [abs_mul, abs_of_pos (show 0 < 2 * r by positivity)]
      _ = |-3 * rv * X - ruv * pv - ru * pvv - rvv * pu| := congrArg abs he2
      _ ≤ 3 * |rv| * |X| + |ruv| * |pv| + |ru| * |pvv| + |rvv| * |pu| := by
        calc
          _ ≤ |-3 * rv * X - ruv * pv - ru * pvv| + |rvv * pu| := abs_sub _ _
          _ ≤ (|-3 * rv * X - ruv * pv| + |ru * pvv|) + |rvv * pu| := by gcongr; exact abs_sub _ _
          _ ≤ ((|-3 * rv * X| + |ruv * pv|) + |ru * pvv|) + |rvv * pu| := by gcongr; exact abs_sub _ _
          _ = _ := by simp [abs_mul]
      _ ≤ 3 * M * (M ^ 3 * U ^ (-2 : ℝ)) + M * (M * U ^ (-2 : ℝ)) +
          M * (M * U ^ (-2 : ℝ)) + M * (M * U ^ (-2 : ℝ)) := by gcongr
      _ = _ := by ring
  have hM2 : M ^ 2 ≤ M ^ 4 := by nlinarith [sq_nonneg (M ^ 2 - 1)]
  have hYm' : 2 * r * |Y| ≤ 6 * M ^ 4 * U ^ (-2 : ℝ) :=
    hYm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hpow : U * U ^ (-3 : ℝ) = U ^ (-2 : ℝ) := by
    calc
      _ = U ^ (1 : ℝ) * U ^ (-3 : ℝ) := by rw [Real.rpow_one]
      _ = U ^ ((1 : ℝ) + (-3)) := (Real.rpow_add hU _ _).symm
      _ = _ := by norm_num
  have h := mul_le_mul_of_nonneg_right hUr (by positivity : 0 ≤ 6 * M ^ 4 * U ^ (-3 : ℝ))
  have hepow : U * (6 * M ^ 4 * U ^ (-3 : ℝ)) = 6 * M ^ 4 * U ^ (-2 : ℝ) := by
    calc
      _ = 6 * M ^ 4 * (U * U ^ (-3 : ℝ)) := by ring
      _ = _ := by rw [hpow]
  rw [hepow] at h
  refine ⟨hX, ?_⟩
  nlinarith

end CriticalCollapse.MiscBGB
