module

public import CriticalCollapse.Proofs.Flat.AB2Holder
public import CriticalCollapse.Proofs.Centre.AB3Formula
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Interval-length diagnostic for GT-CT-AB3

The constant in L.454 is asserted to
 depend on α alone, although L.450 and the node contract impose no length bound.
The smooth data exp(t-R) have uniformly bounded input norms on [0,R].
-/

@[expose] public section

namespace CriticalCollapse.Ab3H

open Real Set MeasureTheory intervalIntegral Filter Topology YClass CriticalCollapse.Abel
  CriticalCollapse.Abel2 CriticalCollapse.Centre CriticalCollapse.Flat

/-- Diagnostic for graph node GT-CT-AB3 (L.450–454): translated exponential data
on [0,R], used to test the asserted interval-independent constant. -/
noncomputable def lengthData (R t : ℝ) : ℝ := Real.exp (t - R)

/-- Graph node GT-CT-AB3 diagnostic (L.450): the test data are smooth. -/
lemma lengthData_smooth (R : ℝ) (n : ℕ) : ContDiff ℝ n (lengthData R) := by
  unfold lengthData
  fun_prop

/-- Graph node GT-CT-AB3 diagnostic (L.450): the derivative equals the data. -/
lemma lengthData_deriv (R t : ℝ) : HasDerivAt (lengthData R) (lengthData R t) t := by
  change HasDerivAt (fun x => Real.exp (x - R)) (Real.exp (t - R)) t
  simpa using ((hasDerivAt_id t).sub_const R).exp

/-- Graph node GT-CT-AB3 diagnostic (L.450): the derivative within [0,R] equals
exp(t-R), including the endpoints when R > 0. -/
lemma lengthData_derivWithin {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc 0 R) :
    derivWithin (lengthData R) (Icc 0 R) t = lengthData R t :=
  (lengthData_deriv R t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR t ht)

/-- Graph node GT-CT-AB3 diagnostic (L.454): the test data are bounded by one. -/
lemma lengthData_bounds {R t : ℝ} (ht : t ∈ Icc 0 R) :
    0 < lengthData R t ∧ lengthData R t ≤ 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith [ht.2])⟩

/-- Graph node GT-CT-AB3 diagnostic (L.454): the C¹ input norm is at most one,
independently of interval length. -/
lemma lengthData_ckNorm {R : ℝ} (hR : 0 < R) : ckNorm 1 R (lengthData R) ≤ 1 := by
  apply ckNorm_le (by norm_num)
  intro j hj t ht
  interval_cases j
  · simpa only [iteratedDerivWithin_zero, abs_of_pos (lengthData_bounds ht).1] using
      (lengthData_bounds ht).2
  · simpa only [iteratedDerivWithin_one, lengthData_derivWithin hR ht,
      abs_of_pos (lengthData_bounds ht).1] using (lengthData_bounds ht).2

/-- Graph node GT-CT-AB3 diagnostic (L.454): the data are 1-Lipschitz on [0,R]. -/
lemma lengthData_lipschitz {R x y : ℝ} (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) :
    |lengthData R x - lengthData R y| ≤ |x - y| := by
  have h := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := lengthData R)
    (fun t _ => (lengthData_deriv R t).hasDerivWithinAt)
    (fun t ht => by
      simpa only [Real.norm_eq_abs, abs_of_pos (lengthData_bounds ht).1] using
        (lengthData_bounds ht).2) hy hx
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- Graph node GT-CT-AB3 diagnostic (L.454): for 0 < α < 1, the derivative's
α-Hölder constant is at most one, independently of R. -/
lemma lengthData_holder {α R : ℝ} (hα : 0 < α ∧ α < 1) {x y : ℝ}
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) :
    |lengthData R x - lengthData R y| ≤ |x - y| ^ α := by
  by_cases he : x = y
  · simp [he, Real.zero_rpow hα.1.ne']
  have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 he)
  rcases le_or_gt |x - y| 1 with hsmall | hlarge
  · exact (lengthData_lipschitz hx hy).trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hd hsmall hα.2.le)
  · have hdiff : |lengthData R x - lengthData R y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(lengthData_bounds hx).1, (lengthData_bounds hx).2,
        (lengthData_bounds hy).1, (lengthData_bounds hy).2]
    exact hdiff.trans (Real.one_le_rpow hlarge.le hα.1.le)


/-- Graph node GT-CT-AB3 diagnostic (L.452): the unit-interval Marchaud term is
integrable under the node's Hölder hypothesis. -/
lemma ab3_marchaud_unit_integrable {α ℓ τ : ℝ} (hα : 1 / 2 < α) {q : ℝ → ℝ}
    (hH : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ C * |x - y| ^ α)
    (hτ : τ ∈ Ioc 0 ℓ) :
    IntervalIntegrable (fun x => (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)))
      volume 0 1 := by
  have hi := ((gtCtAb1_marchaud hα hH).2.2.2 τ hτ).comp_mul_left (c := τ)
  simp only [zero_div, div_self hτ.1.ne'] at hi
  refine (hi.const_mul (τ ^ (3 / 2 : ℝ))).congr ?_
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  change τ ^ (3 / 2 : ℝ) * ((q τ - q (τ * x)) * (τ - τ * x) ^ (-(3 / 2 : ℝ))) =
    (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  rw [show τ - τ * x = τ * (1 - x) by ring,
    Real.mul_rpow hτ.1.le (by linarith [hx.2])]
  have he : τ ^ (3 / 2 : ℝ) * τ ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hτ.1]; norm_num
  calc τ ^ (3 / 2 : ℝ) * ((q τ - q (τ * x)) *
        (τ ^ (-(3 / 2 : ℝ)) * (1 - x) ^ (-(3 / 2 : ℝ)))) =
      (τ ^ (3 / 2 : ℝ) * τ ^ (-(3 / 2 : ℝ))) *
        ((q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) := by ring
    _ = _ := by rw [he, one_mul]

/-- Graph node GT-CT-AB3 diagnostic (L.454): exact mass of the truncated singular
kernel, which grows as the square root of R. -/
lemma ab3_truncated_kernel {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in (0 : ℝ)..(1 - 1 / R), (1 - x) ^ (-(3 / 2 : ℝ)) =
      2 * R ^ (1 / 2 : ℝ) - 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have he0 : 0 < 1 / R := one_div_pos.2 hR0
  have he1 : 1 / R ≤ 1 := (div_le_one hR0).2 hR
  rw [intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (a := 0) (b := 1 - 1 / R) 1]
  rw [show (1 : ℝ) - (1 - 1 / R) = 1 / R by ring, sub_zero]
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
    rw [uIcc_of_le he1] at h0; linarith [h0.1]⟩)]
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.one_rpow]
  have he : (1 / R) ^ (-(1 / 2 : ℝ)) = R ^ (1 / 2 : ℝ) := by
    rw [one_div, Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv]
  rw [he]
  ring

/-- Graph node GT-CT-AB3 diagnostic (L.452–454): M1[exp(·-R)](R) is bounded below
by half the square root of R, despite the uniformly bounded input norms. -/
lemma lengthData_M1_lower {α R : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hR : 1 ≤ R) :
    (1 / 2) * R ^ (1 / 2 : ℝ) ≤ abelM1 (lengthData R) R := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : 0 < α := by linarith [hα.1]
  set b := 1 - 1 / R with hbdef
  have he0 : 0 < 1 / R := one_div_pos.2 hR0
  have he1 : 1 / R ≤ 1 := (div_le_one hR0).2 hR
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hH : ∃ C, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |lengthData R x - lengthData R y| ≤ C * |x - y| ^ α :=
    ⟨1, fun x hx y hy => by simpa using lengthData_holder ⟨ha, hα.2⟩ hx hy⟩
  let K : ℝ → ℝ := fun x => (lengthData R R - lengthData R (R * x)) *
    (1 - x) ^ (-(3 / 2 : ℝ))
  have hKi : IntervalIntegrable K volume 0 1 :=
    ab3_marchaud_unit_integrable hα.1 hH ⟨hR0, le_rfl⟩
  have hKa : IntervalIntegrable K volume 0 b := hKi.mono_set (by
    rw [uIcc_of_le hb0, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hb1)
  have hKb : IntervalIntegrable K volume b 1 := hKi.mono_set (by
    rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hb0 le_rfl)
  have hKnonneg : ∀ x ∈ Icc 0 1, 0 ≤ K x := by
    intro x hx
    have hq := (lengthData_bounds (R := R) ⟨mul_nonneg hR0.le hx.1,
      by nlinarith [hx.2]⟩).2
    have hq1 : lengthData R R = 1 := by simp [lengthData]
    exact mul_nonneg (by rw [hq1]; linarith)
      (Real.rpow_nonneg (by linarith [hx.2]) _)
  have htail : 0 ≤ ∫ x in b..1, K x :=
    intervalIntegral.integral_nonneg hb1 (fun x hx => hKnonneg x ⟨hb0.trans hx.1, hx.2⟩)
  have hker : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(3 / 2 : ℝ))) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb0]
    exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by
      have : x ≤ 1 - 1 / R := hx.2
      linarith))
  have hsmall : ∀ x ∈ Icc 0 b, (1 / 2 : ℝ) ≤ lengthData R R - lengthData R (R * x) := by
    intro x hx
    have hmul : R * x - R ≤ -1 := by
      have h := mul_le_mul_of_nonneg_left hx.2 hR0.le
      dsimp [b] at h
      have he : R * (1 - 1 / R) = R - 1 := by field_simp
      rw [he] at h
      linarith
    have hq : lengthData R (R * x) ≤ Real.exp (-1) := Real.exp_le_exp.2 hmul
    have he : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]
      simpa only [one_div] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le
    simpa only [lengthData, sub_self, Real.exp_zero] using (by linarith :
      (1 / 2 : ℝ) ≤ 1 - lengthData R (R * x))
  have hmono := intervalIntegral.integral_mono_on hb0 (hker.const_mul (1 / 2 : ℝ)) hKa
    (fun x hx => mul_le_mul_of_nonneg_right (hsmall x hx)
      (Real.rpow_nonneg (by linarith [hx.2]) _))
  rw [intervalIntegral.integral_const_mul, hbdef, ab3_truncated_kernel hR] at hmono
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hKa hKb
  have hB : 0 ≤ ∫ x in (0 : ℝ)..1, lengthData R (R * x) * (1 - x) ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hx.2]) _))
  have hq1 : lengthData R R = 1 := by simp [lengthData]
  unfold abelM1
  rw [hq1]
  simp only [K, hq1] at hmono hsplit htail
  linarith


/-- Graph node GT-CT-AB3 diagnostic (L.454): the α-Hölder seminorm of the test
data's within-derivative is bounded by one. -/
lemma lengthData_input_holder {α R : ℝ} (hα : 0 < α ∧ α < 1) (hR : 0 < R) :
    BddAbove (holderSet α R (derivWithin (lengthData R) (Icc 0 R))) ∧
    holderSemi α R (derivWithin (lengthData R) (Icc 0 R)) ≤ 1 := by
  have key : ∀ r ∈ holderSet α R (derivWithin (lengthData R) (Icc 0 R)), r ≤ 1 := by
    rintro r ⟨x, hx, y, hy, hne, rfl⟩
    rw [lengthData_derivWithin hR hx, lengthData_derivWithin hR hy]
    have hp := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne)) α
    rw [div_le_iff₀ hp, one_mul]
    exact lengthData_holder hα hx hy
  exact ⟨⟨1, key⟩, Real.sSup_le key (by norm_num)⟩

/-- Graph node GT-CT-AB3 diagnostic (L.452): the inverse's within-derivative at
R is M1 applied to the test data. -/
lemma lengthData_inverse_deriv {α R : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hR : 0 < R) :
    derivWithin (abelInverse R (lengthData R)) (Icc 0 R) R = abelM1 (lengthData R) R := by
  have ha : 0 < α := by linarith [hα.1]
  have hH : ∃ C, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |derivWithin (lengthData R) (Icc 0 R) x -
        derivWithin (lengthData R) (Icc 0 R) y| ≤ C * |x - y| ^ α := by
    refine ⟨1, fun x hx y hy => ?_⟩
    rw [lengthData_derivWithin hR hx, lengthData_derivWithin hR hy, one_mul]
    exact lengthData_holder ⟨ha, hα.2⟩ hx hy
  have hd := gtCtAb3_formula hα.1 hH R ⟨hR, le_rfl⟩
  have hnhds : Ioc 0 R ∈ 𝓝[Icc 0 R] R :=
    mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hR, fun y hy => ⟨hy.1, hy.2.2⟩⟩
  rw [(hd.mono_of_mem_nhdsWithin hnhds).derivWithin
    (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)]
  have hcomp : ∀ x ∈ uIcc (0 : ℝ) 1,
      derivWithin (lengthData R) (Icc 0 R) (R * x) = lengthData R (R * x) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact lengthData_derivWithin hR ⟨mul_nonneg hR.le hx.1, by nlinarith [hx.2]⟩
  have hB : (∫ x in (0 : ℝ)..1, derivWithin (lengthData R) (Icc 0 R) (R * x) *
      (1 - x) ^ (-(1 / 2 : ℝ))) =
      ∫ x in (0 : ℝ)..1, lengthData R (R * x) * (1 - x) ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_congr (fun x hx => by rw [hcomp x hx])
  have hK : (∫ x in (0 : ℝ)..1,
      (lengthData R R - derivWithin (lengthData R) (Icc 0 R) (R * x)) *
        (1 - x) ^ (-(3 / 2 : ℝ))) =
      ∫ x in (0 : ℝ)..1, (lengthData R R - lengthData R (R * x)) *
        (1 - x) ^ (-(3 / 2 : ℝ)) :=
    intervalIntegral.integral_congr (fun x hx => by rw [hcomp x hx])
  unfold abelM1
  rw [lengthData_derivWithin hR ⟨hR.le, le_rfl⟩, hB, hK]


/-- Graph node GT-CT-AB3, source obstruction:
there is no constant depending only on α that supplies even the asserted C¹
norm bound on unrestricted intervals. Consequently the full C^(1,β) bound
in the written node contract is false. The smooth counterexample is exp(t-R). -/
theorem gtCtAb3_no_uniform_length_bound {α : ℝ} (hα : 1 / 2 < α ∧ α < 1) :
    ¬ ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Icc 0 R) →
      BddAbove (holderSet α R (derivWithin f (Icc 0 R))) →
      ContDiffOn ℝ 1 (abelInverse R f) (Icc 0 R) ∧
      ckNorm 1 R (abelInverse R f) ≤
        C * (ckNorm 1 R f + holderSemi α R (derivWithin f (Icc 0 R))) := by
  rintro ⟨C, hC⟩
  set A := max C 0
  have hA : 0 ≤ A := le_max_right _ _
  set R := (4 * A + 2) ^ 2 with hRdef
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have ha : 0 < α := by linarith [hα.1]
  obtain ⟨hb, hs⟩ := lengthData_input_holder ⟨ha, hα.2⟩ hR
  obtain ⟨hF, hN⟩ := hC R hR (lengthData R) (lengthData_smooth R 1).contDiffOn hb
  have hq0 : 0 ≤ holderSemi α R (derivWithin (lengthData R) (Icc 0 R)) := by
    apply Real.sSup_nonneg
    rintro r ⟨x, hx, y, hy, hne, rfl⟩
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hinput : 0 ≤ ckNorm 1 R (lengthData R) +
      holderSemi α R (derivWithin (lengthData R) (Icc 0 R)) :=
    add_nonneg ckNorm_nonneg hq0
  have hinput2 : ckNorm 1 R (lengthData R) +
      holderSemi α R (derivWithin (lengthData R) (Icc 0 R)) ≤ 2 := by
    linarith [lengthData_ckNorm hR]
  have hupper : ckNorm 1 R (abelInverse R (lengthData R)) ≤ 2 * A := by
    calc ckNorm 1 R (abelInverse R (lengthData R)) ≤
        C * (ckNorm 1 R (lengthData R) +
          holderSemi α R (derivWithin (lengthData R) (Icc 0 R))) := hN
      _ ≤ A * (ckNorm 1 R (lengthData R) +
          holderSemi α R (derivWithin (lengthData R) (Icc 0 R))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hinput
      _ ≤ A * 2 := mul_le_mul_of_nonneg_left hinput2 hA
      _ = 2 * A := by ring
  have hlower := lengthData_M1_lower hα hR1
  have hnorm := abs_le_ckNorm (j := 1) hF le_rfl (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩)
  rw [iteratedDerivWithin_one, lengthData_inverse_deriv hα hR] at hnorm
  have hp : R ^ (1 / 2 : ℝ) = 4 * A + 2 := by
    rw [← Real.sqrt_eq_rpow, hRdef, Real.sqrt_sq (by positivity)]
  rw [hp] at hlower
  have habs := le_abs_self (abelM1 (lengthData R) R)
  linarith

end CriticalCollapse.Ab3H
