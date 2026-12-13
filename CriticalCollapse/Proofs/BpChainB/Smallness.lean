module

public import CriticalCollapse.Proofs.BpChainB.Constants

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- Elementary threshold calculation used in. -/
theorem coefficient_rpow_le_one {a q v : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hv : 0 ≤ v) (hbound : v ≤ a ^ (-1 / q)) : a * v ^ q ≤ 1 := by
  have ht := Real.rpow_le_rpow hv hbound hq.le
  rw [← Real.rpow_mul ha.le] at ht
  have he : (-1 / q) * q = (-1 : ℝ) := by field_simp
  rw [he, Real.rpow_neg_one] at ht
  calc
    a * v ^ q ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left ht ha.le
    _ = 1 := mul_inv_cancel₀ ha.ne'

/-- Graph node BP-PERT#smallness-S1-S7 (5.3 and S1-S9): the explicit
source cutoff implies every smallness inequality. Its arguments contain no λ.
The three bounds on v₀ are precisely the corresponding entries in BP-BG's
source definition at. -/
theorem bpPert_smallness {p : ℕ} (hp : 2 ≤ p) {L U A v0 eps5 : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hA : 0 < A) (hv0 : 0 < v0)
    (heps5 : 0 < eps5) (hv01 : v0 ≤ 1) (hv0U : v0 ≤ U / 2000)
    (hv0LAU : v0 ≤ 1 / (40000 * L * A * U)) :
    0 < min 1 eps5 ∧ min 1 eps5 ≤ eps5 ∧ min 1 eps5 ≤ 1 ∧
    0 < v0Prime p L U A v0 ∧ v0Prime p L U A v0 ≤ v0 ∧
    ∀ v ∈ Set.Icc 0 (v0Prime p L U A v0),
      40000 * L * v ^ (3 / 4 : ℝ) + v ^ (1 / 4 : ℝ) * U ^ (1 / (5 * p) : ℝ) ≤ 1 ∧
      20 * v * U ≤ U ^ 2 ∧
      200 * v ^ (1 / 4 : ℝ) * U * A ≤ 1 ∧
      20 * L * U * A * v ≤ 1 / 2 ∧
      2000 * v ^ (1 / 6 : ℝ) * U ^ (1 / (5 * p) : ℝ) +
        1000000 * L * v ^ (2 / 3 : ℝ) ≤ 1 ∧
      20 * L * A * U * v ^ (3 / 4 : ℝ) +
        32 * A * v ^ ((5 * p - 6) / (60 * p) : ℝ) ≤ 1 ∧
      (Real.exp 2 * Cb p L U A) * v ^ (1 / 6 : ℝ) ≤ 1 ∧
      2 * (Real.exp 2 * Cb p L U A) * v ^ (1 / 2 : ℝ) +
        4 * v ^ (1 / 4 : ℝ) ≤ 9 ∧
      330000 * L * A * U * v ≤ 1 ∧
      26000000 * L * A * v ^ (19 / 20 : ℝ) ≤ 1 := by
  refine ⟨lt_min zero_lt_one heps5, min_le_right _ _, min_le_left _ _,
    v0Prime_pos p hL hU hA hv0, min_le_left _ _, ?_⟩
  intro v hv
  have hv' := hv.2
  unfold v0Prime at hv'
  rcases le_min_iff.mp hv' with ⟨hvv0, hv'⟩
  rcases le_min_iff.mp hv' with ⟨hn1, hv'⟩
  rcases le_min_iff.mp hv' with ⟨hn3, hv'⟩
  rcases le_min_iff.mp hv' with ⟨hn5, hv'⟩
  rcases le_min_iff.mp hv' with ⟨hn6, hv'⟩
  rcases le_min_iff.mp hv' with ⟨hn7, hv'⟩
  rcases le_min_iff.mp hv' with ⟨hn8, hn9⟩
  have hv1 := hvv0.trans hv01
  have hpowU : 0 < U ^ (1 / (5 * p) : ℝ) := Real.rpow_pos_of_pos hU _
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hnum : (0 : ℝ) < 5 * p - 6 := by linarith
  have hq : 0 < ((5 * p - 6) / (60 * p) : ℝ) := div_pos hnum (by positivity)
  have h1a : 80000 * L * v ^ (3 / 4 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    convert (le_min_iff.mp hn1).1 using 1; norm_num
  have h1b : (2 * U ^ (1 / (5 * p) : ℝ)) * v ^ (1 / 4 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    simpa [nu1] using (le_min_iff.mp hn1).2
  have h2 : 20 * v * U ≤ U ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hvv0.trans hv0U) hU.le
    nlinarith
  have h3 : (200 * A * U) * v ^ (1 / 4 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    simpa [nu3] using hn3
  have h4 : 20 * L * U * A * v ≤ 1 / 2 := by
    have h := hvv0.trans hv0LAU
    have hden : 0 < 40000 * L * A * U := by positivity
    have hmul := (le_div_iff₀ hden).mp h
    nlinarith
  have h5a : (4000 * U ^ (1 / (5 * p) : ℝ)) * v ^ (1 / 6 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    simpa [nu5] using (le_min_iff.mp hn5).1
  have h5b : (2000000 * L) * v ^ (2 / 3 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    convert (le_min_iff.mp hn5).2 using 1; norm_num
  have h6a : (40 * L * A * U) * v ^ (3 / 4 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    convert (le_min_iff.mp hn6).1 using 1; norm_num
  have h6b : (64 * A) * v ^ ((5 * p - 6) / (60 * p) : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) hq hv.1
    have he : -1 / ((5 * p - 6) / (60 * p) : ℝ) = -(60 * p) / (5 * p - 6) := by
      field_simp
    rw [he]
    exact (le_min_iff.mp hn6).2
  have hC : 0 < Real.exp 2 * Cb p L U A := mul_pos (Real.exp_pos _) (cb_pos p hL hU hA)
  have h7 : (Real.exp 2 * Cb p L U A) * v ^ (1 / 6 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one hC (by norm_num) hv.1
    simpa [nu7] using hn7
  have hvhalf : v ^ (1 / 2 : ℝ) ≤ v ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hv.1 hv1 (by norm_num) (by norm_num)
  have hvquart : v ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hv.1 hv1 (by norm_num)
  have h7' := mul_le_mul_of_nonneg_left hvhalf hC.le
  have h8 : 330000 * L * A * U * v ≤ 1 := by
    have hden : 0 < 330000 * L * A * U := by positivity
    calc
      (330000 * L * A * U) * v ≤ (330000 * L * A * U) * (330000 * L * A * U)⁻¹ :=
        mul_le_mul_of_nonneg_left hn8 hden.le
      _ = 1 := mul_inv_cancel₀ hden.ne'
  have h9 : (26000000 * L * A) * v ^ (19 / 20 : ℝ) ≤ 1 := by
    apply coefficient_rpow_le_one (by positivity) (by norm_num) hv.1
    convert hn9 using 1; norm_num [nu9]
  refine ⟨?_, h2, ?_, h4, ?_, ?_, h7, ?_, h8, h9⟩
  · linarith only [h1a, h1b]
  · linarith only [h3]
  · linarith only [h5a, h5b]
  · linarith only [h6a, h6b]
  · linarith only [h7, h7', hvquart]

/-- Graph node BP-PERT#smallness-S1-S7 (5.3): all S1-S9 for the exact
source constants v₀ and ε₅ of BP-BG. No field estimate or unproved predecessor
is required to verify the explicit numerical parameter choice. -/
theorem bpPert_smallness_source {p : ℕ} (hp : 2 ≤ p) {L U A v1 vGamma : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hA : 0 < A)
    (hv1 : 0 < v1) (hvGamma : 0 < vGamma) :
    let eps5 := backgroundEps5 L A
    let v0 := backgroundV0 L U A v1 vGamma
    0 < min 1 eps5 ∧ min 1 eps5 ≤ eps5 ∧ min 1 eps5 ≤ 1 ∧
    0 < v0Prime p L U A v0 ∧ v0Prime p L U A v0 ≤ v0 ∧
    ∀ v ∈ Set.Icc 0 (v0Prime p L U A v0),
      40000 * L * v ^ (3 / 4 : ℝ) + v ^ (1 / 4 : ℝ) * U ^ (1 / (5 * p) : ℝ) ≤ 1 ∧
      20 * v * U ≤ U ^ 2 ∧
      200 * v ^ (1 / 4 : ℝ) * U * A ≤ 1 ∧
      20 * L * U * A * v ≤ 1 / 2 ∧
      2000 * v ^ (1 / 6 : ℝ) * U ^ (1 / (5 * p) : ℝ) +
        1000000 * L * v ^ (2 / 3 : ℝ) ≤ 1 ∧
      20 * L * A * U * v ^ (3 / 4 : ℝ) +
        32 * A * v ^ ((5 * p - 6) / (60 * p) : ℝ) ≤ 1 ∧
      (Real.exp 2 * Cb p L U A) * v ^ (1 / 6 : ℝ) ≤ 1 ∧
      2 * (Real.exp 2 * Cb p L U A) * v ^ (1 / 2 : ℝ) +
        4 * v ^ (1 / 4 : ℝ) ≤ 9 ∧
      330000 * L * A * U * v ≤ 1 ∧
      26000000 * L * A * v ^ (19 / 20 : ℝ) ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps5 : 0 < backgroundEps5 L A := by unfold backgroundEps5; positivity
  have hv0 : 0 < backgroundV0 L U A v1 vGamma := by unfold backgroundV0; positivity
  apply bpPert_smallness hp hL hU hA hv0 heps5
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

end CriticalCollapse.BpChainB
