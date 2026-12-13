module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2137–2140): integrating the full scalar convolution uses only L1
control of the highest pure jet. All binomial terms have the same weight. -/
theorem integrated_scalar_source_bound (i : ℕ) {x w L P Q V : ℝ}
    (F : ℝ → ℝ) (phi du alpha beta : ℕ → ℝ → ℝ)
    (hx : 0 < x) (hL : 0 ≤ L) (_hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hF : ContinuousOn F (Icc 0 V))
    (hphi : ∀ j : ℕ, 1 ≤ j → j ≤ i+1 → ContinuousOn (phi j) (Icc 0 V))
    (halpha : ∀ t ∈ Icc 0 V, ∀ j ≤ i, |alpha j t| ≤ L*x^((j:ℝ)*w-1))
    (hbeta : ∀ t ∈ Icc 0 V, ∀ j : ℕ, 1 ≤ j → j ≤ i+1 →
      |beta j t| ≤ L*x^((j:ℝ)*w))
    (hpure : ∀ j : ℕ, 1 ≤ j → j ≤ i+1 →
      (∫ t in 0..V, |phi j t|) ≤ P*V*x^((j:ℝ)*w))
    (hdu : ∀ t ∈ Icc 0 V, ∀ j ≤ i, |du j t| ≤ Q*x^((j:ℝ)*w-1))
    (heq : ∀ t ∈ Icc 0 V, 2*F t =
      -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (alpha j t*phi (i-j+1) t+beta (j+1) t*du (i-j) t))) :
    |∫ t in 0..V, F t| ≤ (2:ℝ)^i*L*(P+Q)*V*x^(((i:ℝ)+1)*w-1) := by
  let W := x^(((i:ℝ)+1)*w-1)
  let B := fun (j : ℕ) (t : ℝ) => L*x^((j:ℝ)*w-1)*|phi (i-j+1) t|+L*Q*W
  have hBc (j : ℕ) (hj : j ∈ Finset.range (i+1)) : ContinuousOn (B j) (Icc 0 V) := by
    have hji : j ≤ i := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    exact (continuousOn_const.mul (hphi (i-j+1) (by omega) (by omega)).abs).add continuousOn_const
  have hpoint : ∀ t ∈ Icc 0 V, |F t| ≤
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*B j t := by
    intro t ht
    have hterm (j : ℕ) (hj : j ∈ Finset.range (i+1)) :
        |alpha j t*phi (i-j+1) t+beta (j+1) t*du (i-j) t| ≤ B j t := by
      have hji : j ≤ i := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (halpha t ht j hji) (abs_nonneg _)
      · rw [abs_mul]
        apply (mul_le_mul (hbeta t ht (j+1) (by omega) (by omega))
          (hdu t ht (i-j) (by omega)) (abs_nonneg _) (by positivity)).trans_eq
        dsimp only [W]
        rw [show (L*x^((↑(j+1):ℝ)*w))*(Q*x^((↑(i-j):ℝ)*w-1)) =
          L*Q*(x^((↑(j+1):ℝ)*w)*x^((↑(i-j):ℝ)*w-1)) by ring,← Real.rpow_add hx]
        congr 2
        rw [Nat.cast_add,Nat.cast_sub hji,Nat.cast_one]
        ring
    have hh : |2*F t| ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*B j t := by
      rw [heq t ht,abs_neg]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith [abs_nonneg (F t)]
  have hBi (j : ℕ) (hj : j ∈ Finset.range (i+1)) :
      (∫ t in 0..V, B j t) ≤ L*(P+Q)*V*W := by
    have hji : j ≤ i := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    have hi : IntervalIntegrable (fun t => |phi (i-j+1) t|) MeasureTheory.volume 0 V :=
      ((hphi (i-j+1) (by omega) (by omega)).abs).intervalIntegrable_of_Icc hV
    dsimp only [B]
    rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left (hpure (i-j+1) (by omega) (by omega))
      (show 0 ≤ L*x^((j:ℝ)*w-1) by positivity)
    apply (add_le_add hh (le_refl (V*(L*Q*W)))).trans_eq
    dsimp only [W]
    rw [show L*x^((j:ℝ)*w-1)*(P*V*x^((↑(i-j+1):ℝ)*w)) =
      L*P*V*(x^((j:ℝ)*w-1)*x^((↑(i-j+1):ℝ)*w)) by ring,← Real.rpow_add hx]
    have he : (j:ℝ)*w-1+(↑(i-j+1):ℝ)*w = ((i:ℝ)+1)*w-1 := by
      rw [Nat.cast_add,Nat.cast_sub hji,Nat.cast_one]; ring
    rw [he]
    ring
  have hiB : ∀ j ∈ Finset.range (i+1),
      IntervalIntegrable (fun t => (i.choose j:ℝ)*B j t) MeasureTheory.volume 0 V :=
    fun j hj => ((hBc j hj).const_mul _).intervalIntegrable_of_Icc hV
  calc
    |∫ t in 0..V, F t| ≤ ∫ t in 0..V, |F t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := F) (μ := MeasureTheory.volume) hV
    _ ≤ ∫ t in 0..V, ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*B j t :=
      intervalIntegral.integral_mono_on hV (hF.abs.intervalIntegrable_of_Icc hV)
        (by
          exact ((continuousOn_finsetSum _ (fun j hj => (hBc j hj).const_mul _))).intervalIntegrable_of_Icc hV) hpoint
    _ = ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(∫ t in 0..V, B j t) := by
      rw [intervalIntegral.integral_finsetSum hiB]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(L*(P+Q)*V*W) :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hBi j hj) (Nat.cast_nonneg _))
    _ = _ := by
      rw [← Finset.sum_mul]
      have hh : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) = (2:ℝ)^i := by
        exact_mod_cast Nat.sum_range_choose i
      rw [hh]
      ring

end CriticalCollapse.ExtOwnerA
