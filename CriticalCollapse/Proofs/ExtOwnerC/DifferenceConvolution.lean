module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
source L2267–2271: the actual forcing and full binomial convolution give
the normalized triangular integral inequality. The top pure jet enters
only through its L1 bound. No normalized inequality is a premise. -/
theorem difference_normalized_convolution (i : ℕ) {x e w η₁ η₄ L C_F V : ℝ}
    (H F : ℝ → ℝ) (phi du alpha beta : ℕ → ℝ → ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (he : 0 < e) (hw : 0 ≤ w)
    (hη : η₄ ≤ w+η₁) (hL : 0 ≤ L) (hC : 0 ≤ C_F) (hV : V ∈ Icc 0 1)
    (hH : ContinuousOn H (Icc 0 V))
    (hphi : ∀ j : ℕ, 1 ≤ j → j ≤ i+1 → ContinuousOn (phi j) (Icc 0 V))
    (hdu : ∀ j ≤ i, ContinuousOn (du j) (Icc 0 V))
    (halpha : ∀ t ∈ Icc 0 V, ∀ j ≤ i, |alpha j t| ≤ L*x^((j:ℝ)*w-1))
    (hbeta : ∀ t ∈ Icc 0 V, ∀ j : ℕ, 1 ≤ j → j ≤ i+1 → |beta j t| ≤ L*x^((j:ℝ)*w))
    (hpure : ∀ j ≤ i, (∫ t in 0..V, |phi (j+1) t|) ≤ e*V^(3/2:ℝ)*x^((j:ℝ)*w+η₄))
    (hforce : ∀ t ∈ Icc 0 V, |F t| ≤ C_F*e*t*x^(((i:ℝ)+1)*w+η₁-1))
    (heq : ∀ t ∈ Icc 0 V, 2*H t = F t-
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (alpha j t*phi (i-j+1) t+beta (j+1) t*du (i-j) t)) :
    |∫ t in 0..V, H t|/(e*x^((i:ℝ)*w+η₄-1)) ≤
      (C_F+(2:ℝ)^i*L)*V^(3/2:ℝ)+(2:ℝ)^i*L*
        (∫ t in 0..V, ∑ j ∈ Finset.range (i+1), |du j t|/(e*x^((j:ℝ)*w+η₄-1))) := by
  let W := e*x^((i:ℝ)*w+η₄-1)
  let z := fun j t => |du j t|/(e*x^((j:ℝ)*w+η₄-1))
  let S := fun t => ∑ j ∈ Finset.range (i+1), z j t
  let B := fun (j : ℕ) (t : ℝ) => L*x^((j:ℝ)*w-1)*|phi (i-j+1) t|+L*W*S t
  have hWp : 0 < W := mul_pos he (Real.rpow_pos_of_pos hx _)
  have hS : ContinuousOn S (Icc 0 V) := continuousOn_finsetSum _
    (fun j hj => (hdu j (by have := Finset.mem_range.mp hj; omega)).abs.div_const _)
  have hSp : ∀ t, 0 ≤ S t := fun t => Finset.sum_nonneg (fun j hj =>
    div_nonneg (abs_nonneg _) (by positivity))
  have hz (j : ℕ) (t : ℝ) : |du j t| = (e*x^((j:ℝ)*w+η₄-1))*z j t := by
    dsimp [z]
    field_simp [(ne_of_gt (mul_pos he (Real.rpow_pos_of_pos hx _)))]
  have hBc (j : ℕ) (hj : j ∈ Finset.range (i+1)) : ContinuousOn (B j) (Icc 0 V) := by
    have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
    exact (continuousOn_const.mul (hphi (i-j+1) (by omega) (by omega)).abs).add (hS.const_mul _)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (i+1)) (t : ℝ) (ht : t ∈ Icc 0 V) :
      |alpha j t*phi (i-j+1) t+beta (j+1) t*du (i-j) t| ≤ B j t := by
    have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (halpha t ht j hji) (abs_nonneg _)
    · rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (hbeta t ht (j+1) (by omega) (by omega)) (abs_nonneg _)).trans
      rw [hz (i-j) t]
      have hp : x^((↑(j+1):ℝ)*w)*x^((↑(i-j):ℝ)*w+η₄-1) =
          x^((i:ℝ)*w+η₄-1)*x^w := by
        rw [← Real.rpow_add hx,← Real.rpow_add hx]
        congr 1
        rw [Nat.cast_add,Nat.cast_sub hji,Nat.cast_one]
        ring
      have hw1 : x^w ≤ 1 := Real.rpow_le_one hx.le hx1 hw
      have hzi : z (i-j) t ≤ S t := Finset.single_le_sum
        (f := fun j => z j t)
        (fun j hj => div_nonneg (abs_nonneg _) (mul_nonneg he.le (Real.rpow_nonneg hx.le _)))
        (Finset.mem_range.mpr (by omega))
      change L*x^((↑(j+1):ℝ)*w)*(e*x^((↑(i-j):ℝ)*w+η₄-1)*z (i-j) t) ≤ L*W*S t
      calc
        _ = L*W*(x^w*z (i-j) t) := by
          rw [show L*x^((↑(j+1):ℝ)*w)*(e*x^((↑(i-j):ℝ)*w+η₄-1)*z (i-j) t) =
            (L*e*z (i-j) t)*(x^((↑(j+1):ℝ)*w)*x^((↑(i-j):ℝ)*w+η₄-1)) by ring,hp]
          dsimp [W]
          ring
        _ ≤ L*W*(1*S t) := mul_le_mul_of_nonneg_left
          (mul_le_mul hw1 hzi (by dsimp [z]; positivity) (by norm_num)) (by positivity)
        _ = _ := by ring
  have hpoint : ∀ t ∈ Icc 0 V, |H t| ≤ C_F*W*V+
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*B j t := by
    intro t ht
    have hp : x^(((i:ℝ)+1)*w+η₁-1) ≤ x^((i:ℝ)*w+η₄-1) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by nlinarith)
    have hfb : |F t| ≤ C_F*W*V := by
      apply (hforce t ht).trans
      calc
        _ ≤ C_F*e*V*x^((i:ℝ)*w+η₄-1) := mul_le_mul
          (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hp (Real.rpow_nonneg hx.le _) (mul_nonneg (mul_nonneg hC he.le) hV.1)
        _ = _ := by dsimp [W]; ring
    have hh : |2*H t| ≤ C_F*W*V+∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*B j t := by
      rw [heq t ht]
      apply (abs_sub _ _).trans
      apply add_le_add hfb
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hterm j hj t ht) (Nat.cast_nonneg _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith [abs_nonneg (H t)]
  have hBi (j : ℕ) (hj : j ∈ Finset.range (i+1)) :
      (∫ t in 0..V, B j t) ≤ L*W*V^(3/2:ℝ)+L*W*(∫ t in 0..V, S t) := by
    have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
    have hi : IntervalIntegrable (fun t => |phi (i-j+1) t|) MeasureTheory.volume 0 V :=
      ((hphi (i-j+1) (by omega) (by omega)).abs).intervalIntegrable_of_Icc hV.1
    dsimp only [B]
    rw [intervalIntegral.integral_add (hi.const_mul _)
      ((hS.const_mul _).intervalIntegrable_of_Icc hV.1),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    apply add_le_add _ le_rfl
    have hh := mul_le_mul_of_nonneg_left (hpure (i-j) (by omega))
      (show 0 ≤ L*x^((j:ℝ)*w-1) by positivity)
    apply hh.trans_eq
    dsimp only [W]
    rw [show L*x^((j:ℝ)*w-1)*(e*V^(3/2:ℝ)*x^((↑(i-j):ℝ)*w+η₄)) =
      L*e*V^(3/2:ℝ)*(x^((j:ℝ)*w-1)*x^((↑(i-j):ℝ)*w+η₄)) by ring,← Real.rpow_add hx]
    rw [Nat.cast_sub hji]
    have he' : (j:ℝ)*w-1+(((i:ℝ)-(j:ℝ))*w+η₄) = (i:ℝ)*w+η₄-1 := by ring
    rw [he']
    ring
  have hraw : |∫ t in 0..V, H t| ≤ W*((C_F+(2:ℝ)^i*L)*V^(3/2:ℝ)+
      (2:ℝ)^i*L*(∫ t in 0..V, S t)) := by
    have hiB : ∀ j ∈ Finset.range (i+1),
        IntervalIntegrable (fun t => (i.choose j:ℝ)*B j t) MeasureTheory.volume 0 V :=
      fun j hj => ((hBc j hj).const_mul _).intervalIntegrable_of_Icc hV.1
    have hv : V^2 ≤ V^(3/2:ℝ) := by
      by_cases hz : V = 0
      · subst V; norm_num
      · rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hV.1 (Ne.symm hz)) hV.2 (by norm_num)
    calc
      _ ≤ ∫ t in 0..V, |H t| := by simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := H) (μ := MeasureTheory.volume) hV.1
      _ ≤ ∫ t in 0..V, C_F*W*V+∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*B j t :=
        intervalIntegral.integral_mono_on hV.1 (hH.abs.intervalIntegrable_of_Icc hV.1)
          ((continuousOn_const.add (continuousOn_finsetSum _
            (fun j hj => (hBc j hj).const_mul _))).intervalIntegrable_of_Icc hV.1) hpoint
      _ = C_F*W*V^2+∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(∫ t in 0..V, B j t) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((continuousOn_finsetSum _ (fun j hj => (hBc j hj).const_mul _)).intervalIntegrable_of_Icc hV.1),
          intervalIntegral.integral_const,intervalIntegral.integral_finsetSum hiB]
        simp only [sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul]
        ring
      _ ≤ C_F*W*V^(3/2:ℝ)+∑ j ∈ Finset.range (i+1),
          (i.choose j:ℝ)*(L*W*V^(3/2:ℝ)+L*W*(∫ t in 0..V, S t)) :=
        add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
          (Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hBi j hj) (Nat.cast_nonneg _)))
      _ = _ := by
        rw [← Finset.sum_mul]
        have hchoose : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) = (2:ℝ)^i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [hchoose]
        ring
  exact (div_le_iff₀ hWp).2 (by nlinarith [hraw])

end CriticalCollapse.ExtOwnerC
