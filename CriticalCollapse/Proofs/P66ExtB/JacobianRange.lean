module

public import CriticalCollapse.Proofs.P66ExtB.Coordinates

@[expose] public section
namespace CriticalCollapse.P66ExtB

/-- Graph node P66-JAC (P66-CLOSE §2.2 Step 2): a negative power with
exponent between minus one and zero preserves reciprocal symmetric bounds. -/
theorem negativePower_range {B x s : ℝ} (hB : 1 ≤ B)
    (hx : B⁻¹ ≤ x) (hxB : x ≤ B) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    B⁻¹ ≤ x ^ (-s) ∧ x ^ (-s) ≤ B := by
  have hB0 : 0 < B := by linarith
  have hx0 : 0 < x := (inv_pos.mpr hB0).trans_le hx
  constructor
  · calc
      B⁻¹ = B ^ (-1 : ℝ) := (Real.rpow_neg_one B).symm
      _ ≤ B ^ (-s) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      _ ≤ x ^ (-s) := Real.rpow_le_rpow_of_nonpos hx0 hxB (by linarith)
  · calc
      x ^ (-s) ≤ (B⁻¹) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hB0) hx (by linarith)
      _ = B ^ s := by rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
      _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB hs1
      _ = B := Real.rpow_one B

/-- Graph node P66-JAC (P66-CLOSE §2.2 Step 2): the exact exponential
cutoff cancels the small epsilon in the coordinate exponent. -/
theorem cutoff_power_identity {ε q U : ℝ} (hε : 0 < ε)
    (hU : U = (2 : ℝ) ^ (-1/ε)) :
    U ^ (-(ε*(2-ε)*(q+2))) = (2 : ℝ) ^ ((2-ε)*(q+2)) := by
  rw [hU, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp

/-- Graph node P66-JAC (P66-CLOSE §2.2 Step 2, J0): numerical component: the defining
inverse Jacobian has the uniform interval [2/A²,128A²], with no assumed
Jacobian bound. G is the actual positive integrand base. -/
theorem inverseJacobian_range {ε q U A G : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : 1 ≤ A) (hU : U = (2 : ℝ) ^ (-1/ε))
    (hGlo : (2/A^2)*U^(q+2) ≤ G)
    (hGhi : G ≤ (2*A^2)*U^(q+2)) :
    (128*A^2)⁻¹ ≤ 2/A^2 ∧
      2/A^2 ≤ G ^ (-(ε*(2-ε))) ∧ G ^ (-(ε*(2-ε))) ≤ 128*A^2 := by
  have hA0 : 0 < A := by linarith
  have hA2 : 1 ≤ A^2 := one_le_pow₀ hA
  have hA2pos : 0 < A^2 := sq_pos_of_pos hA0
  have hU0 : 0 < U := by rw [hU]; positivity
  let s := ε*(2-ε)
  let t := U^(q+2)
  let x := G/t
  have ht : 0 < t := Real.rpow_pos_of_pos hU0 _
  have hs : 0 ≤ s := by dsimp [s]; exact mul_nonneg hε.le (by linarith)
  have hs1 : s ≤ 1 := by dsimp [s]; nlinarith [sq_nonneg (ε-1)]
  have hxlo : 2/A^2 ≤ x := (le_div_iff₀ ht).mpr hGlo
  have hxhi : x ≤ 2*A^2 := (div_le_iff₀ ht).mpr hGhi
  have hx0 : 0 < x := (div_pos (by norm_num) hA2pos).trans_le hxlo
  have hB : 1 ≤ 2*A^2 := by linarith
  have hBinv : (2*A^2)⁻¹ ≤ 2/A^2 := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*A^2) hA2pos).2
    nlinarith
  obtain ⟨hpxlo,hpxhi⟩ := negativePower_range hB (hBinv.trans hxlo) hxhi hs hs1
  have hFactor : (4 : ℝ) ≤ U ^ (-(s*(q+2))) ∧
      U ^ (-(s*(q+2))) ≤ 64 := by
    rw [show s*(q+2)=ε*(2-ε)*(q+2) by rfl, cutoff_power_identity hε hU]
    constructor
    · calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2-ε)*(q+2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    · calc
        _ ≤ (2 : ℝ) ^ (6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = 64 := by norm_num
  have hEq : G ^ (-s) = x ^ (-s) * U ^ (-(s*(q+2))) := by
    have hG : G = x*t := by dsimp [x]; field_simp
    rw [hG, Real.mul_rpow hx0.le ht.le]
    dsimp only [t]
    rw [← Real.rpow_mul hU0.le]
    congr 2
    ring
  refine ⟨?_,?_,?_⟩
  · rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < 128*A^2) hA2pos).2
    nlinarith
  · change 2/A^2 ≤ G ^ (-s)
    rw [hEq]
    calc
      _ = (2*A^2)⁻¹*4 := by field_simp; ring
      _ ≤ x ^ (-s) * U ^ (-(s*(q+2))) := mul_le_mul hpxlo hFactor.1 (by norm_num) (Real.rpow_nonneg hx0.le _)
  · change G ^ (-s) ≤ 128*A^2
    rw [hEq]
    calc
      _ ≤ (2*A^2)*64 := mul_le_mul hpxhi hFactor.2 (Real.rpow_nonneg hU0.le _) (by positivity)
      _ = _ := by ring

end CriticalCollapse.P66ExtB
