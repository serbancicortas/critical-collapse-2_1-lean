module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.P51x289

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk,
intermediate for L2278–2280 (P52-GAPS L219–225): the complete finite
commutator has the stated top transport weight. The inputs here are the
literal coefficient/low-jet bounds at one source point and the commuted
identity. Instantiating the coefficient bounds from the auxiliary export
is separate from this algebraic lemma. -/
theorem top_residual_bound (n : ℕ) {x V ε χ w η₁ η₄ B C_phi C_du C_F R F b : ℝ}
    (phi du alpha beta : ℕ → ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V) (hV1 : V ≤ 1) (hε : 0 < ε)
    (hη : η₁ ≤ η₄) (hB : 0 ≤ B) (hCphi : 0 ≤ C_phi) (hCdu : 0 ≤ C_du)
    (hF : |F| ≤ C_F*ε^χ*V*x^(((n:ℝ)+1)*w+η₁-1))
    (hb : |b| ≤ B*x^w)
    (hphi : ∀ i ≤ n, |phi i| ≤ C_phi*ε^χ*V^(3/2:ℝ)*x^((i:ℝ)*w+η₄))
    (hdu : ∀ i ≤ n, |du i| ≤ C_du*ε^χ*V^(3/2:ℝ)*x^((i:ℝ)*w+η₄-1))
    (halpha : ∀ j ∈ Finset.Icc 1 n, |alpha j| ≤ B*x^((j:ℝ)*w-1))
    (hbeta : ∀ j ∈ Finset.Icc 1 n, |beta (j+1)| ≤ B*x^(((j:ℝ)+1)*w))
    (heq : R = F-b*du n-∑ j ∈ Finset.Icc 1 n,
      (Nat.choose n j:ℝ)*(alpha j*phi (n-j+1)+beta (j+1)*du (n-j))) :
    |R| ≤ (C_F+B*C_du+(∑ j ∈ Finset.Icc 1 n, (Nat.choose n j:ℝ))*B*(C_phi+C_du))*
      ε^χ*V*x^(((n:ℝ)+1)*w+η₁-1) := by
  let P := ((n:ℝ)+1)*w+η₄-1
  let Q := ((n:ℝ)+1)*w+η₁-1
  let W := ε^χ*V*x^Q
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hVp : V^(3/2:ℝ) ≤ V := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hV hV1 (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (1:ℝ) ≤ 3/2)
  have hxp : x^P ≤ x^Q := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by dsimp [P,Q]; linarith)
  have hscale : ε^χ*V^(3/2:ℝ)*x^P ≤ W := by
    dsimp [W]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hVp (by positivity)) hxp
      (Real.rpow_nonneg hx.le _) (by positivity)
  have hproduct {a c C p q : ℝ} (hC : 0 ≤ C)
      (ha : |a| ≤ B*x^p) (hc : |c| ≤ C*ε^χ*V^(3/2:ℝ)*x^q)
      (he : p+q = P) : |a*c| ≤ B*C*W := by
    rw [abs_mul]
    calc
      _ ≤ (B*x^p)*(C*ε^χ*V^(3/2:ℝ)*x^q) := mul_le_mul ha hc (abs_nonneg _) (by positivity)
      _ = B*C*(ε^χ*V^(3/2:ℝ)*x^P) := by rw [← he,Real.rpow_add hx]; ring
      _ ≤ B*C*W := mul_le_mul_of_nonneg_left hscale (mul_nonneg hB hC)
  have hdiag : |b*du n| ≤ B*C_du*W :=
    hproduct hCdu hb (hdu n le_rfl) (by dsimp [P]; ring)
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      |alpha j*phi (n-j+1)+beta (j+1)*du (n-j)| ≤ B*(C_phi+C_du)*W := by
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hj0 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h1 := hproduct hCphi (halpha j hj) (hphi (n-j+1) (by omega))
      (by rw [Nat.cast_add,Nat.cast_sub hjn,Nat.cast_one]; dsimp [P]; ring)
    have h2 := hproduct hCdu (hbeta j hj) (hdu (n-j) (Nat.sub_le _ _))
      (by rw [Nat.cast_sub hjn]; dsimp [P]; ring)
    exact (abs_add_le _ _).trans (by nlinarith)
  have hsum : |∑ j ∈ Finset.Icc 1 n,
      (Nat.choose n j:ℝ)*(alpha j*phi (n-j+1)+beta (j+1)*du (n-j))| ≤
      (∑ j ∈ Finset.Icc 1 n, (Nat.choose n j:ℝ))*B*(C_phi+C_du)*W := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 n,
          |(Nat.choose n j:ℝ)*(alpha j*phi (n-j+1)+beta (j+1)*du (n-j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j:ℝ)*(B*(C_phi+C_du)*W) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [heq]
  have hh : |F-b*du n-∑ j ∈ Finset.Icc 1 n,
      (Nat.choose n j:ℝ)*(alpha j*phi (n-j+1)+beta (j+1)*du (n-j))| ≤
      |F-b*du n|+|∑ j ∈ Finset.Icc 1 n,
      (Nat.choose n j:ℝ)*(alpha j*phi (n-j+1)+beta (j+1)*du (n-j))| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (F-b*du n) 0
      (∑ j ∈ Finset.Icc 1 n, (Nat.choose n j:ℝ)*(alpha j*phi (n-j+1)+beta (j+1)*du (n-j)))
  have hh' : |F-b*du n| ≤ |F|+|b*du n| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le F 0 (b*du n)
  dsimp [W,Q] at hdiag hsum
  nlinarith

end CriticalCollapse.P51x289
