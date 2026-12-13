module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerA

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-phi,
algebraic intermediate for source L2145–2147: every term of the complete
scalar commutator has the same top transport weight. The coefficient is
uniform in the spacetime point and both rectangle endpoints. -/
theorem scalar_top_residual_bound (i : ℕ) {x w L P Q R b : ℝ}
    (phi du alpha beta : ℕ → ℝ)
    (hx : 0 < x) (hL : 0 ≤ L)
    (hb : |b| ≤ L*x^w)
    (hphi : ∀ j : ℕ, 1 ≤ j → j ≤ i → |phi j| ≤ P*x^((j:ℝ)*w))
    (hdu : ∀ j ≤ i, |du j| ≤ Q*x^((j:ℝ)*w-1))
    (halpha : ∀ j ∈ Finset.Icc 1 i, |alpha j| ≤ L*x^((j:ℝ)*w-1))
    (hbeta : ∀ j ∈ Finset.Icc 1 i, |beta (j+1)| ≤ L*x^(((j:ℝ)+1)*w))
    (heq : R = -b*du i-∑ j ∈ Finset.Icc 1 i,
      (Nat.choose i j:ℝ)*(alpha j*phi (i-j+1)+beta (j+1)*du (i-j))) :
    |R| ≤ (L*Q+(∑ j ∈ Finset.Icc 1 i, (Nat.choose i j:ℝ))*L*(P+Q))*
      x^(((i:ℝ)+1)*w-1) := by
  let W := x^(((i:ℝ)+1)*w-1)
  have hprod {a c C p q : ℝ} (ha : |a| ≤ L*x^p)
      (hc : |c| ≤ C*x^q) (he : p+q = ((i:ℝ)+1)*w-1) :
      |a*c| ≤ L*C*W := by
    rw [abs_mul]
    calc
      _ ≤ (L*x^p)*(C*x^q) := mul_le_mul ha hc (abs_nonneg _) (by positivity)
      _ = L*C*W := by
        rw [show (L*x^p)*(C*x^q) = (L*C)*(x^p*x^q) by ring,
          ← Real.rpow_add hx,he]
  have hdiag : |b*du i| ≤ L*Q*W := hprod hb (hdu i le_rfl) (by ring)
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 i) :
      |alpha j*phi (i-j+1)+beta (j+1)*du (i-j)| ≤ L*(P+Q)*W := by
    have hj0 := (Finset.mem_Icc.mp hj).1
    have hji := (Finset.mem_Icc.mp hj).2
    have h1 := hprod (halpha j hj) (hphi (i-j+1) (by omega) (by omega))
      (by rw [Nat.cast_add,Nat.cast_sub hji,Nat.cast_one]; ring)
    have h2 := hprod (hbeta j hj) (hdu (i-j) (Nat.sub_le _ _))
      (by rw [Nat.cast_sub hji]; ring)
    exact (abs_add_le _ _).trans (by nlinarith)
  have hsum : |∑ j ∈ Finset.Icc 1 i,
      (Nat.choose i j:ℝ)*(alpha j*phi (i-j+1)+beta (j+1)*du (i-j))| ≤
      (∑ j ∈ Finset.Icc 1 i, (Nat.choose i j:ℝ))*L*(P+Q)*W := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 i,
          |(Nat.choose i j:ℝ)*(alpha j*phi (i-j+1)+beta (j+1)*du (i-j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 i, (Nat.choose i j:ℝ)*(L*(P+Q)*W) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [heq,show -b*du i-(∑ j ∈ Finset.Icc 1 i,
      (Nat.choose i j:ℝ)*(alpha j*phi (i-j+1)+beta (j+1)*du (i-j))) =
    -(b*du i+(∑ j ∈ Finset.Icc 1 i,
      (Nat.choose i j:ℝ)*(alpha j*phi (i-j+1)+beta (j+1)*du (i-j)))) by ring,
    abs_neg]
  exact (abs_add_le _ _).trans (by dsimp only [W] at hdiag hsum; nlinarith)

end CriticalCollapse.ExtOwnerA
