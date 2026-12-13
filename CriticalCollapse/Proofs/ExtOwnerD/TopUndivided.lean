module

public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryAlgebra

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-TOP: separating the
principal third scalar jet in the twice-commuted undivided wave equation
bounds its forcing by lower jets alone. The scales are arbitrary positive
numbers; the coefficient is independent of them. -/
theorem third_scalar_undivided_bound {x t C R Q : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (hC : 0 < C) (hR : 0 ≤ R) (_hQ : 0 ≤ Q)
    (r rU f g : ℕ → ℝ)
    (hr0 : x/C ≤ r 0)
    (hr : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → |r i| ≤ C*x*t^i)
    (hrU : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → |rU i| ≤ R*t^i)
    (hf : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → |f i| ≤ C*t^i)
    (hg : ∀ i ≤ 2, |g i| ≤ (Q/x)*t^i)
    (he : 2*Bnc04b.auxiliaryJetProduct 2 r (fun i => g (i+1)) =
      -Bnc04b.auxiliaryJetProduct 2 rU (fun i => f (i+1)) -
        Bnc04b.auxiliaryJetProduct 2 (fun i => r (i+1)) g) :
    |2*g 3+(rU 0/r 0)*f 3| ≤ (C*(10*C*Q+3*R*C)/x)*t^3 := by
  have hrp : 0 < r 0 := (div_pos hx hC).trans_le hr0
  have hprod (i j : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) (hj : j ≤ 2)
      (hij : i+j = 3) : |r i*g j| ≤ C*Q*t^3 := by
    rw [abs_mul]
    have hb := mul_le_mul (hr i hi hi3) (hg j hj) (abs_nonneg _) (by positivity)
    apply hb.trans_eq
    calc
      _ = C*Q*(t^i*t^j) := by field_simp
      _ = _ := by rw [← pow_add,hij]
  have hprodU (i j : ℕ) (hi : 1 ≤ i) (hi2 : i ≤ 2)
      (hj : 1 ≤ j) (hj2 : j ≤ 2) (hij : i+j = 3) :
      |rU i*f j| ≤ R*C*t^3 := by
    rw [abs_mul]
    have hb := mul_le_mul (hrU i hi hi2) (hf j hj hj2) (abs_nonneg _) (by positivity)
    apply hb.trans_eq
    calc
      _ = R*C*(t^i*t^j) := by ring
      _ = _ := by rw [← pow_add,hij]
  have h12 := hprod 1 2 (by omega) (by omega) (by omega) (by omega)
  have h21 := hprod 2 1 (by omega) (by omega) (by omega) (by omega)
  have h30 := hprod 3 0 (by omega) (by omega) (by omega) (by omega)
  have hU12 := hprodU 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hU21 := hprodU 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcancel : r 0*(rU 0/r 0*f 3) = rU 0*f 3 := by field_simp
  have hid : r 0*(2*g 3+(rU 0/r 0)*f 3) =
      -(5*(r 1*g 2)+4*(r 2*g 1)+2*(rU 1*f 2)+(rU 2*f 1)+(r 3*g 0)) := by
    norm_num [Bnc04b.auxiliaryJetProduct,Finset.sum_range_succ] at he
    rw [mul_add,hcancel]
    linear_combination he
  have hsum : |5*(r 1*g 2)+4*(r 2*g 1)+2*(rU 1*f 2)+(rU 2*f 1)+(r 3*g 0)| ≤
      (10*C*Q+3*R*C)*t^3 := by
    calc
      _ ≤ |5*(r 1*g 2)+4*(r 2*g 1)+2*(rU 1*f 2)+(rU 2*f 1)|+|r 3*g 0| := abs_add_le _ _
      _ ≤ (|5*(r 1*g 2)+4*(r 2*g 1)+2*(rU 1*f 2)|+|rU 2*f 1|)+|r 3*g 0| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|5*(r 1*g 2)+4*(r 2*g 1)|+|2*(rU 1*f 2)|)+|rU 2*f 1|)+|r 3*g 0| := by gcongr; exact abs_add_le _ _
      _ ≤ (((|5*(r 1*g 2)|+|4*(r 2*g 1)|)+|2*(rU 1*f 2)|)+|rU 2*f 1|)+|r 3*g 0| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by
        norm_num only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        simp only [abs_mul] at h12 h21 h30 hU12 hU21
        nlinarith [h12,h21,h30,hU12,hU21]
  have habs : r 0*|2*g 3+(rU 0/r 0)*f 3| ≤ (10*C*Q+3*R*C)*t^3 := by
    have hh := congrArg abs hid
    rw [abs_mul,abs_of_pos hrp,abs_neg] at hh
    rw [hh]
    exact hsum
  have hlow := mul_le_mul_of_nonneg_right hr0 (abs_nonneg (2*g 3+(rU 0/r 0)*f 3))
  have hb : |2*g 3+(rU 0/r 0)*f 3| ≤ ((10*C*Q+3*R*C)*t^3)/(x/C) :=
    (le_div_iff₀ (div_pos hx hC)).mpr (by nlinarith)
  exact hb.trans_eq (by field_simp)

end CriticalCollapse.ExtOwnerD
