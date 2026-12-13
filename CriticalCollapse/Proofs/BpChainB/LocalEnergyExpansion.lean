module

public import CriticalCollapse.Proofs.BpChainB.PowerIntegrals

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-LOC,: exact square-error control
from a first-order perturbation of a real scalar. -/
theorem square_error_le {f a d : ℝ} (hd : 0 ≤ d) (hf : |f-a| ≤ d) :
    |f^2-a^2| ≤ 2*|a| *d+d^2 := by
  have he : f^2-a^2 = 2*a*(f-a)+(f-a)^2 := by ring
  have hsq := pow_le_pow_left₀ (abs_nonneg (f-a)) hf 2
  rw [sq_abs] at hsq
  rw [he]
  have hh := abs_add_le (2*a*(f-a)) ((f-a)^2)
  simp only [abs_mul,abs_of_nonneg (sq_nonneg (f-a)),abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*|a| by positivity)
  nlinarith only [hh,hm,hsq]

/-- BP-PERT-LOC(d),: integrating an order-p
leading term with an order-(p+1) error produces the exact coefficient
1/(2p+1) and an omega bounded by a constant times v. The leading amplitude
A is nonzero; in the source application A=lambda*exp(b(u)). -/
theorem local_energy_expansion {p : ℕ} {sigma A R : ℝ} {f : ℝ → ℝ}
    (hA : A ≠ 0) (hR : 0 ≤ R) (hsigma : sigma ∈ Icc (0 : ℝ) 1)
    (hfc : ContinuousOn f (Icc 0 sigma))
    (herror : ∀ t ∈ Icc 0 sigma, |f t-A*t^p| ≤ R*|A| *t^(p+1)) :
    ∃ omega : ℝ → ℝ, ∀ v ∈ Icc 0 sigma,
      (∫ t in (0 : ℝ)..v, f t^2) =
        A^2*v^(2*p+1)*(1/((2*p+1 : ℕ) : ℝ)+omega v) ∧
      |omega v| ≤ (2*R+R^2)*v := by
  let C := 2*R+R^2
  let omega := fun v => if v = 0 then 0 else
    ((∫ t in (0 : ℝ)..v, f t^2)-A^2*v^(2*p+1)/((2*p+1 : ℕ) : ℝ))/(A^2*v^(2*p+1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : (0 : ℝ) < ((2*p+1 : ℕ) : ℝ) := by positivity
  refine ⟨omega,?_⟩
  intro v hv
  have hvnon := hv.1
  have hv1 : v ≤ 1 := hv.2.trans hsigma.2
  have hsub : Icc 0 v ⊆ Icc 0 sigma := Icc_subset_Icc le_rfl hv.2
  have hfi : IntervalIntegrable (fun t => f t^2) volume 0 v :=
    ((hfc.mono hsub).pow 2).intervalIntegrable_of_Icc hv.1
  have hpi (n : ℕ) : IntervalIntegrable (fun t : ℝ => t^n) volume 0 v :=
    (continuous_pow n).intervalIntegrable 0 v
  have hpoint : ∀ t ∈ Icc 0 v, |f t^2-A^2*t^(2*p)| ≤ C*A^2*t^(2*p+1) := by
    intro t ht
    have ht0 := ht.1
    have ht1 : t ≤ 1 := ht.2.trans hv1
    have hh := square_error_le (by positivity : 0 ≤ R*|A| *t^(p+1)) (herror t (hsub ht))
    have halg : 2*|A*t^p| *(R*|A| *t^(p+1))+(R*|A| *t^(p+1))^2 =
        (2*R+R^2*t)*A^2*t^(2*p+1) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
      have hp1 : t^(p+1) = t^p*t := pow_succ t p
      have hp2 : t^(2*p+1) = t^p*t^p*t := by rw [pow_succ,show 2*p = p+p by omega,pow_add]
      rw [hp1,hp2]
      calc
        _ = (2*R+R^2*t)*|A|^2*(t^p*t^p*t) := by ring
        _ = _ := by rw [sq_abs]
    have ha : (A*t^p)^2 = A^2*t^(2*p) := by rw [mul_pow,← pow_mul]; congr 2 <;> omega
    rw [ha,halg] at hh
    have hc : 2*R+R^2*t ≤ C := by dsimp [C]; nlinarith only [mul_le_mul_of_nonneg_left ht1 (sq_nonneg R)]
    have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ A^2*t^(2*p+1) by positivity)
    nlinarith only [hh,hm]
  have hi := intervalIntegral.integral_mono_on hv.1
    ((hfi.sub ((hpi (2*p)).const_mul (A^2))).abs)
    ((hpi (2*p+1)).const_mul (C*A^2)) hpoint
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun t => f t^2-A^2*t^(2*p)) (μ := volume) hv.1
  have hpow : (∫ t in (0 : ℝ)..v, A^2*t^(2*p)) = A^2*v^(2*p+1)/((2*p+1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp only [zero_pow (by omega : 2*p+1 ≠ 0),sub_zero]
    push_cast
    ring
  have hint : |(∫ t in (0 : ℝ)..v, f t^2)-A^2*v^(2*p+1)/((2*p+1 : ℕ) : ℝ)| ≤
      C*A^2*v^(2*p+2) := by
    have hh := habs.trans hi
    rw [intervalIntegral.integral_sub hfi ((hpi (2*p)).const_mul (A^2)),hpow,
      intervalIntegral.integral_const_mul,integral_pow] at hh
    simp only [zero_pow (by omega : 2*p+1+1 ≠ 0),sub_zero] at hh
    have hden1 : (1 : ℝ) ≤ ((2*p+1 : ℕ) : ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hnon : 0 ≤ C*A^2*v^(2*p+2) := by positivity
    have hdiv := div_le_self hnon hden1
    have hh' : |(∫ t in (0 : ℝ)..v, f t^2)-A^2*v^(2*p+1)/((2*p+1 : ℕ) : ℝ)| ≤
        C*A^2*v^(2*p+2)/(((2*p+1 : ℕ) : ℝ)+1) := by
      convert hh using 1 <;> ring
    exact hh'.trans hdiv
  by_cases hv0 : v = 0
  · subst v
    simp [omega]
  have hvp : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  have hscale : 0 < A^2*v^(2*p+1) := mul_pos (sq_pos_of_ne_zero hA) (pow_pos hvp _)
  have homega : omega v = ((∫ t in (0 : ℝ)..v, f t^2)-A^2*v^(2*p+1)/((2*p+1 : ℕ) : ℝ))/(A^2*v^(2*p+1)) := by
    simp only [omega,if_neg hv0]
  constructor
  · rw [homega]
    field_simp
    <;> ring
  · rw [homega,abs_div,abs_of_pos hscale]
    apply (div_le_iff₀ hscale).mpr
    calc
      _ ≤ C*A^2*v^(2*p+2) := hint
      _ = (2*R+R^2)*v*(A^2*v^(2*p+1)) := by dsimp [C]; rw [show 2*p+2 = (2*p+1)+1 by omega,pow_succ]; ring

end CriticalCollapse.BpChainB
