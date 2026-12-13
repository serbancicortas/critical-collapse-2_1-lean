module

public import CriticalCollapse.Proofs.RrChainC.WeightSegment

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node RR-64-B-W (RR-64-B §4.2): simultaneous positive
weight comparisons preserve both the propagator ratio and the two-sided
kernel. The factor is K for the ratio and K squared for the kernel. -/
theorem rr64bW_weightConversion {K X Xe Xp Xpe Y Ye s : ℝ}
    (hK : 1 ≤ K) (hX : 0 < X) (hXp : 0 < Xp) (hY : 0 < Y) (hs : 0 < s)
    (hXe : X ≤ Xe) (hXe1 : Xe ≤ K*X)
    (hXpe : Xp ≤ Xpe) (hXpe1 : Xpe ≤ K*Xp)
    (hYe : Y ≤ Ye) (hYe1 : Ye ≤ K*Y) :
    (Xp+Y)/(K*(X+Y)) ≤ (Xpe+Ye)/(Xe+Ye) ∧
    (Xpe+Ye)/(Xe+Ye) ≤ K*(Xp+Y)/(X+Y) ∧
    ((Xp+Y)*Xp/((X+Y)^2*s))/K^2 ≤
      (Xpe+Ye)*Xpe/((Xe+Ye)^2*s) ∧
    (Xpe+Ye)*Xpe/((Xe+Ye)^2*s) ≤
      K^2*((Xp+Y)*Xp/((X+Y)^2*s)) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hXe0 : 0 < Xe := hX.trans_le hXe
  have hXpe0 : 0 < Xpe := hXp.trans_le hXpe
  have hYe0 : 0 < Ye := hY.trans_le hYe
  have hsum : X+Y ≤ Xe+Ye := add_le_add hXe hYe
  have hsum1 : Xe+Ye ≤ K*(X+Y) := by linarith only [hXe1,hYe1]
  have hsump : Xp+Y ≤ Xpe+Ye := add_le_add hXpe hYe
  have hsump1 : Xpe+Ye ≤ K*(Xp+Y) := by linarith only [hXpe1,hYe1]
  refine ⟨div_le_div₀ (by positivity) hsump (by positivity) hsum1,
    div_le_div₀ (by positivity) hsump1 (by positivity) hsum,?_,?_⟩
  · calc
      _ = (Xp+Y)*Xp/((K*(X+Y))^2*s) := by field_simp
      _ ≤ _ := div_le_div₀ (by positivity)
        (mul_le_mul hsump hXpe hXp.le (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hsum1 2) hs.le)
  · calc
      _ ≤ (K*(Xp+Y))*(K*Xp)/((X+Y)^2*s) :=
        div_le_div₀ (by positivity)
          (mul_le_mul hsump1 hXpe1 hXpe0.le (by positivity))
          (by positivity) (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hsum 2) hs.le)
      _ = _ := by ring

/-- Graph node RR-64-B-W (RR-64-B §4.2, conversion to background
exponents): a logarithmic width controls every downward exponent shift.
The resulting multiplier depends on the width bound, not on the base,
epsilon, or the unshifted exponent. -/
theorem rr64bW_shiftedPower {t eps d L b : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hd : 0 ≤ d) (hd1 : d ≤ 2*eps) (hwidth : eps*|Real.log t| ≤ L) :
    t^b ≤ t^(b-d) ∧ t^(b-d) ≤ Real.exp (2*L)*t^b := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have hexp : d*|Real.log t| ≤ 2*L := by
    have hh := mul_le_mul_of_nonneg_right hd1 (abs_nonneg (Real.log t))
    linarith only [hh,hwidth]
  have hp : t^(-d) = Real.exp (d*|Real.log t|) := by
    rw [Real.rpow_def_of_pos ht,abs_of_nonpos hlog]
    congr 1
    ring
  have hlo : 1 ≤ t^(-d) := by
    rw [hp,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hd (abs_nonneg _))
  have hhi : t^(-d) ≤ Real.exp (2*L) := by
    rw [hp]
    exact Real.exp_le_exp.mpr hexp
  rw [sub_eq_add_neg,Real.rpow_add ht]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg ht.le b)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg ht.le b)

end CriticalCollapse.RrChainC
