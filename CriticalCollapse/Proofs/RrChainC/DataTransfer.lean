module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): the exact second and
third outgoing jet formulas when H'=-kappa L. The quotient L is retained
inside its checked products, rather than estimated by a false standalone bound. -/
theorem strip2Dt_jetConversion {S : Set ℝ} {H f : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 2 H S) (hf : ContDiffOn ℝ 3 f S)
    {V kappa L L1 : ℝ} (hV : V ∈ S)
    (hH1 : derivWithin H S V = -kappa*L)
    (hH2 : derivWithin (derivWithin H S) S V = -kappa*L1) :
    hatDerivative H S (hatDerivative H S f) V =
      Real.exp (-2*H V)*(derivWithin (derivWithin f S) S V+kappa*L*derivWithin f S V) ∧
    hatDerivative H S (hatDerivative H S (hatDerivative H S f)) V =
      Real.exp (-3*H V)*(derivWithin (derivWithin (derivWithin f S) S) S V+
        3*kappa*L*derivWithin (derivWithin f S) S V+
        kappa*(L1+2*kappa*L^2)*derivWithin f S V) := by
  constructor
  · rw [rrF1ChDef_second hS (hH.of_le (by norm_num)) (hf.of_le (by norm_num)) hV,hH1]
    ring_nf
  · rw [rrF1ChDef_third hS hH hf hV,hH1,hH2]
    ring_nf

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): substitution of the
Raychaudhuri quotient and its derivative produces every displayed radius
and scalar monomial, with the coefficients 2 and 5 and both kappa powers. -/
theorem strip2Dt_quotientIdentities {r rv rvv rvvv p pv pvv L L1 kappa : ℝ}
    (hrv : rv ≠ 0) (hL : L = r*p^2/rv)
    (hL1 : L1 = (rv*p^2+2*r*p*pv-L*rvv)/rv) :
    rvv+kappa*L*rv = rvv+kappa*r*p^2 ∧
    rvvv+3*kappa*L*rvv+kappa*(L1+2*kappa*L^2)*rv =
      rvvv+kappa*(rv*p^2+2*r*p*pv+2*r*p^2*rvv/rv)+2*kappa^2*r^2*p^4/rv ∧
    pv+kappa*L*p = pv+kappa*r*p^3/rv ∧
    pvv+3*kappa*L*pv+kappa*(L1+2*kappa*L^2)*p =
      pvv+kappa*(p^3+5*r*p^2*pv/rv-r*p^3*rvv/rv^2)+2*kappa^2*r^2*p^5/rv^2 := by
  rw [hL1,hL]
  constructor
  · field_simp
  constructor
  · field_simp
    ring_nf
  constructor
  · field_simp
  · field_simp
    ring_nf

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3, first checked product):
the complete scalar first-jet weight squared times T fits the radius
second-jet weight, for every n>=4, including V=0. -/
theorem strip2Dt_radiusSecondProduct {T W a m : ℝ} (hT : 0 < T)
    (hW : 0 ≤ W) :
    T*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))^2 ≤
      2*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) := by
  have hx : T*(T^(a+1))^2 = T^(2*a+3) := by
    calc
      _ = T^(1 : ℝ)*T^((a+1)*2) := by
        rw [Real.rpow_one,← Real.rpow_mul_natCast hT.le]
        norm_num
      _ = _ := by rw [← Real.rpow_add hT]; congr 1; ring_nf
  have hy : T*(W^(m-1)*T^(-(1 : ℝ)/2))^2 = W^(2*m-2) := by
    calc
      _ = W^((m-1)*2)*(T^(1 : ℝ)*T^((-(1 : ℝ)/2)*2)) := by
        rw [Real.rpow_one,mul_pow,← Real.rpow_mul_natCast hW,← Real.rpow_mul_natCast hT.le]
        ring_nf
      _ = W^(2*m-2) := by
        rw [← Real.rpow_add hT]
        norm_num
        congr 1
        ring_nf
  have hsum : (T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))^2 ≤
      2*((T^(a+1))^2+(W^(m-1)*T^(-(1 : ℝ)/2))^2) := by
    nlinarith [sq_nonneg (T^(a+1)-W^(m-1)*T^(-(1 : ℝ)/2))]
  have h := mul_le_mul_of_nonneg_left hsum hT.le
  have hmid : 0 ≤ T^(a+2)*W^(m-1-m/(a+2)) := by positivity
  nlinarith only [h,hx,hy,hmid]

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3, second checked product):
the cubic scalar quotient fits the full second scalar weight, for every
n>=4 including V=0; the explicit constant is four. -/
theorem strip2Dt_scalarSecondProduct {T W a m : ℝ} (hT : 0 < T)
    (hW : 0 ≤ W) (hm : 4 ≤ m) :
    T*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))^3/(T^(a+2)+W^(2*m-1)) ≤
      4*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) := by
  have hx : T*(T^(a+1))^3 = T^(a+2)*T^(2*a+2) := by
    calc
      _ = T^(1 : ℝ)*T^((a+1)*3) := by
        rw [Real.rpow_one,← Real.rpow_mul_natCast hT.le]
        norm_num
      _ = _ := by rw [← Real.rpow_add hT,← Real.rpow_add hT]; congr 1; ring_nf
  have hy : T*(W^(m-1)*T^(-(1 : ℝ)/2))^3 =
      W^(2*m-1)*(W^(m-2)*T^(-(1 : ℝ)/2)) := by
    calc
      _ = W^((m-1)*3)*(T^(1 : ℝ)*T^((-(1 : ℝ)/2)*3)) := by
        rw [Real.rpow_one,mul_pow,← Real.rpow_mul_natCast hW,← Real.rpow_mul_natCast hT.le]
        ring_nf
      _ = W^((2*m-1)+(m-2))*T^(-(1 : ℝ)/2) := by
        rw [← Real.rpow_add hT]
        congr 2 <;> ring_nf
      _ = _ := by rw [Real.rpow_add_of_nonneg hW (by linarith) (by linarith)]; ring_nf
  have hsum : (T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))^3 ≤
      4*((T^(a+1))^3+(W^(m-1)*T^(-(1 : ℝ)/2))^3) := by
    have hnonneg : 0 ≤ T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2) := by positivity
    nlinarith [mul_nonneg hnonneg (sq_nonneg (T^(a+1)-W^(m-1)*T^(-(1 : ℝ)/2)))]
  have h := mul_le_mul_of_nonneg_left hsum hT.le
  have hcross1 : 0 ≤ T^(a+2)*(W^(m-2)*T^(-(1 : ℝ)/2)) := by positivity
  have hcross2 : 0 ≤ W^(2*m-1)*T^(2*a+2) := by positivity
  rw [div_le_iff₀ (by positivity : 0 < T^(a+2)+W^(2*m-1))]
  nlinarith only [h,hx,hy,hcross1,hcross2]

end CriticalCollapse.RrChainC
