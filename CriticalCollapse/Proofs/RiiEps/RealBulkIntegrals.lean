module

public import CriticalCollapse.Proofs.RiiEps.RealBulk
public import CriticalCollapse.Proofs.RiiEps.RealParameter

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.1, T2): exact
integration of a real power on a negative interval. No integer exponent or
extension of the spacetime solution to zero is involved. -/
theorem negative_power_integral {a b p : ℝ} (hp : -1 < p) :
    (∫ t in a..b, (-t)^p) = ((-a)^(p+1)-(-b)^(p+1))/(p+1) := by
  calc
    _ = ∫ t in -b..-a, t^p := intervalIntegral.integral_comp_neg (fun t : ℝ => t^p)
    _ = _ := integral_rpow (Or.inl hp)

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.1, T2): the
positive-power primitive gives a uniform upper-endpoint bound, valid for
all real integration powers greater than minus one. -/
theorem negative_power_integral_upper {a b p : ℝ} (hp : -1 < p) (hb : b ≤ 0) :
    (∫ t in a..b, (-t)^p) ≤ (-a)^(p+1)/(p+1) := by
  rw [negative_power_integral hp]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (neg_nonneg.mpr hb) _)) (by linarith)

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.1, T2):
real powers below minus one also have their exact primitive on a closed
negative interval, which stays strictly away from the singular endpoint. -/
theorem negative_power_integral_away {a b p : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hp : p ≠ -1) :
    (∫ t in a..b, (-t)^p) = ((-a)^(p+1)-(-b)^(p+1))/(p+1) := by
  calc
    _ = ∫ t in -b..-a, t^p := intervalIntegral.integral_comp_neg (fun t : ℝ => t^p)
    _ = _ := integral_rpow (Or.inr ⟨hp,by
      intro hzero
      rw [uIcc_of_le (neg_le_neg hab)] at hzero
      linarith [hzero.1]⟩)

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.1, T2): for a
power below minus one, the incoming integral is controlled by its negative
curve endpoint rather than the initial cone. -/
theorem negative_power_integral_lower_endpoint {a b p : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hp : p < -1) :
    (∫ t in a..b, (-t)^p) ≤ (-b)^(p+1)/(-p-1) := by
  rw [negative_power_integral_away hab hb (ne_of_lt hp)]
  have hden : 0 < -p-1 := by linarith
  have hid : ((-a)^(p+1)-(-b)^(p+1))/(p+1) =
      ((-b)^(p+1)-(-a)^(p+1))/(-p-1) := by
    field_simp [show p+1 ≠ 0 by linarith,show -p-1 ≠ 0 by linarith]
    <;> ring
  rw [hid]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (neg_pos.mpr (hab.trans_lt hb)).le _)) hden.le

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.1, T1--T2):
the actual curvilinear monomial double integral is bounded by its printed
real-power primitive. K and beta describe V_C(t)=-K|t|^beta; uR is the
negative curve endpoint. Only the geometry of this closed integration
region is used. This helper proves an integral bound, not a PDE estimate. -/
theorem real_bulk_monomial_integral {u uR V K beta a b : ℝ}
    (hu : u ≤ uR) (huR : uR < 0) (hV : V ≤ 0) (hK : 0 < K)
    (hb : -1 < b) (he : -1 < a+beta*(b+1)) :
    (∫ t in u..uR, ∫ W in -(K*(-t)^beta)..V, (-t)^a*(-W)^b) ≤
      K^(b+1)/((b+1)*(a+beta*(b+1)+1)) * (-u)^(a+beta*(b+1)+1) := by
  let e := a+beta*(b+1)
  let A := K^(b+1)/(b+1)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg hK.le _) (by linarith)
  have ht (t : ℝ) (ht : t ∈ Icc u uR) : 0 < -t := neg_pos.mpr (ht.2.trans_lt huR)
  have hpow (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u uR) :=
    continuousOn_id.neg.rpow_const (fun t h => Or.inl (ht t h).ne')
  have hinner (t : ℝ) :
      (∫ W in -(K*(-t)^beta)..V, (-t)^a*(-W)^b) =
        (-t)^a*((K*(-t)^beta)^(b+1)-(-V)^(b+1))/(b+1) := by
    rw [intervalIntegral.integral_const_mul,negative_power_integral hb,neg_neg]
    ring
  have hF : ContinuousOn (fun t : ℝ =>
      (-t)^a*((K*(-t)^beta)^(b+1)-(-V)^(b+1))/(b+1)) (Icc u uR) := by
    exact ((hpow a).mul (((continuousOn_const.mul (hpow beta)).rpow_const
      (fun t h => Or.inl (mul_pos hK (Real.rpow_pos_of_pos (ht t h) _)).ne')).sub
        continuousOn_const)).div_const (b+1)
  have hG : ContinuousOn (fun t : ℝ => A*(-t)^e) (Icc u uR) :=
    continuousOn_const.mul (hpow e)
  have hpoint : ∀ t ∈ Icc u uR,
      (-t)^a*((K*(-t)^beta)^(b+1)-(-V)^(b+1))/(b+1) ≤ A*(-t)^e := by
    intro t ht'
    have hnonneg : 0 ≤ (-V)^(b+1) := Real.rpow_nonneg (neg_nonneg.mpr hV) _
    have hid : (-t)^a*(K*(-t)^beta)^(b+1)/(b+1) = A*(-t)^e := by
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg (ht t ht').le _),
        ← Real.rpow_mul (ht t ht').le]
      dsimp [A,e]
      rw [Real.rpow_add (ht t ht')]
      ring
    rw [← hid]
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ b+1)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hnonneg)
      (Real.rpow_nonneg (ht t ht').le a)
  have hbound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hu
    (hF.intervalIntegrable_of_Icc hu) (hG.intervalIntegrable_of_Icc hu) hpoint
  have heq : (∫ t in u..uR, ∫ W in -(K*(-t)^beta)..V, (-t)^a*(-W)^b) =
      ∫ t in u..uR, (-t)^a*((K*(-t)^beta)^(b+1)-(-V)^(b+1))/(b+1) := by
    apply intervalIntegral.integral_congr
    intro t ht'
    exact hinner t
  rw [← heq,intervalIntegral.integral_const_mul] at hbound
  have hh := mul_le_mul_of_nonneg_left
    (negative_power_integral_upper (a := u) (b := uR) he huR.le) hA
  calc
    _ ≤ A*(∫ t in u..uR, (-t)^e) := hbound
    _ ≤ A*((-u)^(e+1)/(e+1)) := hh
    _ = _ := by
      dsimp [A,e]
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
      ring

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.1, T2), uniform
coefficient helper: bounded real integration exponents and denominators
at least one give a single coefficient before the varying real parameter. -/
theorem real_bulk_monomial_uniform {u uR V K Kmax beta a q Q : ℝ}
    (hu : u ≤ uR) (huR : uR < 0) (hV : V ≤ 0) (hK : 0 < K)
    (hKmax : K ≤ Kmax) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (he : 1 ≤ a+beta*q+1) :
    (∫ t in u..uR, ∫ W in -(K*(-t)^beta)..V, (-t)^a*(-W)^(q-1)) ≤
      max 1 (Kmax^Q)*(-u)^(a+beta*q+1) := by
  have hq0 : 0 < q := by linarith
  have hKmax0 : 0 < Kmax := hK.trans_le hKmax
  have hpow : K^q ≤ max 1 (Kmax^Q) := by
    by_cases hlarge : 1 ≤ Kmax
    · exact ((Real.rpow_le_rpow hK.le hKmax hq0.le).trans
        (Real.rpow_le_rpow_of_exponent_le hlarge hqQ)).trans (le_max_right _ _)
    · exact (show K^q ≤ 1 by
        simpa using Real.rpow_le_rpow hK.le (hKmax.trans (le_of_not_ge hlarge)) hq0.le).trans
        (le_max_left _ _)
  have hden : 1 ≤ q*(a+beta*q+1) := by nlinarith
  have he0 : 0 < a+beta*q+1 := by linarith
  have hcoeff : K^q/(q*(a+beta*q+1)) ≤ max 1 (Kmax^Q) := by
    apply (div_le_iff₀ (mul_pos hq0 he0)).mpr
    exact hpow.trans (le_mul_of_one_le_right (by positivity) hden)
  have hh := real_bulk_monomial_integral (a := a) (b := q-1) (beta := beta)
    hu huR hV hK (by linarith) (by nlinarith)
  simp only [sub_add_cancel] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hcoeff
    (Real.rpow_nonneg (neg_pos.mpr (hu.trans_lt huR)).le _))

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE section 3.2, rows 5 and 7):
three actual squared-model double integrals in the A1 rerun, uniformly for
real m in [n-0.02,n]. The common coefficient is fixed before m and all
geometric endpoints. These are the model factors in Cauchy--Schwarz,
not a substituted hypothesis asserting the PDE energy improvement. -/
theorem real_bulk_A1_model_rows {n Kmax : ℝ} (hn : 4 ≤ n) :
    ∀ m : ℝ, n-0.02 ≤ m → m ≤ n →
    ∀ u uR V K : ℝ, u ≤ uR → uR < 0 → V ≤ 0 → 0 < K → K ≤ Kmax →
    let a := squareParameter m
    let alpha := alphaParameter m
    let beta := 2-alpha
    let C := max 1 (Kmax^(4*n-1))
    (∫ t in u..uR, ∫ W in -(K*(-t)^beta)..V,
      (-t)^(2*a)*(-W)^(2*m-2)) ≤ C*(-u)^(3*a+alpha+1) ∧
    (∫ t in u..uR, ∫ W in -(K*(-t)^beta)..V,
      (-t)^(1-2*alpha)*(-W)^(4*m-2)) ≤ C*(-u)^(4+2*a-alpha) ∧
    (∫ t in u..uR, ∫ _W in -(K*(-t)^beta)..V,
      (-t)^(2*a+5-2*alpha)) ≤ C*(-u)^(2*a+8-3*alpha) := by
  intro m hml hmn u uR V K hu huR hV hK hKmax a alpha beta C
  have hm := real_parameter_lower hn hml
  obtain ⟨ha0,ha1,halpha0,halpha1,_⟩ := real_bulk_ranges hm
  have hm0 : 0 < m := by linarith
  have hid := real_parameter_identities hm0
  have hI : beta*(2*m-1) = alpha+a := hid.2.2.1
  have hII : beta*(4*m-1) = alpha+2*a+2 := by
    have hh : 2*m*beta = a+2 := hid.2.1
    nlinarith only [hI,hh]
  have hE1 : 2*a+beta*(2*m-1)+1 = 3*a+alpha+1 := by linarith only [hI]
  have hE2 : 1-2*alpha+beta*(4*m-1)+1 = 4+2*a-alpha := by linarith only [hII]
  have hE3 : 2*a+5-2*alpha+beta*1+1 = 2*a+8-3*alpha := by dsimp [beta]; ring
  have hbound1 := real_bulk_monomial_uniform (a := 2*a) (q := 2*m-1) (Q := 4*n-1)
    (beta := beta) hu huR hV hK hKmax (by linarith) (by linarith)
    (by rw [hE1]; change 1 ≤ 3*squareParameter m+alphaParameter m+1; linarith)
  have hbound2 := real_bulk_monomial_uniform (a := 1-2*alpha) (q := 4*m-1) (Q := 4*n-1)
    (beta := beta) hu huR hV hK hKmax (by linarith) (by linarith)
    (by rw [hE2]; change 1 ≤ 4+2*squareParameter m-alphaParameter m; linarith)
  have hbound3 := real_bulk_monomial_uniform (a := 2*a+5-2*alpha) (q := 1) (Q := 4*n-1)
    (beta := beta) hu huR hV hK hKmax le_rfl (by linarith)
    (by rw [hE3]; change 1 ≤ 2*squareParameter m+8-3*alphaParameter m; linarith)
  rw [hE1] at hbound1
  rw [hE2] at hbound2
  rw [hE3] at hbound3
  refine ⟨?_,?_,?_⟩
  · simpa only [show 2*m-1-1 = 2*m-2 by ring] using hbound1
  · simpa only [show 4*m-1-1 = 4*m-2 by ring] using hbound2
  · simpa only [sub_self,Real.rpow_zero,mul_one] using hbound3

end CriticalCollapse.RiiEps
