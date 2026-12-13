module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapEnergy
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

private theorem rr63C_intervalCauchySchwarz {u v : ℝ} {f g : ℝ → ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v))
    (hf0 : ∀ t ∈ Icc u v, 0 ≤ f t) (hg0 : ∀ t ∈ Icc u v, 0 ≤ g t) :
    (∫ t in u..v, f t*g t) ≤
      Real.sqrt (∫ t in u..v, (f t)^2) * Real.sqrt (∫ t in u..v, (g t)^2) := by
  rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_of_le huv]
  have hfa := hf.mono Ioc_subset_Icc_self
  have hga := hg.mono Ioc_subset_Icc_self
  have hfm : MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioc u v)) := by
    rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq (hfa.aestronglyMeasurable measurableSet_Ioc)]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
      ((hf.pow 2).intervalIntegrable_of_Icc huv)
  have hgm : MemLp g (ENNReal.ofReal 2) (volume.restrict (Ioc u v)) := by
    rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq (hga.aestronglyMeasurable measurableSet_Ioc)]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
      ((hg.pow 2).intervalIntegrable_of_Icc huv)
  have hlo := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hf0 t (Ioc_subset_Icc_self ht)))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hg0 t (Ioc_subset_Icc_self ht)))
    hfm hgm
  simpa only [Real.rpow_two, show (1 : ℝ)/2 = 1/2 by rfl, ← Real.sqrt_eq_rpow] using hlo

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C3):
the coefficient in the logarithmic difference equation is Lipschitz in
the radius and the outgoing radius jet. -/
theorem rr63C_logRadiusQuotient {r rE rv rvE : ℝ}
    (hr : 0 ≤ r) (hp : 1/4 ≤ rv) (hpE : 1/4 ≤ rvE) :
    |rE/rvE-r/rv| ≤ 4*|rE-r|+16*r*|rvE-rv| := by
  have hp0 : 0 < rv := by linarith
  have hpE0 : 0 < rvE := by linarith
  have hprod : 1/16 ≤ rv*rvE := by
    nlinarith only [mul_le_mul hp hpE (by norm_num : (0 : ℝ) ≤ 1/4) hp0.le]
  have hid : rE/rvE-r/rv = (rE-r)/rvE+r*(rv-rvE)/(rv*rvE) := by
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hpE0,div_le_iff₀ hpE0]
    nlinarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (rE-r)),
      mul_le_mul_of_nonneg_left hpE (abs_nonneg (rE-r))]
  · rw [abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos (mul_pos hp0 hpE0),
      abs_sub_comm rv rvE,div_le_iff₀ (mul_pos hp0 hpE0)]
    have H := mul_le_mul_of_nonneg_left hprod (mul_nonneg hr (abs_nonneg (rvE-rv)))
    nlinarith only [H]

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C3):
expanding the scalar difference against the background trace leaves a
linear scalar term and an energy-controlled square. The majorant uses
the background trace, the two radius differences and no separate pointwise
estimate for the perturbed scalar trace. -/
theorem rr63C_logDerivativeMajorant {r rE rv rvE U V P b A e K B : ℝ}
    (hr : 0 ≤ r) (hU : 0 < U) (hV : 0 < V) (hP : 0 ≤ P)
    (hrU : r ≤ U) (hrE0 : 0 ≤ rE) (hrE : rE ≤ 3*r)
    (hp : 1/4 ≤ rv) (hpE : 1/4 ≤ rvE)
    (he : 0 ≤ e) (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (hR : |rE-r| ≤ K*e*r^2*U) (hRv : |rvE-rv| ≤ K*e*r^2*P)
    (hb : |b| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) :
    |rE/rvE*(b+A)^2-r/rv*b^2| ≤
      16*K*B^2*(e*r^2*V⁻¹+e*r^2*P*V⁻¹)+
      24*B*r*|A| *(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))+12*r*A^2 := by
  have hpE0 : 0 < rvE := by linarith
  have hratio0 := div_nonneg hrE0 hpE0.le
  have hratio : rE/rvE ≤ 12*r := by
    apply (div_le_iff₀ hpE0).2
    have H := mul_le_mul_of_nonneg_left hpE hr
    nlinarith only [H,hrE]
  have hdiff := (rr63C_logRadiusQuotient hr hp hpE).trans (add_le_add
    (mul_le_mul_of_nonneg_left hR (by norm_num))
    (mul_le_mul_of_nonneg_left hRv (by positivity : 0 ≤ 16*r)))
  have hsq : b^2 ≤ B^2*(U⁻¹*V⁻¹) := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow,mul_pow,← Real.rpow_mul_natCast hU.le,← Real.rpow_mul_natCast hV.le] at H
    norm_num only [Nat.cast_ofNat,show -(1:ℝ)/2*2 = -1 by ring,Real.rpow_neg_one] at H
    convert H using 1
    ring
  have hcalc : (4*(K*e*r^2*U)+16*r*(K*e*r^2*P))*(B^2*(U⁻¹*V⁻¹)) ≤
      16*K*B^2*(e*r^2*V⁻¹+e*r^2*P*V⁻¹) := by
    have H := mul_le_mul_of_nonneg_right hrU
      (show 0 ≤ (16*r^2*(K*e*P))*(B^2*(U⁻¹*V⁻¹)) by positivity)
    have E : U*U⁻¹ = 1 := mul_inv_cancel₀ hU.ne'
    have hA : 0 ≤ K*B^2*(e*r^2*V⁻¹) := by positivity
    calc
      _ ≤ (4*(K*e*r^2*U)+16*U*(K*e*r^2*P))*(B^2*(U⁻¹*V⁻¹)) := by
        linarith only [H,show
          (r-U)*((16*r^2*(K*e*P))*(B^2*(U⁻¹*V⁻¹))) =
          (4*(K*e*r^2*U)+16*r*(K*e*r^2*P))*(B^2*(U⁻¹*V⁻¹))-
          (4*(K*e*r^2*U)+16*U*(K*e*r^2*P))*(B^2*(U⁻¹*V⁻¹)) by ring]
      _ = 4*K*B^2*(e*r^2*V⁻¹)+16*K*B^2*(e*r^2*P*V⁻¹) := by
        rw [show (4*(K*e*r^2*U)+16*U*(K*e*r^2*P))*(B^2*(U⁻¹*V⁻¹)) =
          (U*U⁻¹)*(4*K*B^2*(e*r^2*V⁻¹)+16*K*B^2*(e*r^2*P*V⁻¹)) by ring,E,one_mul]
      _ ≤ _ := by nlinarith only [hA]
  have hT1 : |(rE/rvE-r/rv)*b^2| ≤ 16*K*B^2*(e*r^2*V⁻¹+e*r^2*P*V⁻¹) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact (mul_le_mul hdiff hsq (sq_nonneg b) (by positivity)).trans hcalc
  have hT2 : |rE/rvE*(2*b*A)| ≤
      24*B*r*|A| *(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) := by
    rw [abs_mul,abs_of_nonneg hratio0,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ (12*r)*(2*(B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))*|A|) := by gcongr
      _ = _ := by ring
  have hT3 : |rE/rvE*A^2| ≤ 12*r*A^2 := by
    rw [abs_mul,abs_of_nonneg hratio0,abs_of_nonneg (sq_nonneg A)]
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg A)
  rw [show rE/rvE*(b+A)^2-r/rv*b^2 =
    (rE/rvE-r/rv)*b^2 + rE/rvE*(2*b*A) + rE/rvE*A^2 by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith only [hT1,hT2,hT3])

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C3):
the outgoing logarithmic difference is bounded by a logarithmic radius
integral, a power radius integral, and the first and square-root powers of
the outgoing scalar energy. -/
theorem rr63C_logTrace {u v a R eps B₀ B₁ B₂ E : ℝ} {ell dℓ A : ℝ → ℝ}
    (huv : u ≤ v) (hv : v < 0) (ha : 0 < a)
    (hR : 0 ≤ R) (he : 0 ≤ eps) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hdℓ : ContinuousOn dℓ (Icc u v)) (hA : ContinuousOn A (Icc u v))
    (hFTC : (∫ t in u..v, dℓ t) = ell v)
    (hE : (∫ t in u..v, (A t)^2) ≤ E)
    (hbound : ∀ t ∈ Ioo u v,
      |dℓ t| ≤ B₀*eps*R^2*(|t|⁻¹+|u|^a*|t|^(-a-1))+
        B₁*R*(|A t| *(|u|^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2)))+B₂*R*(A t)^2) :
    |ell v| ≤ B₀*eps*R^2*(Real.log (|u|/|v|)+|u/v|^a/a)+
      B₁*R*(Real.sqrt E * Real.sqrt (|u|⁻¹*Real.log (|u|/|v|)))+B₂*R*E := by
  have hU := abs_pos.mpr (huv.trans_lt hv).ne
  have hV := abs_pos.mpr hv.ne
  let w := fun t : ℝ => |u|^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2)
  let k := fun t : ℝ => |t|⁻¹+|u|^a*|t|^(-a-1)
  have hPn (b : ℝ) : ContinuousOn (fun t : ℝ => |t|^b) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const
      (fun _ ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  have hw : ContinuousOn w (Icc u v) := (hPn _).const_mul _
  have hI := continuous_abs.continuousOn.inv₀ (s := Icc u v)
    (fun _ ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  have hk : ContinuousOn k (Icc u v) := hI.add ((hPn _).const_mul _)
  have hkI := hk.intervalIntegrable_of_Icc (μ := volume) huv
  have hAwI := (hA.abs.mul hw).intervalIntegrable_of_Icc (μ := volume) huv
  have hA₂I := (hA.pow 2).intervalIntegrable_of_Icc (μ := volume) huv
  have hWsq : (∫ t in u..v, (w t)^2) = |u|⁻¹*Real.log (|u|/|v|) := by
    calc
      _ = ∫ t in u..v, |u|⁻¹*|t|⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le huv] at ht
        dsimp only [w]
        rw [mul_pow,← Real.rpow_mul_natCast hU.le,
          ← Real.rpow_mul_natCast (abs_nonneg t)]
        norm_num only [Nat.cast_ofNat,show -(1:ℝ)/2*2 = -1 by ring,Real.rpow_neg_one]
      _ = _ := by rw [intervalIntegral.integral_const_mul,Ri211.integral_abs_inv huv hv]
  have hCS := rr63C_intervalCauchySchwarz huv hA.abs hw
    (fun t _ => abs_nonneg (A t)) (fun _ _ => by dsimp [w]; positivity)
  simp only [sq_abs,hWsq] at hCS
  have hCS' := hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))
  have hkBound : (∫ t in u..v, k t) ≤ Real.log (|u|/|v|)+|u/v|^a/a := by
    dsimp only [k]
    rw [intervalIntegral.integral_add (f := fun t : ℝ => |t|⁻¹)
      (g := fun t : ℝ => |u|^a*|t|^(-a-1)) (hI.intervalIntegrable_of_Icc huv)
      (((hPn (-a-1)).const_mul _).intervalIntegrable_of_Icc huv),
      intervalIntegral.integral_const_mul,Ri211.integral_abs_inv huv hv]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ |u|^a*(|v|^(-a)/a) :=
        mul_le_mul_of_nonneg_left (Ri211.integral_negative_power huv hv ha) (by positivity)
      _ = _ := by
        rw [abs_div,Real.div_rpow hU.le hV.le,Real.rpow_neg hV.le,
          div_eq_mul_inv (|u|^a) (|v|^a),mul_div_assoc]
  have hsum := (hkI.const_mul (B₀*eps*R^2)).add (hAwI.const_mul (B₁*R))
  have HI := intervalIntegral.integral_mono_on_of_le_Ioo huv (hdℓ.abs.intervalIntegrable_of_Icc huv)
    (hsum.add (hA₂I.const_mul (B₂*R))) hbound
  rw [intervalIntegral.integral_add hsum (hA₂I.const_mul (B₂*R)),
    intervalIntegral.integral_add (hkI.const_mul _) (hAwI.const_mul _)] at HI
  simp_rw [intervalIntegral.integral_const_mul] at HI
  change (∫ t in u..v, |dℓ t|) ≤
    B₀*eps*R^2*(∫ t in u..v, k t)+B₁*R*(∫ t in u..v, |A t| *w t)+
      B₂*R*(∫ t in u..v, (A t)^2) at HI
  rw [← hFTC]
  have H := intervalIntegral.abs_integral_le_integral_abs (f := dℓ) (μ := volume) huv
  exact (H.trans HI).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hkBound (by positivity))
    (mul_le_mul_of_nonneg_left hCS' (by positivity))) (mul_le_mul_of_nonneg_left hE (by positivity)))


/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C3):
the three logarithmic-transport contributions have positive gains over
I-d. The energy-square term uses only eps ≤ 1. The curve barrier supplies
both the logarithmic width and the power-width bound. -/
theorem rr63C_logTraceWeights {U V K R eps s theta M B₀ B₁ B₂ : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hV₁ : V ≤ U)
    (hK : 0 < K) (hcurve : K*U^(s+2) ≤ V)
    (hR : 0 ≤ R) (hRU : R ≤ U) (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hs : 0 < s) (ht : 0 < theta) (htop : s+theta < 1) (hM : 0 ≤ M)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let a := s+theta
    let beta := 3-s-2*s^2-4*theta
    let gamma := 2-s*(s+1)-4*theta
    let E := M*eps^2*R*U^beta
    let CL := (|Real.log K|+2)*theta⁻¹
    B₀*eps*R^2*(Real.log (U/V)+(U/V)^a/a)+
      B₁*R*(Real.sqrt E*Real.sqrt (U⁻¹*Real.log (U/V)))+B₂*R*E ≤
      eps*U^gamma*(B₀*(CL+K^(-a)/a)*U^theta+
        B₁*Real.sqrt (M*CL)*U^(1/2:ℝ)+B₂*M*U) := by
  dsimp only
  let a := s+theta
  let beta := 3-s-2*s^2-4*theta
  let gamma := 2-s*(s+1)-4*theta
  let CL := (|Real.log K|+2)*theta⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hlog : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div₀ hV).2 hV₁)
  have hwidth : Real.log (U/V) ≤ CL*U^(-theta) :=
    rr63C_curveLogWidth hU hU1 hK (by linarith only [htop,ht]) ht
      (by linarith only [htop,hs]) hcurve
  have hR₂ := pow_le_pow_left₀ hR hRU 2
  have hpow₁ : U^2*U^(-theta) ≤ U^gamma*U^theta := by
    rw [← Real.rpow_two,← Real.rpow_add hU,← Real.rpow_add hU]
    apply Real.rpow_le_rpow_of_exponent_ge hU hU1
    dsimp [gamma]
    nlinarith only [ht,hs,sq_nonneg s]
  have hT₁ : R^2*Real.log (U/V) ≤ CL*U^gamma*U^theta := by
    calc
      _ ≤ U^2*(CL*U^(-theta)) := mul_le_mul hR₂ hwidth hlog (sq_nonneg U)
      _ = CL*(U^2*U^(-theta)) := by ring
      _ ≤ CL*(U^gamma*U^theta) := by gcongr
      _ = _ := by ring
  have hpow₂ : U^(2-a*(a+1)) ≤ U^gamma*U^theta := by
    rw [← Real.rpow_add hU]
    apply Real.rpow_le_rpow_of_exponent_ge hU hU1
    have H : 0 ≤ theta*(2-2*s-theta) :=
      mul_nonneg ht.le (by linarith only [htop,ht])
    dsimp [a,gamma]
    nlinarith only [H]
  have hSmall := rr63Dc2I2_smallWeight hU hU1 hK hR hRU ha.le
    (show s ≤ a by dsimp [a]; linarith only [ht]) hcurve
  have hT₂ : R^2*((U/V)^a/a) ≤ (K^(-a)/a)*U^gamma*U^theta := by
    calc
      _ = (R^2*(U/V)^a)/a := by ring
      _ ≤ (K^(-a)*U^(2-a*(a+1)))/a := (div_le_div_iff_of_pos_right ha).2 hSmall
      _ ≤ (K^(-a)*(U^gamma*U^theta))/a := by gcongr
      _ = _ := by ring
  have hW : U⁻¹*Real.log (U/V) ≤ CL*U^(-1-theta) := by
    calc
      _ ≤ U⁻¹*(CL*U^(-theta)) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = _ := by
        rw [← Real.rpow_neg_one,show U^(-1:ℝ)*(CL*U^(-theta)) =
          CL*(U^(-1:ℝ)*U^(-theta)) by ring,← Real.rpow_add hU,sub_eq_add_neg]
  have hSquare : R*(M*eps^2*R*U^beta) ≤ M*eps*U^gamma*U := by
    have hp : U^2*U^beta ≤ U^gamma*U := by
      rw [← Real.rpow_two,← Real.rpow_add hU,
        show U^gamma*U = U^(gamma+1) by rw [Real.rpow_add hU,Real.rpow_one]]
      apply Real.rpow_le_rpow_of_exponent_ge hU hU1
      have H : 0 ≤ s*(1-s) := mul_nonneg hs.le (by linarith only [htop,ht])
      dsimp [beta,gamma]
      nlinarith only [H]
    calc
      _ = M*(eps*eps)*(R^2*U^beta) := by ring
      _ ≤ M*(eps*1)*(U^2*U^beta) := by gcongr
      _ ≤ M*(eps*1)*(U^gamma*U) := by gcongr
      _ = _ := by ring
  have hCross : R*(Real.sqrt (M*eps^2*R*U^beta)*Real.sqrt (U⁻¹*Real.log (U/V))) ≤
      eps*Real.sqrt (M*CL)*U^gamma*U^(1/2:ℝ) := by
    calc
      _ ≤ U*(Real.sqrt (M*eps^2*U*U^beta)*Real.sqrt (CL*U^(-1-theta))) := by
        gcongr
      _ = eps*Real.sqrt (M*CL)*U^(1+(beta-theta)/2) := by
        rw [← Real.sqrt_mul (show 0 ≤ M*eps^2*U*U^beta by positivity)]
        rw [show (M*eps^2*U*U^beta)*(CL*U^(-1-theta)) =
          eps^2*((M*CL)*((U*U^beta)*U^(-1-theta))) by ring,
          Real.sqrt_mul (sq_nonneg eps),Real.sqrt_sq he,Real.sqrt_mul (mul_nonneg hM hCL)]
        rw [show U*(eps*(Real.sqrt (M*CL)*Real.sqrt ((U*U^beta)*U^(-1-theta)))) =
          (eps*Real.sqrt (M*CL))*(U*Real.sqrt ((U*U^beta)*U^(-1-theta))) by ring,
          Real.sqrt_eq_rpow ((U*U^beta)*U^(-1-theta))]
        congr 1
        calc
          _ = U^(1:ℝ)*((U^(1:ℝ)*U^beta)*U^(-1-theta))^(1/2:ℝ) := by
            simp only [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU,
              ← Real.rpow_mul hU.le,← Real.rpow_add hU]; congr 1; ring
      _ ≤ _ := by
        rw [mul_assoc (eps*Real.sqrt (M*CL)),← Real.rpow_add hU]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge hU hU1
        dsimp [beta,gamma]
        nlinarith only [hs,ht]
  have H₁ := mul_le_mul_of_nonneg_left hT₁ (mul_nonneg hB₀ he)
  have H₂ := mul_le_mul_of_nonneg_left hT₂ (mul_nonneg hB₀ he)
  have H₃ := mul_le_mul_of_nonneg_left hCross hB₁
  have H₄ := mul_le_mul_of_nonneg_left hSquare hB₂
  change B₀*eps*R^2*(Real.log (U/V)+(U/V)^a/a)+
    B₁*R*(Real.sqrt (M*eps^2*R*U^beta)*Real.sqrt (U⁻¹*Real.log (U/V)))+
      B₂*R*(M*eps^2*R*U^beta) ≤ eps*U^gamma*(B₀*(CL+K^(-a)/a)*U^theta+
        B₁*Real.sqrt (M*CL)*U^(1/2:ℝ)+B₂*M*U)
  linarith only [H₁,H₂,H₃,H₄]

/-- Graph node RR-63-C, Step C3 and correction C8:
fix the logarithmic bootstrap constant first and choose the cone cutoff
only after the radius and energy constants. The normalized logarithmic
difference then improves from one to one half. -/
theorem rr63C_logBootstrapCutoff {theta C₁ C₂ C₃ : ℝ}
    (ht : 0 < theta) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ U₀ > 0, ∀ U ∈ Icc (0:ℝ) U₀,
      C₁*U^theta+C₂*U^(1/2:ℝ)+C₃*U ≤ 1/2 := by
  obtain ⟨U₁,hU₁,HU₁⟩ := LocRi191.improveA3_small_rpow (6*C₁) theta (by positivity) ht
  obtain ⟨U₂,hU₂,HU₂⟩ := LocRi191.improveA3_small_rpow (6*C₂) (1/2) (by positivity) (by norm_num)
  obtain ⟨U₃,hU₃,HU₃⟩ := LocRi191.improveA3_small_rpow (6*C₃) 1 (by positivity) (by norm_num)
  refine ⟨min U₁ (min U₂ U₃),lt_min hU₁ (lt_min hU₂ hU₃),?_⟩
  intro U hU
  have H₁ := HU₁ U ⟨hU.1,hU.2.trans (min_le_left _ _)⟩
  have H₂ := HU₂ U ⟨hU.1,hU.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have H₃ := HU₃ U ⟨hU.1,hU.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  rw [Real.rpow_one] at H₃
  linarith only [H₁,H₂,H₃]


/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C3):
the exact outgoing logarithmic equation, the Step C1 radius bounds and
the current energy bootstrap imply the half improvement for I-d.
The cutoff depends on the energy and radius constants and the fixed
curve barrier. Only the background scalar trace is used. -/
theorem rr63C_logBootstrapStep {s theta K B M k : ℝ}
    (hs : 0 < s) (ht : 0 < theta) (htop : s+theta < 1)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M) (hk : 0 < k) :
    ∃ U₀ > 0, ∀ {D : Set (ℝ × ℝ)} {r rE f ell b : ℝ × ℝ → ℝ} {u v uE eps : ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 2 f D → ContDiffOn ℝ 2 ell D →
      u ≤ v → v < 0 → u ≤ uE → |u| ≤ 1 → |u| ≤ U₀ →
      k*|u|^(s+2) ≤ |v| → eps ∈ Icc (0:ℝ) 1 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) → ell (u,u) = 0 →
      0 ≤ r (u,v) →
      (∀ t ∈ Ioo u v,
        let p := (u,t)
        0 ≤ r p ∧ r p ≤ r (u,v) ∧ 0 ≤ rE p ∧ rE p ≤ 3*r p ∧
        1/4 ≤ partialV D r p ∧ 1/4 ≤ partialV D rE p ∧
        |rE p-r p| ≤ K*eps*(r p)^2*|u| ∧
        |partialV D rE p-partialV D r p| ≤ K*eps*(r p)^2*|u/t|^(s+theta) ∧
        |b p| ≤ B*|u|^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2) ∧
        partialV D ell p =
          (rE p/partialV D rE p)*(b p+partialV D f p)^2-
            (r p/partialV D r p)*(b p)^2) →
      r (u,v) ≤ |u| →
      deltaEnergy D f uE (u,v) ≤ M*eps^2*r (u,v)*|u|^(3-s-2*s^2-4*theta) →
      |ell (u,v)| ≤ (1/2)*eps*|u|^(2-s*(s+1)-4*theta) := by
  let CL := (|Real.log k|+2)*theta⁻¹
  let B₀ := 16*K*B^2
  let B₁ := 24*B
  have ha : 0 < s+theta := add_pos hs ht
  obtain ⟨U₀,hU₀,HU₀⟩ := rr63C_logBootstrapCutoff (theta := theta)
    (C₁ := B₀*(CL+k^(-(s+theta))/(s+theta))) (C₂ := B₁*Real.sqrt (M*CL))
    (C₃ := 12*M) ht (by dsimp [B₀,CL]; positivity) (by dsimp [B₁]; positivity) (by positivity)
  refine ⟨U₀,hU₀,?_⟩
  intro D r rE f ell b u v uE eps hD hf hℓ huv hv huE hu1 hu0 hcurve he
    hseg hz hR hpoint hRU hE
  let R := r (u,v)
  have hU : 0 < |u| := abs_pos.mpr (huv.trans_lt hv).ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hVU : |v| ≤ |u| := by
    rw [abs_of_neg hv,abs_of_neg (huv.trans_lt hv)]
    exact neg_le_neg huv
  have hFTC := Energy2.integral_partialV_segment hD (hℓ.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hFTC
  have hnon : 0 ≤ ∫ t in u..min v uE, (partialU D f (t,v))^2 :=
    intervalIntegral.integral_nonneg (le_min huv huE) (fun _ _ => sq_nonneg _)
  have hflux : (∫ t in u..v, (partialV D f (u,t))^2) ≤
      M*eps^2*R*|u|^(3-s-2*s^2-4*theta) := by
    dsimp only [deltaEnergy,Prod.fst,Prod.snd] at hE
    exact (le_add_of_nonneg_right hnon).trans hE
  have hdℓ := (contDiffOn_partialV (n := 1) hℓ hD).continuousOn.comp
    (by fun_prop) hseg
  have hdf := (contDiffOn_partialV (n := 1) hf hD).continuousOn.comp
    (by fun_prop) hseg
  have htrace := rr63C_logTrace (a := s+theta) (B₀ := B₀) (B₁ := B₁) (B₂ := 12)
    (ell := fun t => ell (u,t)) (dℓ := fun t => partialV D ell (u,t)) (A := fun t => partialV D f (u,t))
    huv hv ha hR he.1 (by dsimp [B₀]; positivity) (by dsimp [B₁]; positivity)
    (by norm_num) hdℓ hdf hFTC hflux (fun t htp => by
      obtain ⟨hr,hrR,hrE0,hrE,hrv,hrvE,hdr,hdrv,hphi,heq⟩ := hpoint t htp
      have htv := lt_trans htp.2 hv
      have hT := abs_pos.mpr htv.ne
      have H := rr63C_logDerivativeMajorant (A := partialV D f (u,t)) hr hU hT (Real.rpow_nonneg (abs_nonneg _) _)
        (hrR.trans hRU) hrE0 hrE hrv hrvE he.1 hK hB hdr hdrv hphi
      rw [heq]
      refine H.trans ?_
      have e₁ : |u/t|^(s+theta)*|t|⁻¹ = |u|^(s+theta)*|t|^(-((s+theta))-1) := by
        rw [abs_div,Real.div_rpow hU.le hT.le,div_eq_mul_inv,← Real.rpow_neg hT.le,
          mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hT]
        rfl
      have e₂ : eps*(r (u,t))^2*|u/t|^(s+theta)*|t|⁻¹ =
          eps*(r (u,t))^2*(|u|^(s+theta)*|t|^(-((s+theta))-1)) := by
        rw [mul_assoc,e₁]
      rw [e₂]
      dsimp only [B₀,B₁]
      calc
        _ = 16*K*B^2*(eps*(r (u,t))^2*(|t|⁻¹+|u|^(s+theta)*|t|^(-(s+theta)-1)))+
            24*B*r (u,t)*(|partialV D f (u,t)| *(|u|^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2)))+
            12*r (u,t)*(partialV D f (u,t))^2 := by ring
        _ ≤ _ := by
          have hr2 := pow_le_pow_left₀ hr hrR 2
          have hA : 0 ≤ 16*K*B^2 := by positivity
          have hC : 0 ≤ 24*B := by positivity
          refine add_le_add (add_le_add ?_ ?_) ?_
          · have H := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr2 (mul_nonneg hA he.1))
              (show 0 ≤ |t|⁻¹+|u|^(s+theta)*|t|^(-(s+theta)-1) by positivity)
            convert H using 1
            ring
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrR hC) (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrR (by norm_num)) (sq_nonneg _))
  have hweighted := rr63C_logTraceWeights hU hu1 hV hVU hk hcurve hR hRU he.1 he.2
    hs ht htop hM (show 0 ≤ B₀ by dsimp [B₀]; positivity)
      (show 0 ≤ B₁ by dsimp [B₁]; positivity) (show 0 ≤ (12:ℝ) by norm_num)
  rw [abs_div] at htrace
  have H := htrace.trans hweighted
  have Hsmall := mul_le_mul_of_nonneg_left (HU₀ |u| ⟨abs_nonneg _,hu0⟩)
    (mul_nonneg he.1 (Real.rpow_nonneg (abs_nonneg u) (2-s*(s+1)-4*theta)))
  exact H.trans (Hsmall.trans_eq (by ring))

end CriticalCollapse.RrChainB
