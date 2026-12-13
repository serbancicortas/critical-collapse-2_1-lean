module

public import Mathlib
public import CriticalCollapse.Proofs.BpTsc.RadiusThreshold

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set intervalIntegral

/-- BRANCH-POSITIVE L457: the endpoint selected in Step B, reusing
the landed radius-threshold carrier (BRANCH-POSITIVE L421). -/
noncomputable def tscEndpoint (δ : ℝ) : ℝ := BpTsc.thresholdFraction δ

/-- BRANCH-POSITIVE L446–450: the positive denominator after changing
from incoming time to x=r₂(u)/r₂(u_a). -/
noncomputable def tscDen (δ x : ℝ) : ℝ := x*(1+δ)-δ

/-- BRANCH-POSITIVE L448: the forcing coefficient f. -/
noncomputable def tscForcing (δ x : ℝ) : ℝ := δ/(4*tscDen δ x)

/-- BRANCH-POSITIVE L448: the homogeneous coefficient g=2-f. -/
noncomputable def tscCoefficient (δ x : ℝ) : ℝ := 2-tscForcing δ x

/-- BRANCH-POSITIVE L450–455: the integrating factor exp(-G), initially
written with logarithms to make its classical derivative explicit. -/
noncomputable def tscWeight (δ x : ℝ) : ℝ :=
  Real.exp (2*Real.log x + (1/4 : ℝ)*(Real.log x-Real.log (tscDen δ x)))

/-- BRANCH-POSITIVE L452: the inhomogeneous integral F. -/
noncomputable def tscF (δ x : ℝ) : ℝ :=
  ∫ t in x..1, tscWeight δ t * tscForcing δ t / t

/-- BRANCH-POSITIVE L450: the integrated homogeneous coefficient G. -/
noncomputable def tscG (δ x : ℝ) : ℝ :=
  ∫ t in x..1, tscCoefficient δ t / t

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L457):
the endpoint is positive and below one, and its denominator is δ/4. -/
theorem bpTsc_endpoint {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/10) :
    0 < tscEndpoint δ ∧ tscEndpoint δ < 1 ∧ tscDen δ (tscEndpoint δ) = δ/4 := by
  have hp : 0 < 1+δ := by linarith
  refine ⟨by unfold tscEndpoint BpTsc.thresholdFraction; positivity, ?_, ?_⟩
  · unfold tscEndpoint BpTsc.thresholdFraction
    rw [div_lt_one (by positivity)]
    linarith
  · unfold tscDen tscEndpoint BpTsc.thresholdFraction
    field_simp
    ring

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L448):
all logarithms and fractional powers occur at positive arguments. -/
theorem bpTsc_den_pos {δ x : ℝ} (hδ : 0 < δ) (hx : tscEndpoint δ ≤ x) :
    0 < x ∧ 0 < tscDen δ x := by
  have hden : tscDen δ (tscEndpoint δ) = δ/4 := by
    unfold tscDen tscEndpoint BpTsc.thresholdFraction
    field_simp
    ring
  have he : 0 < tscEndpoint δ := by unfold tscEndpoint BpTsc.thresholdFraction; positivity
  refine ⟨he.trans_le hx, ?_⟩
  unfold tscDen at *
  nlinarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L455):
the integrating factor has exactly the source's closed fractional-power form. -/
theorem bpTsc_weight_closed {δ x : ℝ} (hx : 0 < x) (hd : 0 < tscDen δ x) :
    tscWeight δ x = x^2 * (x/tscDen δ x)^(1/4 : ℝ) := by
  unfold tscWeight
  rw [Real.exp_add]
  congr 1
  · rw [two_mul,Real.exp_add,Real.exp_log hx,pow_two]
  · rw [Real.rpow_def_of_pos (div_pos hx hd),Real.log_div hx.ne' hd.ne']
    congr 1
    ring

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L450):
the integrating factor has logarithmic derivative g/x. -/
theorem bpTsc_weight_hasDerivAt {δ x : ℝ} (hx : 0 < x) (hd : 0 < tscDen δ x) :
    HasDerivAt (tscWeight δ) (tscWeight δ x * tscCoefficient δ x / x) x := by
  have hden : HasDerivAt (tscDen δ) (1+δ) x := by
    change HasDerivAt (fun y : ℝ => y*(1+δ)-δ) (1+δ) x
    simpa only [one_mul,id_eq] using ((hasDerivAt_id x).mul_const (1+δ)).sub_const δ
  have hl := ((Real.hasDerivAt_log hx.ne').const_mul 2).add
    (((Real.hasDerivAt_log hx.ne').sub (hden.log hd.ne')).const_mul (1/4 : ℝ))
  have he := hl.exp
  change HasDerivAt (tscWeight δ)
    (tscWeight δ x * (2*x⁻¹+(1/4 : ℝ)*(x⁻¹-(1+δ)/tscDen δ x))) x at he
  have hc : tscCoefficient δ x/x = 2*x⁻¹+(1/4 : ℝ)*(x⁻¹-(1+δ)/tscDen δ x) := by
    unfold tscCoefficient tscForcing
    field_simp [hx.ne',hd.ne']
    unfold tscDen
    ring
  rw [← hc] at he
  simpa only [mul_div_assoc] using he

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L463–465):
a rigorous rational upper bound for log 10, proved from the exponential series. -/
theorem bpTsc_log_ten_le : Real.log 10 ≤ (2303/1000 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2303/1000) 12
  norm_num [Finset.sum_range_succ] at hs ⊢
  linarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L463–465):
the exact source constants imply the advertised 0.71δ bound throughout
0<δ≤1/10. No rounded-down intermediate coefficient is used. -/
theorem bpTsc_numeric_final {δ F W η η0 : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1/10)
    (hη : η < 1) (hW0 : 0 ≤ W) (hW : W ≤ (234/100 : ℝ)*δ^2)
    (hF : F ≤ (δ/4)*(1+(561/100 : ℝ)*δ+(1487/1000 : ℝ)*δ*Real.log (1/δ)))
    (hinit : η0 ≤ F+η*W) : η0 ≤ (71/100 : ℝ)*δ ∧ (71/100 : ℝ)*δ < δ := by
  have hlog10pos : 1 ≤ Real.log 10 := by
    have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1/(10*δ) by positivity)
  have heq : Real.log (1/(10*δ)) = Real.log (1/δ)-Real.log 10 := by
    rw [one_div,Real.log_inv,Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) hδ.ne',
      Real.log_div one_ne_zero hδ.ne',Real.log_one]
    ring
  rw [heq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hδ.le
  have hcancel : δ*(1/(10*δ)-1) = 1/10-δ := by field_simp
  rw [hcancel] at hmul
  have hlogδ : δ*Real.log (1/δ) ≤ (2303/10000 : ℝ) := by
    have haux := mul_nonneg (show (0 : ℝ) ≤ 1/10-δ by linarith)
      (show 0 ≤ Real.log 10-1 by linarith)
    nlinarith [bpTsc_log_ten_le]
  have hηW : η*W ≤ W := mul_le_of_le_one_left hW0 hη.le
  have hbracket : 1+(561/100 : ℝ)*δ+(1487/1000 : ℝ)*δ*Real.log (1/δ) ≤
      (1 : ℝ)+(561/1000)+(1487/1000)*(2303/10000) := by nlinarith
  have hF' := hF.trans (mul_le_mul_of_nonneg_left hbracket (by positivity : (0 : ℝ) ≤ δ/4))
  constructor
  · have hsq : δ^2 ≤ δ/10 := by nlinarith
    nlinarith
  · linarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L450–455):
the explicit factor is exp(-G), with G defined by the source integral. -/
theorem bpTsc_exp_neg_G {δ x : ℝ} (hδ : 0 < δ) (_hsmall : δ ≤ 1/10)
    (hx : x ∈ Icc (tscEndpoint δ) 1) : Real.exp (-tscG δ x) = tscWeight δ x := by
  have hpos : ∀ t ∈ Icc x 1, 0 < t ∧ 0 < tscDen δ t :=
    fun t ht => bpTsc_den_pos hδ (hx.1.trans ht.1)
  have hWpos : ∀ t, 0 < tscWeight δ t := fun t => Real.exp_pos _
  have hWc : ContinuousOn (tscWeight δ) (Icc x 1) := fun t ht =>
    (bpTsc_weight_hasDerivAt (hpos t ht).1 (hpos t ht).2).continuousAt.continuousWithinAt
  have hDenc : Continuous (tscDen δ) := by unfold tscDen; fun_prop
  have hgc : ContinuousOn (fun t => tscCoefficient δ t/t) (Icc x 1) :=
    (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul hDenc.continuousOn)
      (fun t ht => mul_ne_zero (by norm_num) (hpos t ht).2.ne'))).div continuousOn_id
        (fun t ht => (hpos t ht).1.ne')
  have hlogD : ∀ t ∈ Icc x 1, HasDerivAt (fun t => Real.log (tscWeight δ t))
      (tscCoefficient δ t/t) t := by
    intro t ht
    convert (bpTsc_weight_hasDerivAt (hpos t ht).1 (hpos t ht).2).log (hWpos t).ne' using 1
    field_simp [(hWpos t).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := 1)
    (fun t ht => hlogD t (by simpa [uIcc_of_le hx.2] using ht))
    (by apply ContinuousOn.intervalIntegrable; simpa [uIcc_of_le hx.2] using hgc)
  have hw1 : tscWeight δ 1 = 1 := by simp [tscWeight,tscDen]
  rw [hw1,Real.log_one] at hftc
  simp only [zero_sub] at hftc
  change tscG δ x = -Real.log (tscWeight δ x) at hftc
  rw [hftc,neg_neg,Real.exp_log (hWpos x)]

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L450–452):
rigorous integrating-factor integration of the transformed eta inequality
on the entire closed interval, using within-interval endpoint derivatives. -/
theorem bpTsc_stepC_integration_of_transformedInequality {δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1/10)
    (hη : ContDiffOn ℝ 1 η (Icc (tscEndpoint δ) 1))
    (hineq : ∀ t ∈ Icc (tscEndpoint δ) 1,
      tscCoefficient δ t * η t-tscForcing δ t ≤
        -t*derivWithin η (Icc (tscEndpoint δ) 1) t)
    {x : ℝ} (hx : x ∈ Icc (tscEndpoint δ) 1) :
    η 1 ≤ tscF δ x + η x*tscWeight δ x := by
  let I := Icc (tscEndpoint δ) 1
  have hI := uniqueDiffOn_Icc (bpTsc_endpoint hδ hsmall).2.1
  have hsub : Icc x 1 ⊆ I := Icc_subset_Icc hx.1 le_rfl
  have hpos : ∀ t ∈ Icc x 1, 0 < t ∧ 0 < tscDen δ t :=
    fun t ht => bpTsc_den_pos hδ (hx.1.trans ht.1)
  have hWc : ContinuousOn (tscWeight δ) (Icc x 1) := fun t ht =>
    (bpTsc_weight_hasDerivAt (hpos t ht).1 (hpos t ht).2).continuousAt.continuousWithinAt
  have hDenc : Continuous (tscDen δ) := by unfold tscDen; fun_prop
  have hFc : ContinuousOn (fun t => tscWeight δ t*tscForcing δ t/t) (Icc x 1) :=
    (hWc.mul (continuousOn_const.div (continuousOn_const.mul hDenc.continuousOn)
      (fun t ht => mul_ne_zero (by norm_num) (hpos t ht).2.ne'))).div continuousOn_id
        (fun t ht => (hpos t ht).1.ne')
  have hder : ∀ t ∈ Ioo x 1, HasDerivWithinAt (fun t => η t*tscWeight δ t)
      (derivWithin η I t*tscWeight δ t+η t*(tscWeight δ t*tscCoefficient δ t/t)) (Ioi t) t := by
    intro t ht
    have hti : t ∈ I := hsub ⟨ht.1.le,ht.2.le⟩
    have hηd := (hη.differentiableOn one_ne_zero t hti).hasDerivWithinAt
    have hηat := hηd.hasDerivAt (Icc_mem_nhds (hx.1.trans_lt ht.1) ht.2)
    exact (hηat.mul (bpTsc_weight_hasDerivAt (hpos t ⟨ht.1.le,ht.2.le⟩).1
      (hpos t ⟨ht.1.le,ht.2.le⟩).2)).hasDerivWithinAt
  have hb := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx.2
    ((hη.continuousOn.mono hsub).mul hWc) hder (hFc.integrableOn_Icc)
    (by
      intro t ht
      have hti := hsub ⟨ht.1.le,ht.2.le⟩
      have hip := hineq t hti
      have htp := (hpos t ⟨ht.1.le,ht.2.le⟩).1
      have hw := Real.exp_pos (2*Real.log t+(1/4 : ℝ)*(Real.log t-Real.log (tscDen δ t)))
      change 0 < tscWeight δ t at hw
      rw [le_div_iff₀ htp]
      have hm := mul_le_mul_of_nonneg_right hip hw.le
      have hexpand : (derivWithin η I t*tscWeight δ t+
          η t*(tscWeight δ t*tscCoefficient δ t/t))*t =
          derivWithin η I t*tscWeight δ t*t+η t*(tscWeight δ t*tscCoefficient δ t) := by
        field_simp
      rw [hexpand]
      dsimp only [I] at *
      nlinarith only [hm])
  have hw1 : tscWeight δ 1 = 1 := by simp [tscWeight,tscDen]
  simp only [Pi.mul_apply,hw1,mul_one] at hb
  change η 1-η x*tscWeight δ x ≤ tscF δ x at hb
  linarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L457–459):
the endpoint integrating factor obeys the exact rational bound 2.34δ². -/
theorem bpTsc_weight_endpoint_bound {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/10) :
    0 < tscWeight δ (tscEndpoint δ) ∧
    tscWeight δ (tscEndpoint δ) ≤ (234/100 : ℝ)*δ^2 := by
  have hden := (bpTsc_endpoint hδ hsmall).2.2
  have hepos := (bpTsc_endpoint hδ hsmall).1
  have hp : 0 < 1+δ := by positivity
  have hxle : tscEndpoint δ ≤ 5*δ/4 := by
    unfold tscEndpoint BpTsc.thresholdFraction
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hratio : tscEndpoint δ/tscDen δ (tscEndpoint δ) ≤ 5 := by
    rw [hden,div_le_iff₀ (by positivity)]
    linarith
  have hrpow : (5 : ℝ)^(1/4 : ℝ) ≤ (936/625 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hpower := Real.rpow_le_rpow (div_nonneg hepos.le (by linarith [hden])) hratio
    (by norm_num : (0 : ℝ) ≤ 1/4)
  have hsq : (tscEndpoint δ)^2 ≤ (25/16 : ℝ)*δ^2 := by nlinarith
  refine ⟨Real.exp_pos _, ?_⟩
  rw [bpTsc_weight_closed hepos (by linarith [hden])]
  have hm := mul_le_mul hsq (hpower.trans hrpow) (Real.rpow_nonneg (div_nonneg hepos.le (by linarith [hden])) _)
    (by positivity : (0 : ℝ) ≤ (25/16 : ℝ)*δ^2)
  nlinarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L461):
the convexity estimate for the 5/4 power on the interval [1,2]. -/
theorem bpTsc_rpow_near {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1+t)^(5/4 : ℝ) ≤ 1+(1487/1000 : ℝ)*t := by
  have hp : (2 : ℝ)^(5/4 : ℝ) ≤ (2487/1000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hconv := convexOn_rpow (by norm_num : (1 : ℝ) ≤ 5/4)
  have hv := hconv.2 (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show (2 : ℝ) ∈ Ici 0 by norm_num) (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t = 1 by ring)
  have he : (1-t)*1+t*2 = 1+t := by ring
  simp only [smul_eq_mul,he,Real.one_rpow] at hv
  have hm := mul_le_mul_of_nonneg_left hp ht.1
  nlinarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L461):
the coarse 5/4 power estimate on [1,5], with exact upper bound 7.48. -/
theorem bpTsc_rpow_far {t : ℝ} (ht : t ∈ Icc 0 4) :
    (1+t)^(5/4 : ℝ) ≤ (748/100 : ℝ) := by
  have hp : (5 : ℝ)^(5/4 : ℝ) ≤ (748/100 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  exact (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)).trans hp

end CriticalCollapse.MiscSmall
