module

public import CriticalCollapse.Proofs.SideS3.WeightedTriangle

/-! # Power majorants for the C3X-DS logarithmic kernel
Source: L.249–252. We bound the logarithmic
weight by `(5/2)(σ/ρ)^(1/4)` before evaluating its two needed moments.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.SideS3

/-- Graph node C3X-DS (L.249–252): a power majorant of the weighted-L¹ kernel. -/
lemma wlWeight_le_power {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    wlWeight ρ σ ≤ (5/2)*(σ/ρ)^(1/4:ℝ) := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  let u := σ/ρ
  have hu : 0 < u := div_pos hσ hρ
  have hu1 : u ≤ 1 := (div_le_one hρ).2 hσρ
  let v := u^(1/4:ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hu _
  have hv1 : v ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
  have hl3 : 0 ≤ log 3 := Real.log_nonneg (by norm_num)
  have hl3' : log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hlog : log (3*ρ/σ) = log 3-log u := by
    rw [show 3*ρ/σ = 3/u by dsimp [u]; field_simp,
      Real.log_div (by norm_num : (3:ℝ) ≠ 0) hu.ne']
  have hlogv := Real.log_le_sub_one_of_pos (inv_pos.2 hv)
  rw [Real.log_inv,Real.log_rpow hu] at hlogv
  have hvprod : v*v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
  have hlogmul : -(1/4:ℝ)*v*log u ≤ 1-v := by
    have hm := mul_le_mul_of_nonneg_left hlogv hv.le
    change v*(-((1/4:ℝ)*log u)) ≤ v*(v⁻¹-1) at hm
    nlinarith
  have hhalf : sqrt (σ/ρ) = v*v := by
    change sqrt u = _
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hu]
    norm_num
  rw [wlWeight,hlog,hhalf]
  change v*v*(2+(1/4)*(log 3-log u)) ≤ (5/2)*v
  have hlin : v*(2+(1/4)*(log 3-log u)) ≤ 5/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hl3]
  nlinarith

/-- Graph node C3X-DS (L.249–252): the logarithmic weight is nonnegative. -/
lemma wlWeight_nonneg {ρ σ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) :
    0 ≤ wlWeight ρ σ := by
  rcases hσ.eq_or_lt with hs | hs
  · subst σ; simp [wlWeight]
  have hρ : 0 < ρ := hs.trans_le hσρ
  have hl : 0 ≤ log (3*ρ/σ) := Real.log_nonneg ((le_div_iff₀ hs).2 (by linarith))
  unfold wlWeight
  positivity

/-- Graph node C3X-DS (L.249–252): a weighted moment has a single power majorant. -/
lemma wlWeight_mul_rpow_le {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (q : ℝ) :
    wlWeight ρ σ*σ^q ≤ (5/2)*ρ^(-(1/4:ℝ))*σ^(q+1/4) := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  calc
    _ ≤ ((5/2)*(σ/ρ)^(1/4:ℝ))*σ^q :=
      mul_le_mul_of_nonneg_right (wlWeight_le_power hσ hσρ) (Real.rpow_nonneg hσ.le _)
    _ = _ := by
      rw [Real.div_rpow hσ.le hρ.le,Real.rpow_neg hρ.le,
        Real.rpow_add hσ]
      ring

/-- Graph node C3X-DS (L.249–252): the moments used in the small-σ and
large-σ regions are integrable whenever their power majorant is integrable. -/
lemma intervalIntegrable_wlWeight_mul_rpow {ρ a q : ℝ} (_hρ : 0 < ρ)
    (ha : 0 ≤ a) (haρ : a ≤ ρ) (hq : -1 < q+1/4) :
    IntervalIntegrable (fun σ => wlWeight ρ σ*σ^q) volume 0 a := by
  have hi : IntervalIntegrable (fun σ : ℝ => (5/2)*ρ^(-(1/4:ℝ))*σ^(q+1/4)) volume 0 a :=
    (intervalIntegrable_rpow' hq).const_mul _
  apply hi.mono_fun'
  · apply Measurable.aestronglyMeasurable
    unfold wlWeight
    fun_prop
  · rw [uIoc_of_le ha]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (wlWeight_nonneg hσ.1.le (hσ.2.trans haρ)) (Real.rpow_nonneg hσ.1.le _))]
    exact wlWeight_mul_rpow_le hσ.1 (hσ.2.trans haρ) q

/-- Graph node C3X-DS (L.249–252): explicit upper bound for every needed moment. -/
theorem c3xDS_kernelMoment {ρ a q : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (haρ : a ≤ ρ) (hq : -1 < q+1/4) :
    (∫ σ in (0:ℝ)..a, wlWeight ρ σ*σ^q) ≤
      (5/2)*ρ^(-(1/4:ℝ))*a^(q+5/4)/(q+5/4) := by
  have hi := intervalIntegrable_wlWeight_mul_rpow hρ ha haρ hq
  have hmaj : IntervalIntegrable (fun σ : ℝ => (5/2)*ρ^(-(1/4:ℝ))*σ^(q+1/4)) volume 0 a :=
    (intervalIntegrable_rpow' hq).const_mul _
  have hb : (∫ σ in (0:ℝ)..a, wlWeight ρ σ*σ^q) ≤
      ∫ σ in (0:ℝ)..a, (5/2)*ρ^(-(1/4:ℝ))*σ^(q+1/4) := by
    apply intervalIntegral.integral_mono_on ha hi hmaj
    intro σ hσ
    rcases hσ.1.eq_or_lt with hs | hs
    · subst σ
      simp only [wlWeight,zero_div,sqrt_zero,zero_mul]
      positivity
    · exact wlWeight_mul_rpow_le hs (hσ.2.trans haρ) q
  refine hb.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hq),
    Real.zero_rpow (by linarith : q+1/4+1 ≠ 0)]
  rw [show q+1/4+1 = q+5/4 by ring]
  ring

/-- Graph node C3X-DS (L.249): the large-σ weighted moment is at most
`(10/3)√ρ`, independent of the modulus scale. -/
theorem c3xDS_largeMoment {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*σ^(-(1/2:ℝ))) ≤ (10/3)*sqrt ρ := by
  have hb := c3xDS_kernelMoment hρ hρ.le le_rfl (q := -(1/2:ℝ)) (by norm_num)
  have hp : ρ^(-(1/4:ℝ))*ρ^(3/4:ℝ) = sqrt ρ := by
    rw [← Real.rpow_add hρ]
    norm_num [Real.sqrt_eq_rpow]
  norm_num at hb
  calc
    _ ≤ (5/2)*ρ^(-(1/4:ℝ))*ρ^(3/4:ℝ)/(3/4) := hb
    _ = _ := by nlinarith [hp]

/-- Graph node C3X-DS (L.250–252): the small-σ kernel mass on any
`[0,a] ⊆ [0,min(2h,ρ)]` is at most `3√ρ√h`. -/
theorem c3xDS_smallMoment {ρ a h : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (haρ : a ≤ ρ) (_hh : 0 ≤ h) (hah : a ≤ 2*h) :
    (∫ σ in (0:ℝ)..a, wlWeight ρ σ) ≤ 3*sqrt ρ*sqrt h := by
  have hb := c3xDS_kernelMoment hρ ha haρ (q := 0) (by norm_num)
  simp only [Real.rpow_zero,mul_one,zero_add] at hb
  have hp : ρ^(-(1/4:ℝ))*ρ^(3/4:ℝ) = sqrt ρ := by
    rw [← Real.rpow_add hρ]
    norm_num [Real.sqrt_eq_rpow]
  have haPow : a^(5/4:ℝ) = a^(3/4:ℝ)*a^(1/2:ℝ) := by
    rw [← Real.rpow_add' ha (by norm_num : (3/4:ℝ)+(1/2:ℝ) ≠ 0)]
    norm_num
  have hs2 : sqrt 2 ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  calc
    _ ≤ 2*ρ^(-(1/4:ℝ))*a^(5/4:ℝ) := by convert hb using 1; ring
    _ = 2*ρ^(-(1/4:ℝ))*(a^(3/4:ℝ)*a^(1/2:ℝ)) := by rw [haPow]
    _ ≤ 2*ρ^(-(1/4:ℝ))*(ρ^(3/4:ℝ)*(2*h)^(1/2:ℝ)) := by
      gcongr
    _ = 2*sqrt 2*sqrt ρ*sqrt h := by
      rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      calc
        _ = 2*sqrt 2*(ρ^(-(1/4:ℝ))*ρ^(3/4:ℝ))*sqrt h := by ring
        _ = _ := by rw [hp]
    _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg ρ) (Real.sqrt_nonneg h)]

/--: the common WL weight, logarithmic for S and constant for D. -/
noncomputable def dsWeight (isS : Bool) (ρ σ : ℝ) : ℝ :=
  if isS then wlWeight ρ σ else 1

/-- Graph node C3X-DS (L.249–254): both weights are nonnegative. -/
lemma dsWeight_nonneg (isS : Bool) {ρ σ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) :
    0 ≤ dsWeight isS ρ σ := by
  cases isS
  · norm_num [dsWeight]
  · exact wlWeight_nonneg hσ hσρ

/-- Graph node C3X-DS (L.249–254): the power moments of either weight are integrable. -/
lemma intervalIntegrable_dsWeight_mul_rpow (isS : Bool) {ρ a q : ℝ} (hρ : 0 < ρ)
    (ha : 0 ≤ a) (haρ : a ≤ ρ) (hq : -1 < q) :
    IntervalIntegrable (fun σ => dsWeight isS ρ σ*σ^q) volume 0 a := by
  cases isS
  · simpa [dsWeight] using (show IntervalIntegrable (fun σ : ℝ => σ^q) volume 0 a from intervalIntegrable_rpow' hq)
  · exact intervalIntegrable_wlWeight_mul_rpow hρ ha haρ (by linarith)

/-- Graph node C3X-DS (L.249, L.254): the common large-σ moment bound. -/
theorem c3xDS_largeMoment_all (isS : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ σ in (0:ℝ)..ρ, dsWeight isS ρ σ*σ^(-(1/2:ℝ))) ≤ (10/3)*sqrt ρ := by
  cases isS
  · simp only [dsWeight,Bool.false_eq_true,ite_false,one_mul]
    rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
    norm_num [← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg ρ]
  · exact c3xDS_largeMoment hρ

/-- Graph node C3X-DS (L.250–254): the common small-σ moment bound. -/
theorem c3xDS_smallMoment_all (isS : Bool) {ρ a h : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (haρ : a ≤ ρ) (hh : 0 ≤ h) (hah : a ≤ 2*h) :
    (∫ σ in (0:ℝ)..a, dsWeight isS ρ σ) ≤ 3*sqrt ρ*sqrt h := by
  cases isS
  · simp only [dsWeight,Bool.false_eq_true,ite_false,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one]
    have hsρ := Real.sq_sqrt hρ.le
    have hsh := Real.sq_sqrt hh
    have hp : a^2 ≤ 2*ρ*h := by
      nlinarith [mul_le_mul haρ hah ha hρ.le]
    have hsprod : (sqrt ρ*sqrt h)^2 = ρ*h := by rw [mul_pow,hsρ,hsh]
    nlinarith [hsprod,Real.sqrt_nonneg ρ,Real.sqrt_nonneg h,
      mul_nonneg (Real.sqrt_nonneg ρ) (Real.sqrt_nonneg h),
      sq_nonneg (a-3*sqrt ρ*sqrt h)]
  · exact c3xDS_smallMoment hρ ha haρ hh hah

end CriticalCollapse.DsS3
