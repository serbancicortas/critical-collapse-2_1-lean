module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Bnc04b

open Set MeasureTheory Filter Topology

/-- Graph node BNC09-04: the positive-power
radius derivative integrates to the endpoint difference, even at r(0)=0.
The three source weights use p=5/2, 3/2 and 1/2. -/
theorem bnc0904_power_weight_integral {L p : ℝ} (hL : 0 ≤ L) (hp : 0 < p)
    {R R' : ℝ → ℝ} (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t) :
    IntervalIntegrable (fun t => R' t*p*(R t)^(p-1)) volume 0 L ∧
      (∫ t in (0 : ℝ)..L, R' t*p*(R t)^(p-1)) = (R L)^p-(R 0)^p := by
  have hs : ContinuousOn (fun t => (R t)^p) (Icc 0 L) :=
    hc.rpow_const (fun _ _ => Or.inr hp.le)
  have hsd : ∀ t ∈ Ioo 0 L, HasDerivAt (fun t => (R t)^p)
      (R' t*p*(R t)^(p-1)) t := fun t ht => (hd t ht).rpow_const (Or.inl (hR t ht).ne')
  have hpos : ∀ t ∈ Ioo 0 L, 0 ≤ R' t*p*(R t)^(p-1) := by
    intro t ht
    exact mul_nonneg (mul_nonneg (hR' t ht) hp.le) (Real.rpow_nonneg (hR t ht).le _)
  have hi : IntervalIntegrable (fun t => R' t*p*(R t)^(p-1)) volume 0 L := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hL] using hs
    · simpa only [min_eq_left hL,max_eq_right hL] using hsd
    · simpa only [min_eq_left hL,max_eq_right hL] using hpos
  exact ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hs hsd hi⟩

/-- Graph node BNC09-04: bounded continuous
interior sources dominated by a power-weight derivative are integrable and
obey the exact endpoint-difference estimate, without endpoint differentiability. -/
theorem bnc0904_dominated_power_integral {L p M : ℝ} (hL : 0 ≤ L) (hp : 0 < p)
    {R R' f : ℝ → ℝ} (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (hf : ContinuousOn f (Ioo 0 L))
    (hb : ∀ t ∈ Ioo 0 L, |f t| ≤ M*(R' t*p*(R t)^(p-1))) :
    IntervalIntegrable f volume 0 L ∧
      |∫ t in (0 : ℝ)..L, f t| ≤ M*((R L)^p-(R 0)^p) := by
  obtain ⟨hi,he⟩ := bnc0904_power_weight_integral hL hp hc hd hR hR'
  have hiM := hi.const_mul M
  have hif : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
    have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mp hiM
    apply hg.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ht
  refine ⟨hif,?_⟩
  calc
    |∫ t in (0 : ℝ)..L, f t| ≤ ∫ t in (0 : ℝ)..L, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ t in (0 : ℝ)..L, M*(R' t*p*(R t)^(p-1)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hL hif.abs hiM hb
    _ = M*((R L)^p-(R 0)^p) := by rw [intervalIntegral.integral_const_mul,he]

/-- Graph node BNC09-04: pointwise sup-norm
row bound for all four power-weight transport maps, including segments that
start at r=0. K is the coefficient-ratio bound; in the source the four
choices give c/5, 5c, c, 5c. No endpoint Ck extension is required. -/
theorem bnc0904_powerTransport_bound {L p K S : ℝ} (hL : 0 ≤ L) (hp : 0 < p)
    (hK : 0 ≤ K) (hS : 0 ≤ S) {R R' a f : ℝ → ℝ}
    (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR0 : 0 ≤ R 0) (hRL : 0 < R L)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (ha : ContinuousOn a (Ioo 0 L)) (hf : ContinuousOn f (Ioo 0 L))
    (hcoef : ∀ t ∈ Ioo 0 L, 0 ≤ a t ∧ a t ≤ K*p*R' t)
    (hfield : ∀ t ∈ Ioo 0 L, |f t| ≤ S) :
    IntervalIntegrable (fun t => a t*(R t)^(p-1)*f t) volume 0 L ∧
      |(∫ t in (0 : ℝ)..L, a t*(R t)^(p-1)*f t)/(R L)^p| ≤ K*S := by
  have hcont : ContinuousOn (fun t => a t*(R t)^(p-1)*f t) (Ioo 0 L) :=
    (ha.mul ((hc.mono Ioo_subset_Icc_self).rpow_const
      (fun t ht => Or.inl (hR t ht).ne'))).mul hf
  have hbound : ∀ t ∈ Ioo 0 L,
      |a t*(R t)^(p-1)*f t| ≤ (K*S)*(R' t*p*(R t)^(p-1)) := by
    intro t ht
    have hrp : 0 ≤ (R t)^(p-1) := Real.rpow_nonneg (hR t ht).le _
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hcoef t ht).1 hrp)]
    calc
      a t*(R t)^(p-1)*|f t| ≤ (K*p*R' t)*(R t)^(p-1)*S :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hcoef t ht).2 hrp) (hfield t ht)
          (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hK hp.le) (hR' t ht)) hrp)
      _ = (K*S)*(R' t*p*(R t)^(p-1)) := by ring
  obtain ⟨hi,hb⟩ := bnc0904_dominated_power_integral hL hp hc hd hR hR' hcont hbound
  refine ⟨hi,?_⟩
  have hden : 0 < (R L)^p := Real.rpow_pos_of_pos hRL _
  rw [abs_div,abs_of_pos hden,div_le_iff₀ hden]
  calc
    |∫ t in (0 : ℝ)..L, a t*(R t)^(p-1)*f t| ≤ (K*S)*((R L)^p-(R 0)^p) := hb
    _ ≤ (K*S)*(R L)^p := mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg hR0 _)) (mul_nonneg hK hS)

/-- Graph node BNC09-04: common form of the four
source row estimates. The choices (m,lambda)=(5,1),(1,5),(3,3),(1,5)
give c/5,5c,c,5c, respectively. The coefficient ratio is the geometric
bound A<=c R', not an assumed operator-norm estimate. -/
theorem bnc0904_scaledRow_bound {L m lambda c S : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hlambda : 0 ≤ lambda) (hc0 : 0 ≤ c) (hS : 0 ≤ S)
    {R R' A f : ℝ → ℝ} (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t) (hR0 : 0 ≤ R 0) (hRL : 0 < R L)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (hA : ContinuousOn A (Ioo 0 L)) (hf : ContinuousOn f (Ioo 0 L))
    (hcoef : ∀ t ∈ Ioo 0 L, 0 ≤ A t ∧ A t ≤ c*R' t)
    (hfield : ∀ t ∈ Ioo 0 L, |f t| ≤ S) :
    IntervalIntegrable (fun t => (lambda*A t/2)*(R t)^(m/2-1)*f t) volume 0 L ∧
      |(∫ t in (0 : ℝ)..L, (lambda*A t/2)*(R t)^(m/2-1)*f t)/(R L)^(m/2)| ≤
        (lambda*c/m)*S := by
  apply bnc0904_powerTransport_bound hL (show 0 < m/2 by linarith)
    (div_nonneg (mul_nonneg hlambda hc0) hm.le) hS hc hd hR hR0 hRL hR'
    ((continuousOn_const.mul hA).div_const 2) hf _ hfield
  intro t ht
  refine ⟨div_nonneg (mul_nonneg hlambda (hcoef t ht).1) (by norm_num),?_⟩
  calc
    lambda*A t/2 ≤ lambda*(c*R' t)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef t ht).2 hlambda) (by norm_num)
    _ = (lambda*c/m)*(m/2)*R' t := by field_simp

/-- Graph node BNC09-04: a bounded jet need not
extend continuously to the corner, but its positive radius-power weight does.
This is the corner limit needed in the characteristic integral identities. -/
theorem bnc0904_corner_weight_continuous {L p S : ℝ} (hL : 0 ≤ L) (hp : 0 < p)
    {R T : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 L)) (hR0 : R 0=0)
    (hT : ContinuousOn T (Ioc 0 L)) (hbound : ∀ t ∈ Icc 0 L, |T t| ≤ S) :
    ContinuousOn (fun t => (R t)^p*T t) (Icc 0 L) := by
  have hRp : ContinuousOn (fun t => (R t)^p) (Icc 0 L) :=
    hR.rpow_const (fun _ _ => Or.inr hp.le)
  intro x hx
  by_cases hx0 : x=0
  · subst x
    have hB : IsBoundedUnder (· ≤ ·) (𝓝[Icc (0 : ℝ) L] 0) ((norm : ℝ → ℝ) ∘ T) := by
      apply isBoundedUnder_of_eventually_le (a := S)
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [Function.comp_apply,Real.norm_eq_abs] using hbound t ht
    have hRp0 : Tendsto (fun t => (R t)^p) (𝓝[Icc (0 : ℝ) L] 0) (𝓝 0) := by
      simpa only [hR0,Real.zero_rpow hp.ne'] using (hRp 0 (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl,hL⟩)).tendsto
    have hlim := hRp0.zero_mul_isBoundedUnder_le hB
    simpa only [ContinuousWithinAt,hR0,Real.zero_rpow hp.ne',zero_mul] using hlim
  · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hnh : Ioc (0 : ℝ) L ∈ 𝓝[Icc (0 : ℝ) L] x := by
      have hpos : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hxp
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hpos] with t ht ht0
      exact ⟨ht0,ht.2⟩
    exact (hRp x hx).mul ((hT x ⟨hxp,hx.2⟩).mono_of_mem_nhdsWithin hnh)

/-- Graph node BNC09-04: endpoint FTC for a
bounded jet weighted by a positive radius power, allowing r=0 at the
corner and only continuity away from it. Absolute integrability is supplied
by the power-weight bounds above for the source transport rows. -/
theorem bnc0904_corner_weighted_transport {L p S : ℝ} (hL : 0 ≤ L) (hp : 0 < p)
    {R T G : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 L)) (hR0 : R 0=0)
    (hT : ContinuousOn T (Ioc 0 L)) (hbound : ∀ t ∈ Icc 0 L, |T t| ≤ S)
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt (fun t => (R t)^p*T t) (G t) t)
    (hG : IntervalIntegrable G volume 0 L) :
    (R L)^p*T L = ∫ t in (0 : ℝ)..L, G t := by
  have hc := bnc0904_corner_weight_continuous hL hp hR hR0 hT hbound
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hc hd hG
  simpa only [hR0,Real.zero_rpow hp.ne',zero_mul,sub_zero] using hftc.symm


/-- Graph node BNC09-04: measurable version of
power-weight domination. This supplies integrability for bounded measurable
transport inputs without imposing continuity on the input function. -/
theorem bnc0904_dominated_power_integral_measurable {L p M : ℝ}
    (hL : 0 ≤ L) (hp : 0 < p) {R R' f : ℝ → ℝ}
    (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hb : ∀ t ∈ Ioo 0 L, |f t| ≤ M*(R' t*p*(R t)^(p-1))) :
    IntervalIntegrable f volume 0 L ∧
      |∫ t in (0 : ℝ)..L, f t| ≤ M*((R L)^p-(R 0)^p) := by
  obtain ⟨hi,he⟩ := bnc0904_power_weight_integral hL hp hc hd hR hR'
  have hiM := hi.const_mul M
  have hif : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
    have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mp hiM
    apply hg.mono' hf
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ht
  refine ⟨hif,?_⟩
  calc
    |∫ t in (0 : ℝ)..L, f t| ≤ ∫ t in (0 : ℝ)..L, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ t in (0 : ℝ)..L, M*(R' t*p*(R t)^(p-1)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hL hif.abs hiM hb
    _ = M*((R L)^p-(R 0)^p) := by rw [intervalIntegral.integral_const_mul,he]

/-- Graph node BNC09-04: the transport sup-norm
row estimate holds for bounded measurable inputs. This is an integral
estimate, not yet the construction of the source's quadrant operator. -/
theorem bnc0904_measurable_powerTransport_bound {L p K S : ℝ}
    (hL : 0 ≤ L) (hp : 0 < p) (hK : 0 ≤ K) (hS : 0 ≤ S)
    {R R' a f : ℝ → ℝ} (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t) (hR0 : 0 ≤ R 0) (hRL : 0 < R L)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (ha : ContinuousOn a (Ioo 0 L))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hcoef : ∀ t ∈ Ioo 0 L, 0 ≤ a t ∧ a t ≤ K*p*R' t)
    (hfield : ∀ t ∈ Ioo 0 L, |f t| ≤ S) :
    IntervalIntegrable (fun t => a t*(R t)^(p-1)*f t) volume 0 L ∧
      |(∫ t in (0 : ℝ)..L, a t*(R t)^(p-1)*f t)/(R L)^p| ≤ K*S := by
  have hm : AEStronglyMeasurable (fun t => a t*(R t)^(p-1)*f t)
      (volume.restrict (Ioo 0 L)) :=
    ((ha.mul ((hc.mono Ioo_subset_Icc_self).rpow_const
      (fun t ht => Or.inl (hR t ht).ne'))).aestronglyMeasurable measurableSet_Ioo).mul hf
  have hbound : ∀ t ∈ Ioo 0 L,
      |a t*(R t)^(p-1)*f t| ≤ (K*S)*(R' t*p*(R t)^(p-1)) := by
    intro t ht
    have hrp : 0 ≤ (R t)^(p-1) := Real.rpow_nonneg (hR t ht).le _
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hcoef t ht).1 hrp)]
    calc
      a t*(R t)^(p-1)*|f t| ≤ (K*p*R' t)*(R t)^(p-1)*S :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hcoef t ht).2 hrp) (hfield t ht)
          (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hK hp.le) (hR' t ht)) hrp)
      _ = (K*S)*(R' t*p*(R t)^(p-1)) := by ring
  obtain ⟨hi,hb⟩ := bnc0904_dominated_power_integral_measurable hL hp hc hd hR hR' hm hbound
  refine ⟨hi,?_⟩
  have hden : 0 < (R L)^p := Real.rpow_pos_of_pos hRL _
  rw [abs_div,abs_of_pos hden,div_le_iff₀ hden]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.rpow_nonneg hR0 _)) (mul_nonneg hK hS))

end CriticalCollapse.Bnc04b
