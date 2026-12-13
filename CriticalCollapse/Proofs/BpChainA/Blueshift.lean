module

public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion
public import CriticalCollapse.Proofs.BPIds2.Identities
public import CriticalCollapse.Proofs.Ext.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory

/-- The incoming-cone source b after substituting r=-u/2,
. -/
noncomputable def coneB (L u0 : ℝ) (gamma : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in u0..u, (L / 4) * |t| * gamma t

/-- The incoming-cone source s after substituting r=-u/2,
. -/
noncomputable def coneS (L u0 : ℝ) (gamma : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in u0..u, (L / 16) * t ^ 2 * gamma t

/-- Graph node BP-BS(b), algebra step:
the normalized cone mass identity and m>=1 imply the source gamma bound.
This is a pointwise algebra helper, not the full BP-BS export. -/
theorem bs_gamma_lower {L u gamma m : ℝ} (hL : 0 < L) (hu : u < 0)
    (hgamma : 0 < gamma) (hm : 1 ≤ m)
    (hidentity : gamma * (1 - m + L * u ^ 2 / 4) = 2) :
    8 / (L * u ^ 2) ≤ gamma := by
  apply (div_le_iff₀ (mul_pos hL (sq_pos_of_ne_zero hu.ne))).mpr
  nlinarith [mul_nonneg hgamma.le (sub_nonneg.mpr hm)]

/-- Graph node BP-BS(f), normalized-cone comparison
: s <= |u0| b / 4 follows by integration. -/
theorem bs_s_le_b {L u0 u : ℝ} {gamma : ℝ → ℝ}
    (hL : 0 ≤ L) (hu : u ∈ Ico u0 0)
    (hc : ContinuousOn gamma (Ico u0 0))
    (hgamma : ∀ t ∈ Ico u0 0, 0 ≤ gamma t) :
    coneS L u0 gamma u ≤ (|u0| / 4) * coneB L u0 gamma u := by
  have hsub : Icc u0 u ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hg : ContinuousOn gamma (Icc u0 u) := hc.mono hsub
  have hbs : ContinuousOn (fun t => (L / 4) * |t| * gamma t) (Icc u0 u) := by fun_prop
  have hss : ContinuousOn (fun t => (L / 16) * t ^ 2 * gamma t) (Icc u0 u) := by fun_prop
  have hh := intervalIntegral.integral_mono_on hu.1
    (hss.intervalIntegrable_of_Icc (μ := volume) hu.1)
    ((hbs.const_mul (|u0| / 4)).intervalIntegrable_of_Icc (μ := volume) hu.1) (fun t ht => ?_)
  · simpa only [coneS, coneB, intervalIntegral.integral_const_mul] using hh
  · have htn : t < 0 := (hsub ht).2
    have hu0n : u0 < 0 := hu.1.trans_lt hu.2
    have habs : |t| ≤ |u0| := by rw [abs_of_neg htn, abs_of_neg hu0n]; linarith [ht.1]
    have hk : 0 ≤ (L / 4) * |t| * gamma t := by positivity [hgamma t (hsub ht)]
    calc
      (L / 16) * t ^ 2 * gamma t = (|t| / 4) * ((L / 4) * |t| * gamma t) := by
        rw [← sq_abs t]; ring
      _ ≤ (|u0| / 4) * ((L / 4) * |t| * gamma t) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs (by norm_num)) hk

/-- Graph node BP-BS(f), normalized-cone monotonicity
: b and s are nondecreasing. -/
theorem bs_monotone {L u0 : ℝ} {gamma : ℝ → ℝ}
    (hL : 0 ≤ L) (hc : ContinuousOn gamma (Ico u0 0))
    (hgamma : ∀ t ∈ Ico u0 0, 0 ≤ gamma t) :
    MonotoneOn (coneB L u0 gamma) (Ico u0 0) ∧
    MonotoneOn (coneS L u0 gamma) (Ico u0 0) := by
  constructor
  all_goals
    intro u hu v hv huv
    have hsub : Icc u0 v ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hv.2⟩
    have hg : ContinuousOn gamma (Icc u0 v) := hc.mono hsub
  · have hb : ContinuousOn (fun t => (L / 4) * |t| * gamma t) (Icc u0 v) := by fun_prop
    apply intervalIntegral.integral_mono_interval le_rfl hu.1 huv ?_ (hb.intervalIntegrable_of_Icc (μ := volume) hv.1)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have hgt := hgamma t (hsub ⟨ht.1.le, ht.2⟩)
    positivity
  · have hs : ContinuousOn (fun t => (L / 16) * t ^ 2 * gamma t) (Icc u0 v) := by fun_prop
    apply intervalIntegral.integral_mono_interval le_rfl hu.1 huv ?_ (hs.intervalIntegrable_of_Icc (μ := volume) hv.1)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have hgt := hgamma t (hsub ⟨ht.1.le, ht.2⟩)
    positivity

/-- Graph node BP-BS(e), normalized-cone integration step
: integrate the lower gamma bound to obtain
b >= 2 log(u0/u). This helper does not assume a mass-gap theorem. -/
theorem bs_b_lower {L u0 u : ℝ} {gamma : ℝ → ℝ}
    (hL : 0 < L) (hu : u ∈ Ico u0 0)
    (hc : ContinuousOn gamma (Ico u0 0))
    (hgamma : ∀ t ∈ Ico u0 0, 8 / (L * t ^ 2) ≤ gamma t) :
    2 * Real.log (u0 / u) ≤ coneB L u0 gamma u := by
  have hu0 : u0 < 0 := hu.1.trans_lt hu.2
  have hsub : Icc u0 u ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hg : ContinuousOn gamma (Icc u0 u) := hc.mono hsub
  have hbc : ContinuousOn (fun t => (L / 4) * |t| * gamma t) (Icc u0 u) := by fun_prop
  have hic : ContinuousOn (fun t : ℝ => -2 * t⁻¹) (Icc u0 u) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hsub ht).2.ne))
  have hh := intervalIntegral.integral_mono_on hu.1
    (hic.intervalIntegrable_of_Icc (μ := volume) hu.1)
    (hbc.intervalIntegrable_of_Icc (μ := volume) hu.1) (fun t ht => ?_)
  · calc
      2 * Real.log (u0 / u) = -2 * Real.log (u / u0) := by
        rw [Real.log_div hu0.ne hu.2.ne, Real.log_div hu.2.ne hu0.ne]; ring
      _ = ∫ t in u0..u, -2 * t⁻¹ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_neg hu0 hu.2]
      _ ≤ _ := hh
  · have htn := (hsub ht).2
    calc
      -2 * t⁻¹ = (L / 4) * |t| * (8 / (L * t ^ 2)) := by
        rw [abs_of_neg htn]
        (field_simp; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgamma t (hsub ht)) (by positivity)

/-- Graph node BP-BS(e), exponential consequence:
the logarithmic lower bound gives precisely exp(-b) <= (u/u0)^2. -/
theorem bs_exp_decay {u0 u b : ℝ} (hu0 : u0 < 0) (hu : u < 0)
    (hb : 2 * Real.log (u0 / u) ≤ b) :
    Real.exp (-b) ≤ (u / u0) ^ 2 := by
  have hratio : 0 < u0 / u := div_pos_of_neg_of_neg hu0 hu
  calc
    Real.exp (-b) ≤ Real.exp (-(2 * Real.log (u0 / u))) := Real.exp_le_exp.mpr (neg_le_neg hb)
    _ = (u / u0) ^ 2 := by
      rw [show -(2 * Real.log (u0 / u)) = -(Real.log (u0 / u) + Real.log (u0 / u)) by ring,
        Real.exp_neg, Real.exp_add, Real.exp_log hratio]
      field_simp

/-- Graph node BP-BS(e), divergence step:
the source exponential bound forces b to tend to infinity at the cone tip. -/
theorem bs_b_tendsto {u0 : ℝ} {b : ℝ → ℝ} (hu0 : u0 < 0)
    (hb : ∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b u) :
    Tendsto b (𝓝[<] 0) atTop := by
  have hexp : Tendsto (fun u => Real.exp (-b u)) (𝓝[<] 0) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun u => (Real.exp_pos (-b u)).le))
    · filter_upwards [Ioo_mem_nhdsLT hu0] with u hu
      exact bs_exp_decay hu0 hu.2 (hb u ⟨hu.1.le, hu.2⟩)
    · have hc : ContinuousAt (fun u : ℝ => (u / u0) ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hneg := Real.tendsto_exp_comp_nhds_zero.mp hexp
  simpa only [Function.comp_def, neg_neg] using tendsto_neg_atBot_atTop.comp hneg

/-- Graph node BP-BS(f), weighted exponential primitive
: the exact factor is 4/L. The proof uses FTC
only on a closed subinterval of the source half-open interval. -/
theorem bs_weighted_exp_integral {L u0 u : ℝ} {gamma : ℝ → ℝ}
    (hL : L ≠ 0) (hu : u ∈ Ico u0 0)
    (hc : ContinuousOn gamma (Ico u0 0)) :
    (∫ t in u0..u, |t| * gamma t * Real.exp (coneB L u0 gamma t)) =
      (4 / L) * (Real.exp (coneB L u0 gamma u) - 1) := by
  have hsub : Icc u0 u ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hg : ContinuousOn gamma (Icc u0 u) := hc.mono hsub
  have hk : ContinuousOn (fun t => (L / 4) * |t| * gamma t) (Icc u0 u) := by fun_prop
  have hbc : ContinuousOn (coneB L u0 gamma) (Icc u0 u) := Ext.continuousOn_primitive_Icc hu.1 hk
  have hfc : ContinuousOn (fun t => (4 / L) * Real.exp (coneB L u0 gamma t)) (Icc u0 u) := by fun_prop
  have hic : ContinuousOn (fun t => |t| * gamma t * Real.exp (coneB L u0 gamma t)) (Icc u0 u) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hfc
    (f' := fun t => |t| * gamma t * Real.exp (coneB L u0 gamma t))
    (fun t ht => ?_) (hic.intervalIntegrable_of_Icc (μ := volume) hu.1)
  · have hzero : coneB L u0 gamma u0 = 0 := by simp [coneB]
    simpa only [hzero, Real.exp_zero, mul_one, mul_sub] using hFTC
  · have hd : HasDerivAt (coneB L u0 gamma) ((L / 4) * |t| * gamma t) t :=
      Ext.hasDerivAt_primitive_of_continuousOn hk ht
    convert hd.exp.const_mul (4 / L) using 1
    field_simp

end CriticalCollapse.BpChainA
