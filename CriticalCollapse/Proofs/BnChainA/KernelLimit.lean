module

public import CriticalCollapse.Proofs.BnChainA.RelativeRadius
public import CriticalCollapse.Proofs.Bnc04e.PositiveRows

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, kernel comparison
: the actual characteristic kernels differ by
the product of the cross-slope ratio and the two radius-ratio powers.
This is an identity for the ordinary kernels, before taking norms. -/
theorem bnc09RpLoc_kernel_relative_identity {c η q lam t : ℝ}
    {r s : ℝ × ℝ → ℝ} (vertical : Bool) {p : ℝ × ℝ}
    (hrp : 0 < r p) (hsp : 0 < s p)
    (hrz : 0 < r (characteristicPoint c vertical p t))
    (hsz : 0 < s (characteristicPoint c vertical p t))
    (hcoef : characteristicCoefficient c η vertical r p t ≠ 0) :
    characteristicKernel c η s vertical p q lam t =
      characteristicKernel c η r vertical p q lam t *
        (characteristicCoefficient c η vertical s p t /
          characteristicCoefficient c η vertical r p t *
        (s (characteristicPoint c vertical p t)/r (characteristicPoint c vertical p t))^(q/2-1) /
        (s p/r p)^(q/2)) := by
  rw [Real.div_rpow hsz.le hrz.le,Real.div_rpow hsp.le hrp.le]
  dsimp only [characteristicKernel]
  field_simp [hcoef,(Real.rpow_pos_of_pos hrp (q/2)).ne',
    (Real.rpow_pos_of_pos hsp (q/2)).ne',(Real.rpow_pos_of_pos hrz (q/2-1)).ne']

/-- Graph node BNC09-Rp-LOC#limit-c3, relative coefficient convergence
: a fixed positive limiting cross slope turns
uniform absolute slope convergence into uniform convergence of its ratio. -/
theorem bnc09RpLoc_slope_ratio_uniform_limit {α : Type*} {S : Set α}
    {a : α → ℝ} {an : ℕ → α → ℝ} {m : ℝ} (hm : 0 < m)
    (hlow : ∀ p ∈ S, m ≤ a p)
    (ha : TendstoUniformlyOn an a atTop S) :
    TendstoUniformlyOn (fun n p => an n p/a p) (fun _ => 1) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have he := Metric.tendstoUniformlyOn_iff.mp ha (δ*m) (mul_pos hδ hm)
  filter_upwards [he] with n hn p hp
  have hp0 : 0 < a p := hm.trans_le (hlow p hp)
  rw [Real.dist_eq,abs_sub_comm,div_sub_one hp0.ne',abs_div,abs_of_pos hp0]
  apply (div_lt_iff₀ hp0).mpr
  have hh := hn p hp
  rw [Real.dist_eq,abs_sub_comm] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left (hlow p hp) hδ.le)

/-- Graph node BNC09-Rp-LOC#limit-c3, uniform kernel multiplier
: uniform convergence of the three actual
ratios to one implies uniform convergence of their power product,
for every one of the four source characteristic rows. -/
theorem bnc09RpLoc_kernel_factor_uniform_limit {α : Type*} {S : Set α}
    {a b d : ℕ → α → ℝ} (q : ℝ)
    (ha : TendstoUniformlyOn a (fun _ => 1) atTop S)
    (hb : TendstoUniformlyOn b (fun _ => 1) atTop S)
    (hd : TendstoUniformlyOn d (fun _ => 1) atTop S) :
    TendstoUniformlyOn (fun n p => a n p*(b n p)^(q/2-1)/(d n p)^(q/2))
      (fun _ => 1) atTop S := by
  have ha' := tendsto_prod_principal_iff.mpr ha
  have hb' := tendsto_prod_principal_iff.mpr hb
  have hd' := tendsto_prod_principal_iff.mpr hd
  have hbpow := (Real.continuousAt_rpow_const (x := (1:ℝ))
    (q := q/2-1) (Or.inl (by norm_num))).tendsto.comp hb'
  have hdpow := (Real.continuousAt_rpow_const (x := (1:ℝ))
    (q := q/2) (Or.inl (by norm_num))).tendsto.comp hd'
  apply tendsto_prod_principal_iff.mp
  have hh := (ha'.mul hbpow).div hdpow (by simp : (1:ℝ)^(q/2) ≠ 0)
  change Tendsto (fun p : ℕ × α => a p.1 p.2 * b p.1 p.2 ^ (q/2-1) /
    d p.1 p.2 ^ (q/2)) (atTop ×ˢ 𝓟 S) (𝓝 (1 * 1^(q/2-1) / 1^(q/2))) at hh
  simp only [Real.one_rpow,one_mul,div_one] at hh
  convert hh using 1
  funext p
  rcases p with ⟨n,p⟩
  rfl

/-- Graph node BNC09-Rp-LOC#limit-c3, ordinary operator norm
: a relative bound for the actual
integrable kernels bounds the difference of the actual Borel row operators.
The singular endpoint is integrated with its original interval measure. -/
theorem bnc09RpLoc_borel_row_difference_bound {c η m M m' M' q lam δ : ℝ}
    (hη : 0 < η) {r s : ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r m M) (gs : CornerGeometry c η s m' M')
    (vertical : Bool) (hq : 0 < q) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (herror : ∀ p : bncPuncturedQuadrant c η,
      ∀ t ∈ Ioc 0 (characteristicLength c vertical p),
      |characteristicKernel c η s vertical p q lam t -
        characteristicKernel c η r vertical p q lam t| ≤
          δ*characteristicKernel c η r vertical p q lam t) :
    ‖borelRow hη gs vertical hq hlam - borelRow hη gr vertical hq hlam‖ ≤
      δ*(lam*(M/m)/q) := by
  have hK : 0 ≤ lam*(M/m)/q :=
    div_nonneg (mul_nonneg hlam (bnc0904_slope_ratio_nonneg hη gr)) hq.le
  apply bnc0904_borel_opNorm _ (mul_nonneg hδ hK)
  intro f p
  have hlen := bnc0904_characteristicLength_nonneg vertical p.property.1
  have hi := bnc0904_characteristicKernel_mass hη gr vertical p hq hlam
  have hik : IntervalIntegrable (characteristicKernel c η r vertical p q lam)
      volume 0 (characteristicLength c vertical p) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlen).mpr hi.1
  have hm := intervalIntegral.norm_integral_le_of_norm_le hlen
    (f := fun t => (characteristicKernel c η s vertical p q lam t -
      characteristicKernel c η r vertical p q lam t)*f (characteristicMap c η vertical p t))
    (g := fun t => (δ*characteristicKernel c η r vertical p q lam t)*‖f‖)
    (ae_of_all _ (fun t ht => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (herror p t ht) (bnc0904_borel_eval_bound f _)
        (norm_nonneg _) (by
          have hh := herror p t ht
          exact (abs_nonneg _).trans hh)))
    ((hik.const_mul δ).mul_const ‖f‖)
  have he : ((borelRow hη gs vertical hq hlam - borelRow hη gr vertical hq hlam) f).val p =
      ∫ t in (0:ℝ)..characteristicLength c vertical p,
        (characteristicKernel c η s vertical p q lam t -
          characteristicKernel c η r vertical p q lam t)*f (characteristicMap c η vertical p t) := by
    change rowValue s vertical q lam f p - rowValue r vertical q lam f p = _
    rw [rowValue,rowValue,← intervalIntegral.integral_sub
      (bnc0904_row_integrable hη gs vertical hq hlam f p)
      (bnc0904_row_integrable hη gr vertical hq hlam f p)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he,← Real.norm_eq_abs]
  apply hm.trans
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_right hi.2.2 (mul_nonneg hδ (norm_nonneg f))]

/-- Graph node BNC09-Rp-LOC#limit-c3, original coefficient limit
: uniform convergence of the within-domain
radius derivative gives uniform convergence of each actual cross slope. -/
theorem bnc09RpLoc_crossSlope_uniform_limit {c η : ℝ}
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    (vertical : Bool) :
    TendstoUniformlyOn (fun n => crossSlope c η (rn n) vertical)
      (crossSlope c η r vertical) atTop (bncQuadrant c η) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hgrad δ hδ] with n hn p hp
  have hh := hn p hp
  rw [dist_eq_norm] at hh
  cases vertical
  · have hb := ContinuousLinearMap.le_opNorm
      (fderivWithin ℝ r (bncQuadrant c η) p - fderivWithin ℝ (rn n) (bncQuadrant c η) p)
      ((0:ℝ),1)
    have hnrm : ‖((0:ℝ),(1:ℝ))‖ = 1 := by norm_num
    rw [hnrm,mul_one] at hb
    simpa only [crossSlope,Bool.false_eq_true,ite_false,Real.dist_eq,partialV,
      sub_apply,Real.norm_eq_abs] using hb.trans_lt hh
  · have hb := ContinuousLinearMap.le_opNorm
      (fderivWithin ℝ r (bncQuadrant c η) p - fderivWithin ℝ (rn n) (bncQuadrant c η) p)
      ((1:ℝ),0)
    have hnrm : ‖((1:ℝ),(0:ℝ))‖ = 1 := by norm_num
    rw [hnrm,mul_one] at hb
    have hb' : |partialU (bncQuadrant c η) r p - partialU (bncQuadrant c η) (rn n) p| < δ := by
      simpa only [partialU,sub_apply,Real.norm_eq_abs] using hb.trans_lt hh
    simpa only [crossSlope,ite_true,Real.dist_eq,neg_sub_neg,abs_sub_comm] using hb'

/-- Graph node BNC09-Rp-LOC#limit-c3, source row convergence
: C1 convergence of the radius with
the common source geometry gives operator norm convergence of each
of the four actual characteristic rows, despite the vanishing corner radius. -/
theorem bnc09RpLoc_actual_borel_row_limit {c η M q lam : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    (vertical : Bool) (hq : 0 < q) (hlam : 0 ≤ lam) :
    Tendsto (fun n => borelRow hη (gn n) vertical hq hlam) atTop
      (𝓝 (borelRow hη gr vertical hq hlam)) := by
  let D := bncPuncturedQuadrant c η
  let T : Set (D × ℝ) := {z | z.2 ∈ Ioc 0 (characteristicLength c vertical z.1)}
  have hratio : TendstoUniformly
      (fun n (p : D) => rn n p/r p) (fun _ => 1) atTop := by
    have hr := bnc09RpLoc_radius_ratio_uniform_limit hη
      (gr.regular.of_le (by norm_num)) (fun n => (gn n).regular.of_le (by norm_num))
      gr.corner (fun n => (gn n).corner)
      (fun p hp => by
        have hh := bnc0904_radius_comparison gr hp
        linarith [hh.1])
      hgrad
    apply tendstoUniformlyOn_univ.mp
    exact (hr.comp (fun p : D => p.val)).mono (by intro p _; exact p.property)
  have hcoef : TendstoUniformly
      (fun n (p : D) => crossSlope c η (rn n) vertical p / crossSlope c η r vertical p)
      (fun _ => 1) atTop := by
    have hh := bnc09RpLoc_slope_ratio_uniform_limit gr.lower_pos
      (fun p hp => by cases vertical <;> first | exact (gr.slopes p hp).2.2.1 | exact (gr.slopes p hp).1)
      (bnc09RpLoc_crossSlope_uniform_limit hgrad vertical)
    apply tendstoUniformlyOn_univ.mp
    exact (hh.comp (fun p : D => p.val)).mono (by intro p _; exact p.property.1)
  have hpoint (z : D × ℝ) (hz : z ∈ T) :
      characteristicPoint c vertical z.1 z.2 ∈ D := by
    refine ⟨bnc0904_characteristicPoint_mem vertical z.1.property.1 ⟨hz.1.le,hz.2⟩,?_⟩
    intro he
    cases vertical
    · have hh := congrArg Prod.fst he
      change c-z.2=c at hh
      linarith [hz.1]
    · have hh := congrArg Prod.snd he
      change c+z.2=c at hh
      linarith [hz.1]
  have hmap (z : D × ℝ) (hz : z ∈ T) :
      (characteristicMap c η vertical z.1 z.2).val = characteristicPoint c vertical z.1 z.2 := by
    have hh : characteristicPoint c vertical z.1 z.2 ∈ bncPuncturedQuadrant c η := hpoint z hz
    simp only [characteristicMap,dite_eq_left hh]
  have hfactor := bnc09RpLoc_kernel_factor_uniform_limit (α := D × ℝ) (S := T) q
    ((hcoef.comp (fun z : D × ℝ => characteristicMap c η vertical z.1 z.2)).tendstoUniformlyOn (s := T))
    ((hratio.comp (fun z : D × ℝ => characteristicMap c η vertical z.1 z.2)).tendstoUniformlyOn (s := T))
    ((hratio.comp (fun z : D × ℝ => z.1)).tendstoUniformlyOn (s := T))
  let K := lam*(M/(1/4))/q
  have hK : 0 ≤ K := div_nonneg
    (mul_nonneg hlam (bnc0904_slope_ratio_nonneg hη gr)) hq.le
  apply (tendsto_iff_norm_sub_tendsto_zero
    (f := fun n => borelRow hη (gn n) vertical hq hlam)
    (b := borelRow hη gr vertical hq hlam)).mpr
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have ht := Metric.tendstoUniformlyOn_iff.mp hfactor (δ/(K+1)) (by positivity)
  filter_upwards [ht] with n hn
  have herror : ∀ p : D, ∀ t ∈ Ioc 0 (characteristicLength c vertical p),
      |characteristicKernel c η (rn n) vertical p q lam t -
        characteristicKernel c η r vertical p q lam t| ≤
          (δ/(K+1))*characteristicKernel c η r vertical p q lam t := by
    intro p t ht
    have hz := hpoint (p,t) ht
    have hf := hn (p,t) ht
    rw [Real.dist_eq,abs_sub_comm] at hf
    dsimp only [Function.comp_def] at hf
    rw [hmap (p,t) ht] at hf
    have hcoefpos := (gr.lower_pos.trans_le
      (bnc0904_characteristic_slopes gr vertical p.property.1 ⟨ht.1.le,ht.2⟩).2.2.1)
    rw [bnc09RpLoc_kernel_relative_identity vertical
      (bnc0904_radius_positive gr p.property) (bnc0904_radius_positive (gn n) p.property)
      (bnc0904_radius_positive gr hz) (bnc0904_radius_positive (gn n) hz) hcoefpos.ne']
    have hk : 0 ≤ characteristicKernel c η r vertical p q lam t := by
      dsimp [characteristicKernel]
      exact div_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg hlam hcoefpos.le) (by norm_num))
          (Real.rpow_nonneg (bnc0904_radius_positive gr hz).le _))
        (Real.rpow_nonneg (bnc0904_radius_positive gr p.property).le _)
    have he : crossSlope c η (rn n) vertical (characteristicPoint c vertical p t) /
        crossSlope c η r vertical (characteristicPoint c vertical p t) =
        characteristicCoefficient c η vertical (rn n) p t /
          characteristicCoefficient c η vertical r p t := by cases vertical <;> rfl
    rw [he] at hf
    rw [← mul_sub_one,abs_mul,abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_left hf.le hk).trans_eq (mul_comm _ _)
  have hb := bnc09RpLoc_borel_row_difference_bound hη gr (gn n) vertical hq hlam
    (by positivity : 0 ≤ δ/(K+1)) herror
  rw [Real.dist_eq,sub_zero]
  have he : |‖borelRow hη (gn n) vertical hq hlam - borelRow hη gr vertical hq hlam‖| =
      ‖borelRow hη (gn n) vertical hq hlam - borelRow hη gr vertical hq hlam‖ :=
    abs_of_nonneg (norm_nonneg (borelRow hη (gn n) vertical hq hlam - borelRow hη gr vertical hq hlam))
  rw [he]
  apply hb.trans_lt
  change δ/(K+1)*K < δ
  rw [div_mul_eq_mul_div,(div_lt_iff₀ (by positivity : 0 < K+1))]
  nlinarith

end CriticalCollapse.BnChainA
