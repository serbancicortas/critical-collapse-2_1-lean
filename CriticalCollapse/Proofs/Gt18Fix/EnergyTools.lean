module

public import CriticalCollapse.Proofs.Gt18p.UniformGeometry
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p Filter Topology

/-- Graph node GT-18p#source-L2-gronwall-closure:
Cauchy–Schwarz for the outgoing primitive, divided by the radius. This elementary
analysis lemma is used with the actual second radius derivatives. -/
theorem outgoing_primitive_sq_div_le {u v c : ℝ} {r : ℝ} {f : ℝ → ℝ}
    (huv : u ≤ v) (hc : 0 < c) (hr : c * (v - u) ≤ r)
    (hf : ContinuousOn f (Icc u v)) :
    (∫ y in u..v, f y) ^ 2 / r ≤ c⁻¹ * ∫ y in u..v, f y ^ 2 := by
  by_cases he : u = v
  · subst v
    simp
  have hgap : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv he)
  have hr0 : 0 < r := (mul_pos hc hgap).trans_le hr
  have hi := interval_weighted_integral_sq_le huv (r := fun _ => 1) continuousOn_const hf
    (fun _ _ => by norm_num)
  simp only [one_mul, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
  have hI : 0 ≤ ∫ y in u..v, f y ^ 2 :=
    intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
  apply (div_le_iff₀ hr0).2
  have h := mul_le_mul_of_nonneg_left hr (mul_nonneg (inv_nonneg.mpr hc.le) hI)
  have heq : (c⁻¹ * (∫ y in u..v, f y ^ 2)) * (c * (v - u)) =
      (v - u) * (∫ y in u..v, f y ^ 2) := by field_simp
  rw [heq] at h
  exact hi.trans h

/-- Graph node GT-18p#source-L2-gronwall-closure:
a continuous source vanishing linearly at the centre has a continuous squared
radius quotient. The total quotient at the centre is zero. -/
theorem continuousOn_sq_div_radius {d c K : ℝ} (hc : 0 < c)
    {f r : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d))
    (hr : ContinuousOn r (CentreExt.centreTriangle 0 d))
    (hlower : ∀ p ∈ CentreExt.centreTriangle 0 d, c * (p.2 - p.1) ≤ r p)
    (hzero : ∀ t ∈ Icc 0 d, r (t, t) = 0)
    (hbound : ∀ p ∈ CentreExt.centreTriangle 0 d, |f p| ≤ K * (p.2 - p.1)) :
    ContinuousOn (fun p => f p ^ 2 / r p) (CentreExt.centreTriangle 0 d) := by
  have hnonneg : ∀ p ∈ CentreExt.centreTriangle 0 d, 0 ≤ r p := by
    intro p hp
    exact (mul_nonneg hc.le (sub_nonneg.mpr hp.2.1)).trans (hlower p hp)
  have hb : ∀ p ∈ CentreExt.centreTriangle 0 d,
      f p ^ 2 / r p ≤ (K ^ 2 / c) * (p.2 - p.1) := by
    intro p hp
    by_cases he : p.1 = p.2
    · have ep : p = (p.1, p.1) := by ext <;> simp [he]
      rw [ep, hzero p.1 ⟨hp.1, hp.2.1.trans hp.2.2⟩]
      simp
    have hg : 0 < p.2 - p.1 := sub_pos.mpr (lt_of_le_of_ne hp.2.1 he)
    have hr0 := (mul_pos hc hg).trans_le (hlower p hp)
    have hh := mul_self_le_mul_self (abs_nonneg (f p)) (hbound p hp)
    rw [← sq_abs (f p)]
    apply (div_le_iff₀ hr0).2
    have hm := mul_le_mul_of_nonneg_left (hlower p hp)
      (mul_nonneg (div_nonneg (sq_nonneg K) hc.le) hg.le)
    have heq : (K ^ 2 / c * (p.2 - p.1)) * (c * (p.2 - p.1)) =
        (K * (p.2 - p.1)) ^ 2 := by field_simp
    rw [heq] at hm
    nlinarith [sq_abs (f p)]
  intro p hp
  by_cases he : p.1 = p.2
  · have ep : p = (p.1, p.1) := by ext <;> simp [he]
    have hz : r p = 0 := by rw [ep]; exact hzero p.1 ⟨hp.1, hp.2.1.trans hp.2.2⟩
    change Tendsto (fun q => f q ^ 2 / r q) (𝓝[CentreExt.centreTriangle 0 d] p)
      (𝓝 (f p ^ 2 / r p))
    rw [hz, div_zero]
    apply squeeze_zero'
      (eventually_nhdsWithin_of_forall fun q hq => div_nonneg (sq_nonneg _) (hnonneg q hq))
      (eventually_nhdsWithin_of_forall fun q hq => hb q hq)
    have hcont : Continuous (fun q : ℝ × ℝ => (K ^ 2 / c) * (q.2 - q.1)) := by fun_prop
    simpa only [← he, sub_self, mul_zero] using (hcont.continuousAt (x := p)).continuousWithinAt (s := CentreExt.centreTriangle 0 d) |>.tendsto
  · exact ((hf p hp).pow 2).div (hr p hp)
      (ne_of_gt ((mul_pos hc (sub_pos.mpr (lt_of_le_of_ne hp.2.1 he))).trans_le (hlower p hp)))

/-- Graph node GT-18p#source-L2-gronwall-closure:
the scalar Gronwall closure with the source's absorbable `C δ E(s)` term.
This is an analysis helper; the PDE energy inequality is a separate obligation. -/
theorem gt18p_gronwall_absorb {d C : ℝ} {E : ℝ → ℝ}
    (hE : ContinuousOn E (Icc 0 d)) (hC : 0 ≤ C)
    (hsmall : C * d ≤ 1 / 2) (hpos : ∀ s ∈ Icc 0 d, 0 ≤ E s)
    (hineq : ∀ s ∈ Icc 0 d,
      E s ≤ C * (∫ t in 0..s, E t) + C * d * E s) :
    ∀ s ∈ Icc 0 d, E s = 0 := by
  have habs : ∀ s ∈ Icc 0 d, E s ≤ 0 + ∫ t in 0..s, (2 * C) * E t := by
    intro s hs
    rw [intervalIntegral.integral_const_mul, zero_add]
    have hi := hineq s hs
    have hm := mul_le_mul_of_nonneg_right hsmall (hpos s hs)
    nlinarith
  have hz := Ext.gronwall_integral_const hE (show 0 ≤ 2 * C by positivity) habs
  intro s hs
  exact le_antisymm (by simpa only [zero_mul] using hz s hs) (hpos s hs)

/-- Graph node GT-18p#source-L2-gronwall-closure:
the outgoing primitive of continuous coefficients is continuous on the closed triangle. -/
lemma continuousOn_outgoingIntegral {d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    ContinuousOn (fun p => ∫ y in p.1..p.2, f (p.1, y)) (CentreExt.centreTriangle 0 d) := by
  let D := CentreExt.centreTriangle 0 d
  let F : C(D, ℝ) := ⟨fun p => f p, hf.domRestrict⟩
  obtain ⟨G, hG⟩ := F.exists_restrict_eq (isCompact_centreTriangle d).isClosed
  have hGe : ∀ p ∈ D, G p = f p := by
    intro p hp
    exact congrArg (fun H : C(D, ℝ) => H ⟨p, hp⟩) hG
  have hG0 : Continuous (fun p : ℝ × ℝ => ∫ y in 0..p.2, G (p.1, y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ => fun y : ℝ => G (p.1, y))
    · fun_prop
    · exact continuous_snd
  have hG1 : Continuous (fun p : ℝ × ℝ => ∫ y in 0..p.1, G (p.1, y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ => fun y : ℝ => G (p.1, y))
    · fun_prop
    · exact continuous_fst
  apply (hG0.sub hG1).continuousOn.congr
  intro p hp
  change (∫ y in p.1..p.2, f (p.1, y)) =
    (∫ y in 0..p.2, G (p.1, y)) - ∫ y in 0..p.1, G (p.1, y)
  have hcont : Continuous (fun y : ℝ => G (p.1, y)) := by fun_prop
  rw [intervalIntegral.integral_interval_sub_left
    (f := fun y : ℝ => G (p.1, y)) (μ := volume)
    (hcont.intervalIntegrable 0 p.2) (hcont.intervalIntegrable 0 p.1)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hp.2.1] at hy
  exact (hGe (p.1, y) ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩).symm

/-- Graph node GT-18p#source-L2-gronwall-closure:
the outgoing primitive estimate integrated on the actual past triangle. This is
an analysis lemma, with no lapse or scalar equation assumed. -/
theorem outgoing_primitive_L2 {s d c : ℝ} (hs : s ∈ Icc 0 d) (hc : 0 < c)
    {f g r : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d))
    (hg : ContinuousOn g (CentreExt.centreTriangle 0 d))
    (hr : ContinuousOn r (CentreExt.centreTriangle 0 d))
    (hlower : ∀ p ∈ CentreExt.centreTriangle 0 d, c * (p.2 - p.1) ≤ r p)
    (hzero : ∀ t ∈ Icc 0 d, r (t, t) = 0)
    (hbound : ∃ K, ∀ p ∈ CentreExt.centreTriangle 0 d, |g p| ≤ K * (p.2 - p.1))
    (heq : ∀ p ∈ CentreExt.centreTriangle 0 d, g p = ∫ y in p.1..p.2, f (p.1, y)) :
    (∫ u in 0..s, ∫ v in u..d, g (u, v) ^ 2 / r (u, v)) ≤
      d / c * ∫ u in 0..s, ∫ v in u..d, f (u, v) ^ 2 := by
  obtain ⟨K, hK⟩ := hbound
  have hgc := continuousOn_sq_div_radius hc hg hr hlower hzero hK
  have hfc := hf.pow 2
  have hrowc : ContinuousOn (fun u => ∫ v in u..d, f (u, v) ^ 2) (Icc 0 s) := by
    exact (continuousOn_outgoingIntegral hfc).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hu.1, hu.2.trans hs.2, le_rfl⟩)
  have hmono : (∫ u in 0..s, ∫ v in u..d, g (u, v) ^ 2 / r (u, v)) ≤
      ∫ u in 0..s, d / c * ∫ v in u..d, f (u, v) ^ 2 := by
    apply intervalIntegral.integral_mono_on hs.1 (past_inner_integrable hs.1 hs.2 hgc)
      ((continuousOn_const.mul hrowc).intervalIntegrable_of_Icc hs.1)
    intro u hu
    have hud := hu.2.trans hs.2
    have hm : MapsTo (fun v => (u, v)) (Icc u d) (CentreExt.centreTriangle 0 d) :=
      fun v hv => ⟨hu.1, hv.1, hv.2⟩
    have hfs := hf.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have hgs := hgc.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have hrow0 : 0 ≤ ∫ v in u..d, f (u, v) ^ 2 :=
      intervalIntegral.integral_nonneg hud (fun _ _ => sq_nonneg _)
    have hb : (∫ v in u..d, g (u, v) ^ 2 / r (u, v)) ≤
        ∫ _v in u..d, c⁻¹ * ∫ y in u..d, f (u, y) ^ 2 := by
      apply intervalIntegral.integral_mono_on hud (hgs.intervalIntegrable_of_Icc hud) intervalIntegrable_const
      intro v hv
      change g (u, v) ^ 2 / r (u, v) ≤ _
      rw [heq (u, v) (hm hv)]
      have hfuv := hfs.mono (Icc_subset_Icc le_rfl hv.2)
      have hb := outgoing_primitive_sq_div_le hv.1 hc (hlower (u, v) (hm hv)) hfuv
      have hi : (∫ y in u..v, f (u, y) ^ 2) ≤ ∫ y in u..d, f (u, y) ^ 2 := by
        exact intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
          (Eventually.of_forall fun _ => sq_nonneg _) ((hfs.pow 2).intervalIntegrable_of_Icc hud)
      exact hb.trans (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hc.le))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hb
    have hh := mul_le_mul_of_nonneg_right (show d - u ≤ d by linarith [hu.1])
      (mul_nonneg (inv_nonneg.mpr hc.le) hrow0)
    change (∫ v in u..d, g (u, v) ^ 2 / r (u, v)) ≤ d / c * (∫ v in u..d, f (u, v) ^ 2)
    exact hb.trans (by simpa only [div_eq_mul_inv, mul_assoc] using hh)
  simpa only [intervalIntegral.integral_const_mul] using hmono

end CriticalCollapse.Gt18Fix.Analysis
