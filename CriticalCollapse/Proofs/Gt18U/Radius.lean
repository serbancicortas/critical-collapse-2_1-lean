module

public import CriticalCollapse.Proofs.Gt18U.Bounds

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p (GENERAL-THEORY L.1233–1234): a bounded outgoing
within-domain derivative controls the difference from the diagonal. -/
theorem outgoing_difference_bound {d K : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (CentreExt.centreTriangle 0 d))
    (hD : UniqueDiffOn ℝ (CentreExt.centreTriangle 0 d))
    (hb : ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialV (CentreExt.centreTriangle 0 d) f p| ≤ K)
    {p : ℝ × ℝ} (hp : p ∈ CentreExt.centreTriangle 0 d) :
    |f p - f (p.1, p.1)| ≤ K * (p.2 - p.1) := by
  have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2)
      (CentreExt.centreTriangle 0 d) :=
    fun y hy => ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩
  have hi := integral_partialV hp.2.1 hD hf hm
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := p.1) (b := p.2) (C := K)
    (f := fun y => partialV (CentreExt.centreTriangle 0 d) f (p.1, y)) (by
      intro y hy
      rw [uIoc_of_le hp.2.1] at hy
      simpa only [Real.norm_eq_abs] using hb (p.1, y) (hm ⟨hy.1.le, hy.2⟩))
  rw [hi] at hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.1)] using hn

/-- GENERAL-THEORY L.1214: an explicit width, depending only on K and c₀,
on which the C² bound preserves half of the positive centre slope. -/
noncomputable def radiusWidth (K c₀ : ℝ) : ℝ := c₀ / (4 * K)

/-- Graph node GT-18p (GENERAL-THEORY L.1214): positivity of the explicit
uniform radius width. -/
theorem radiusWidth_pos {K c₀ : ℝ} (hK : 0 < K) (hc : 0 < c₀) :
    0 < radiusWidth K c₀ := by unfold radiusWidth; positivity

/-- Graph node GT-18p (GENERAL-THEORY L.1214): the explicit second-derivative
bound and the centre identity imply an outgoing slope bound on every triangle
of width at most c₀/(4K). No strict radius positivity is assumed. -/
theorem gt18p_uniform_outgoing_slope {Λ d K c₀ a : ℝ}
    (hK : 0 < K) (hc : 0 < c₀) (had : a ≤ d) (haw : a ≤ radiusWidth K c₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hrc : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hb : C2Bound (CentreExt.centreTriangle 0 d) K r)
    (hρ : ∀ t ∈ Icc 0 d,
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r (t, t)) :
    ∀ p ∈ CentreExt.centreTriangle 0 a,
      c₀ / 4 ≤ partialV (CentreExt.centreTriangle 0 d) r p := by
  intro p hp
  let D := CentreExt.centreTriangle 0 d
  have hpD : p ∈ D := ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have ht : p.1 ∈ Icc 0 d := ⟨hp.1, hp.2.1.trans (hp.2.2.trans had)⟩
  have hf : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (n := 1) (h.2.2.2.1.of_le (by norm_num)) h.2.1
  have he := (BPIds2.gt04_centre_firstOrder hrc ⟨ht.1, le_rfl, ht.2⟩).1
  have hρt := hρ p.1 ht
  change c₀ ≤ partialV D r (p.1, p.1) - partialU D r (p.1, p.1) at hρt
  rw [he] at hρt
  have hdif := outgoing_difference_bound hf h.2.1 hb.dvv hpD
  have hsmall : K * (p.2 - p.1) ≤ c₀ / 4 := by
    have hgap : p.2 - p.1 ≤ a := by linarith only [hp.1, hp.2.2]
    have hi := mul_le_mul_of_nonneg_left (hgap.trans haw) hK.le
    have heq : K * radiusWidth K c₀ = c₀ / 4 := by unfold radiusWidth; field_simp
    exact hi.trans_eq heq
  have hlo := (abs_le.mp hdif).1
  linarith only [hρt, hsmall, hlo]

/-- Graph node GT-18p (GENERAL-THEORY L.1214): the uniform lower radius
bound r ≥ (c₀/4)(v-u), obtained by integrating the derived slope from Γ. -/
theorem gt18p_uniform_radius_lower {Λ d K c₀ a : ℝ}
    (hK : 0 < K) (hc : 0 < c₀) (had : a ≤ d) (haw : a ≤ radiusWidth K c₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hrc : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hb : C2Bound (CentreExt.centreTriangle 0 d) K r)
    (hρ : ∀ t ∈ Icc 0 d,
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r (t, t)) :
    ∀ p ∈ CentreExt.centreTriangle 0 a, (c₀ / 4) * (p.2 - p.1) ≤ r p := by
  have hv := gt18p_uniform_outgoing_slope hK hc had haw h hrc hb hρ
  intro p hp
  let D := CentreExt.centreTriangle 0 d
  have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2) D :=
    fun y hy => ⟨hp.1, hy.1, hy.2.trans (hp.2.2.trans had)⟩
  have hrv := (contDiffOn_partialV (n := 1)
    (h.2.2.2.1.of_le (by norm_num)) h.2.1).continuousOn
  have hi := integral_partialV hp.2.1 h.2.1 (h.2.2.2.1.of_le (by norm_num)) hm
  have hm' := intervalIntegral.integral_mono_on hp.2.1
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c₀ / 4) volume p.1 p.2)
    ((hrv.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hp.2.1)
    (fun y hy => hv (p.1, y) ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩)
  dsimp only [Function.comp_def, id_eq] at hm'
  rw [intervalIntegral.integral_const, smul_eq_mul, hi,
    hrc.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.1.trans (hp.2.2.trans had)⟩, sub_zero] at hm'
  nlinarith only [hm']

/-- Graph node GT-18p (GENERAL-THEORY L.1210–1214): on the explicit uniform
width the original source data give the landed analytic comparison carrier;
strict radius positivity is a conclusion. -/
theorem gt18p_uniform_comparison {Λ d K c₀ a : ℝ}
    (hK : 0 < K) (hc : 0 < c₀) (ha : 0 < a) (had : a ≤ d)
    (haw : a ≤ radiusWidth K c₀)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    CentreComparison Λ a Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ ∧
      (∀ p ∈ CentreExt.centreTriangle 0 a, (c₀ / 4) * (p.2 - p.1) ≤ r₁ p) ∧
      (∀ p ∈ CentreExt.centreTriangle 0 a, (c₀ / 4) * (p.2 - p.1) ≤ r₂ p) := by
  have hl := gt18p_uniform_radius_lower hK hc had haw H.source.left
    H.source.regular_left H.radius_left (fun t ht => (H.radial_at_centre ht).1)
  have hr := gt18p_uniform_radius_lower hK hc had haw H.source.right
    H.source.regular_right H.radius_right (fun t ht => (H.radial_at_centre ht).2)
  have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  refine ⟨⟨Model2.isDoubleNullSolution_mono H.source.left hsub
      (CentreExt.uniqueDiffOn_centreTriangle ha),
    Model2.isDoubleNullSolution_mono H.source.right hsub
      (CentreExt.uniqueDiffOn_centreTriangle ha),
    Gt18Fix.gt18p_regularCentre_restrict ha had H.source.left H.source.regular_left,
    Gt18Fix.gt18p_regularCentre_restrict ha had H.source.right H.source.regular_right,
    ?_, ?_,
    (fun t ht => H.source.same_radius t ⟨ht.1, ht.2.trans had⟩),
    (fun t ht => H.source.same_logLapse t ⟨ht.1, ht.2.trans had⟩),
    (fun t ht => H.source.same_scalar t ⟨ht.1, ht.2.trans had⟩)⟩, hl, hr⟩
  · intro p hp hgap
    exact (mul_pos (by positivity : 0 < c₀ / 4) (sub_pos.mpr hgap)).trans_le (hl p hp)
  · intro p hp hgap
    exact (mul_pos (by positivity : 0 < c₀ / 4) (sub_pos.mpr hgap)).trans_le (hr p hp)

end CriticalCollapse.Gt18U
