module

public import CriticalCollapse.Proofs.Gt18p.Restriction

@[expose] public section

namespace CriticalCollapse.Gt18Fix

open Set DoubleNull Gt18p

/--: the source comparison data. The last field
is precisely a positive common lower bound for the radial radius derivatives on
an open neighbourhood of the centre in the supplied triangle. Strict radius
positivity away from the centre is derived locally, and is not a field. -/
structure SourceComparison (Λ d : ℝ) (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ) : Prop where
  left : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁
  right : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂
  regular_left : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁
  regular_right : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂
  same_radius : ∀ t ∈ Icc 0 d, r₁ (0, t) = r₂ (0, t)
  same_logLapse : ∀ t ∈ Icc 0 d, Real.log (Ω₁ (0, t)) = Real.log (Ω₂ (0, t))
  same_scalar : ∀ t ∈ Icc 0 d, φ₁ (0, t) = φ₂ (0, t)
  radial_positive_near_centre : ∃ c₀ > 0, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    (∀ t, (t, t) ∈ CentreExt.centreTriangle 0 d → (t, t) ∈ U) ∧
    ∀ p ∈ CentreExt.centreTriangle 0 d ∩ U,
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₁ p ∧
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₂ p

/-- Graph node GT-18p (audit implementation fix):
a positive radial derivative at the initial centre, together with the source
centre identity and C² regularity, yields a positive radius lower bound on a
smaller triangle. All derivatives here are within the original domain. -/
theorem gt18p_localRadiusLower {Λ d c₀ : ℝ} (hd : 0 < d) (hc₀ : 0 < c₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hRC : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hρ : c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r (0, 0)) :
    ∃ w > 0, w ≤ d ∧ ∀ p ∈ CentreExt.centreTriangle 0 w,
      (c₀ / 4) * (p.2 - p.1) ≤ r p := by
  let D := CentreExt.centreTriangle 0 d
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ D := ⟨le_rfl, le_rfl, hd.le⟩
  have hfirst := BPIds2.gt04_centre_firstOrder hRC h0
  have hv0 : c₀ / 4 < partialV D r (0, 0) := by
    change c₀ ≤ partialV D r (0, 0) - partialU D r (0, 0) at hρ
    rw [hfirst.1] at hρ
    linarith only [hρ, hc₀]
  have hrv := (contDiffOn_partialV (n := 1)
    (h.2.2.2.1.of_le (by norm_num)) h.2.1).continuousOn
  have hev : ∀ᶠ p in nhdsWithin (0, 0) D, c₀ / 4 < partialV D r p :=
    (hrv (0, 0) h0).eventually_const_lt hv0
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let w := min d (ε / 2)
  have hw : 0 < w := lt_min hd (by positivity)
  have hwd : w ≤ d := min_le_left _ _
  have hwε : w < ε := (min_le_right _ _).trans_lt (by linarith)
  have hsub : CentreExt.centreTriangle 0 w ⊆ D := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans hwd⟩
  have hv : ∀ p ∈ CentreExt.centreTriangle 0 w, c₀ / 4 ≤ partialV D r p := by
    intro p hp
    apply le_of_lt
    apply hεv
    refine ⟨?_, hsub hp⟩
    change dist p (0, 0) < ε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hp.1, abs_of_nonneg (hp.1.trans hp.2.1)]
    exact max_lt (hp.2.1.trans hp.2.2 |>.trans_lt hwε) (hp.2.2.trans_lt hwε)
  refine ⟨w, hw, hwd, ?_⟩
  intro p hp
  have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2) D := by
    intro y hy
    exact hsub ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩
  have hi := integral_partialV hp.2.1 h.2.1
    (h.2.2.2.1.of_le (by norm_num)) hm
  have hmono := intervalIntegral.integral_mono_on hp.2.1
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c₀ / 4) MeasureTheory.volume p.1 p.2)
    ((hrv.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hp.2.1)
    (fun y hy => hv (p.1, y) ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩)
  dsimp only [Function.comp_def, id_eq] at hmono
  rw [intervalIntegral.integral_const, smul_eq_mul, hi,
    hRC.radiusZero p.1 (hsub ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩), sub_zero] at hmono
  nlinarith only [hmono]


/-- Graph node GT-18p: restriction of the source
regular-centre carrier uses the frozen subset derivative identities, including
zero Hawking mass at the new boundary. -/
theorem gt18p_regularCentre_restrict {Λ a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hr : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ) :
    BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 a) Ω r φ := by
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 a
  have hsub : Q ⊆ D := by intro p hp; exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hQu := CentreExt.uniqueDiffOn_centreTriangle ha
  have hsol := Model2.isDoubleNullSolution_mono h hsub hQu
  have hseg : BPIds2.HasCentreSegments Q := by
    simpa only [univ_inter] using BPIds2.gt04_segments_inter_centreTriangle ha (U := univ) isOpen_univ
  refine ⟨hQu, hsol.2.2.2.1.of_le (by norm_num), hsol.2.2.1.of_le (by norm_num),
    hsol.2.2.2.2.1.of_le (by norm_num), hsol.2.2.2.2.2.1,
    (fun _ hp => hp.2.1), (fun p hp => hr.radiusNonneg p (hsub hp)), hseg,
    (fun t ht => hr.radiusZero t (hsub ht)), ?_,
    (fun p hp => (hsol.2.2.2.2.2.2 p hp).1),
    (fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1)⟩
  intro t ht
  have hdif := hr.radiusRegular.differentiableOn (by norm_num) (t, t) (hsub ht)
  have heU := Model2.partialU_subset hsub hQu ht hdif
  have heV := Model2.partialV_subset hsub hQu ht hdif
  dsimp only [D, Q] at heU heV
  simpa only [hawkingMass, heU, heV] using hr.massZero t (hsub ht)

/-- Graph node GT-18p#source-L2-gronwall-closure: the source hypotheses produce a local comparison with strictly
positive radii. This discharges both full-triangle positivity fields of the
landed analytic interface; neither is assumed on the input triangle. -/
theorem gt18p_sourceComparison_local {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ w > 0, w ≤ d ∧ CentreComparison Λ w Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  obtain ⟨c₀, hc₀, U, _hU, hΓU, hρ⟩ := H.radial_positive_near_centre
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ CentreExt.centreTriangle 0 d := ⟨le_rfl, le_rfl, hd.le⟩
  have hρ0 := hρ (0, 0) ⟨h0, hΓU 0 h0⟩
  obtain ⟨w₁, hw₁, hw₁d, hlower₁⟩ := gt18p_localRadiusLower hd hc₀ H.left H.regular_left hρ0.1
  obtain ⟨w₂, hw₂, hw₂d, hlower₂⟩ := gt18p_localRadiusLower hd hc₀ H.right H.regular_right hρ0.2
  let w := min w₁ w₂
  have hw : 0 < w := lt_min hw₁ hw₂
  have hww₁ : w ≤ w₁ := min_le_left _ _
  have hww₂ : w ≤ w₂ := min_le_right _ _
  have hwd : w ≤ d := hww₁.trans hw₁d
  have hsub : CentreExt.centreTriangle 0 w ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans hwd⟩
  have hQu := CentreExt.uniqueDiffOn_centreTriangle hw
  refine ⟨w, hw, hwd, Model2.isDoubleNullSolution_mono H.left hsub hQu,
    Model2.isDoubleNullSolution_mono H.right hsub hQu,
    gt18p_regularCentre_restrict hw hwd H.left H.regular_left,
    gt18p_regularCentre_restrict hw hwd H.right H.regular_right, ?_, ?_,
    (fun t ht => H.same_radius t ⟨ht.1, ht.2.trans hwd⟩),
    (fun t ht => H.same_logLapse t ⟨ht.1, ht.2.trans hwd⟩),
    (fun t ht => H.same_scalar t ⟨ht.1, ht.2.trans hwd⟩)⟩
  · intro p hp hgap
    exact (mul_pos (by positivity : 0 < c₀ / 4) (sub_pos.mpr hgap)).trans_le
      (hlower₁ p ⟨hp.1, hp.2.1, hp.2.2.trans hww₁⟩)
  · intro p hp hgap
    exact (mul_pos (by positivity : 0 < c₀ / 4) (sub_pos.mpr hgap)).trans_le
      (hlower₂ p ⟨hp.1, hp.2.1, hp.2.2.trans hww₂⟩)

end CriticalCollapse.Gt18Fix
