module

public import CriticalCollapse.Proofs.Gt18U.Closure

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set MeasureTheory DoubleNull Gt18p Gt18Fix.Analysis

/-- GENERAL-THEORY L.1250–1253: the final common coefficient, depending
only on the explicit C² bound K and the fixed centre slope c₀. -/
noncomputable def uniformConstant (K c₀ : ℝ) : ℝ :=
  closureConstant K (c₀ / 4) (c₀ ^ 2 / 2)

/-- GENERAL-THEORY L.1214, L.1246, L.1253: the final uniform local cutoff.
Each minimum corresponds to a derived radius, lapse, geometry or energy bound. -/
noncomputable def uniformWidth (K c₀ : ℝ) : ℝ :=
  min (radiusWidth K c₀) (min (lapseWidth K c₀)
    (min 1 (min (geometryWidth K (c₀ / 4) (c₀ ^ 2 / 2))
      (1 / (8 * uniformConstant K c₀)))))

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1253):
positivity of the explicit coefficient. -/
theorem uniformConstant_pos {K c₀ : ℝ} (hK : 0 < K) (hc : 0 < c₀) :
    0 < uniformConstant K c₀ := by
  have hc' : 0 < c₀ / 4 := by positivity
  have hm : 0 < c₀ ^ 2 / 2 := by positivity
  have hF := lapseEnergyConstant_nonneg (K := K) (m := c₀ ^ 2 / 2) hc'
  dsimp [uniformConstant, closureConstant, sourceL2Constant, preSourceConstant,
    forcingConstant, sourceConstant]
  positivity

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1214,
L.1246, L.1253): the explicit common width is positive and satisfies every
required numerical absorption condition before any solution is fixed. -/
theorem uniformWidth_bounds {K c₀ : ℝ} (hK : 0 < K) (hc : 0 < c₀) :
    0 < uniformWidth K c₀ ∧ uniformWidth K c₀ ≤ radiusWidth K c₀ ∧
    uniformWidth K c₀ ≤ lapseWidth K c₀ ∧ uniformWidth K c₀ ≤ 1 ∧
    uniformWidth K c₀ ≤ geometryWidth K (c₀ / 4) (c₀ ^ 2 / 2) ∧
    uniformConstant K c₀ * uniformWidth K c₀ ≤ 1 / 8 := by
  have hC := uniformConstant_pos hK hc
  have hG := (geometryWidth_bounds hK.le (by positivity : 0 < c₀ / 4)
    (by positivity : 0 < c₀ ^ 2 / 2)).1
  have hL : 0 < lapseWidth K c₀ := by unfold lapseWidth; positivity
  have hw : 0 < uniformWidth K c₀ := lt_min (radiusWidth_pos hK hc)
    (lt_min hL (lt_min (by norm_num) (lt_min hG (by positivity))))
  have hr : uniformWidth K c₀ ≤ radiusWidth K c₀ := min_le_left _ _
  have hl : uniformWidth K c₀ ≤ lapseWidth K c₀ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h1 : uniformWidth K c₀ ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg : uniformWidth K c₀ ≤ geometryWidth K (c₀ / 4) (c₀ ^ 2 / 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have he : uniformWidth K c₀ ≤ 1 / (8 * uniformConstant K c₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have heq : uniformConstant K c₀ * (1 / (8 * uniformConstant K c₀)) = 1 / 8 := by field_simp
  exact ⟨hw, hr, hl, h1, hg, (mul_le_mul_of_nonneg_left he hC.le).trans_eq heq⟩

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1247–1253,
 L.45–75): for every K,c₀>0 choose δ₁,C>0 before d and both
solutions. The source-L², energy-closure and field conclusions hold on every
0<a≤min(d,δ₁), using the original domain's frozen within-domain derivatives.
The C² bounds are the explicit sup bounds in BoundedComparison. -/
theorem gt18p_sourceL2GronwallClosure (K : ℝ) (hK : 0 < K) (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ δ₁ > 0, ∃ C > 0, δ₁ ≤ 1 ∧ C * δ₁ ≤ 1 / 2 ∧
      ∀ (Λ d : ℝ), 0 < d → ∀ (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ),
      BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ →
      ∀ a, 0 < a → a ≤ min d δ₁ → ClosureOn d a C Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  obtain ⟨hw, hr, hl, h1, hg, hsmall⟩ := uniformWidth_bounds hK hc
  refine ⟨uniformWidth K c₀, hw, uniformConstant K c₀, uniformConstant_pos hK hc,
    h1, by linarith only [hsmall], ?_⟩
  intro Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ H a ha hamin
  have had := hamin.trans (min_le_left _ _)
  have haw := hamin.trans (min_le_right _ _)
  have B := gt18p_uniform_controlled hK hc ha had (haw.trans hr) (haw.trans hl) H
  have hCa : uniformConstant K c₀ * a ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left haw (uniformConstant_pos hK hc).le).trans hsmall
  have hclose := controlled_closure ha (haw.trans h1) hK.le
    (by positivity : 0 < c₀ / 4) (by positivity : 0 < c₀ ^ 2 / 2)
    (haw.trans hg) hCa B
  unfold ClosureOn at hclose ⊢
  obtain ⟨henergies, hfields⟩ := hclose
  constructor
  · intro s hs
    obtain ⟨hB, hS, hE, hY⟩ := Gt18Fix.gt18p_ambient_quantities ha had ha le_rfl hs H.source
    have hEI : (∫ t in 0..s, fluxMax (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) t a) =
        ∫ t in 0..s, fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) t a := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      exact (Gt18Fix.gt18p_ambient_quantities ha had ha le_rfl ⟨ht.1, ht.2.trans hs.2⟩ H.source).2.2.1
    simpa only [hB, hS, hE, hY, hEI, uniformConstant] using henergies s hs
  · intro p hp
    have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d :=
      fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans had⟩
    have hψ : ContDiffOn ℝ 2 (delta φ₁ φ₂) (CentreExt.centreTriangle 0 d) :=
      H.source.left.2.2.2.2.1.sub H.source.right.2.2.2.2.1
    have hdif := hψ.differentiableOn (by norm_num) p (hsub hp)
    have eU := Model2.partialU_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp hdif
    have eV := Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp hdif
    simpa only [eU, eV] using hfields p hp

/-- Graph node GT-18p (GENERAL-THEORY L.1210–1219, L.45–75):
the cutoff is chosen solely from K,c₀ before every domain and solution pair.
The two radius, lapse and scalar fields coincide on each allowed closed triangle. -/
theorem gt18p_localUniqueness (K : ℝ) (hK : 0 < K) (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ δ₁ > 0, ∀ (Λ d : ℝ), 0 < d → ∀ (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ),
      BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ →
      ∀ a, 0 < a → a ≤ min d δ₁ →
      EqOn r₁ r₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn Ω₁ Ω₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn φ₁ φ₂ (CentreExt.centreTriangle 0 a) := by
  obtain ⟨δ₁, hδ, C, -, -, -, hclose⟩ := gt18p_sourceL2GronwallClosure K hK c₀ hc
  refine ⟨δ₁, hδ, ?_⟩
  intro Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ H a ha hamin
  have hpzero := (hclose Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ H a ha hamin).2
  refine ⟨fun p hp => sub_eq_zero.1 (hpzero p hp).2.2.2.1, ?_,
    fun p hp => sub_eq_zero.1 (hpzero p hp).2.2.1⟩
  intro p hp
  have hpD : p ∈ CentreExt.centreTriangle 0 d :=
    ⟨hp.1, hp.2.1, hp.2.2.trans (hamin.trans (min_le_left _ _))⟩
  exact Real.log_injOn_pos (H.source.left.2.2.2.2.2.1 p hpD)
    (H.source.right.2.2.2.2.2.1 p hpD) (sub_eq_zero.1 (hpzero p hp).2.2.2.2)

end CriticalCollapse.Gt18U
