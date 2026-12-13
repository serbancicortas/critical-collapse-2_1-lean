module

public import CriticalCollapse.Proofs.GtMisc.Uniqueness

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc

/-- Graph node GT-19: any two developments
of the same characteristic data agree on their common domain. -/
theorem gt19_sameData {k₁ k₂ : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂) :
    EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) (D₁ ∩ D₂) := by
  intro p hp
  exact (gt19_continuationSup h₁ h₂ hp).2
    ⟨h₁.2.1 hp.1, le_rfl, le_rfl⟩

/-- Graph node GT-19: restriction of a development
to a smaller initial cone, changing the datum only outside that cone. -/
theorem gt19_restrict {k : ℕ} {Λ rIn R : ℝ} {f g : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn f D Ω r φ) (hR : 0 < R) (hle : R ≤ rIn)
    (hfg : EqOn f g (Icc 0 R)) :
    IsDevelopment k Λ R g (D ∩ domainOfDependence R) Ω r φ := by
  have hT : domainOfDependence R ⊆ domainOfDependence rIn := by
    intro p hp
    exact ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
  obtain ⟨U,hU,hDU⟩ := h.2.2.1
  have hEq : D ∩ domainOfDependence R = U ∩ domainOfDependence R := by
    rw [hDU, inter_assoc, inter_eq_right.mpr hT]
  have hQ : UniqueDiffOn ℝ (D ∩ domainOfDependence R) := by
    rw [hEq, inter_comm]
    exact (CentreExt.uniqueDiffOn_centreTriangle (show 0 < 2*R by positivity)).inter hU
  have hs := h.2.2.2.2.2.1
  refine ⟨hR,inter_subset_right,⟨U,hU,hEq⟩,?_,?_,
    Model2.isDoubleNullSolution_mono hs inter_subset_left hQ,?_,?_,?_⟩
  · intro p hp q hq hu hv
    exact ⟨h.2.2.2.1 p hp.1 q (hT hq) hu hv,hq⟩
  · intro p hp
    exact ⟨h.2.2.2.2.1 ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩,
      by exact ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩⟩
  · intro p hp
    exact h.2.2.2.2.2.2.1 p hp.1
  · intro p hp hc
    have hd := hs.2.2.2.1.differentiableOn (by norm_num) p hp.1
    have hu := Model2.partialU_subset inter_subset_left hQ hp hd
    have hv := Model2.partialV_subset inter_subset_left hQ hp hd
    simpa only [hawkingMass,hu,hv] using h.2.2.2.2.2.2.2.1 p hp.1 hc
  · intro p hp
    obtain ⟨hr,hφ⟩ := h.2.2.2.2.2.2.2.2 p ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
    exact ⟨hr,hφ.trans (hfg ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩)⟩

/-- Graph node GT-19: data agreeing through
radius R force agreement where v≤2R, even for different outer cone lengths. -/
theorem gt19_domainOfDependence {k₁ k₂ : ℕ} {Λ a b R : ℝ} {f g : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ a f D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ b g D₂ Ω₂ r₂ φ₂)
    (hfg : EqOn f g (Icc 0 R)) :
    EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂)
      (D₁ ∩ D₂ ∩ {p | p.2 ≤ 2*R}) := by
  intro p hp
  have hcut : p.2 ≤ 2*R := hp.2
  have hp₁ := h₁.2.1 hp.1.1
  have hp₂ := h₂.2.1 hp.1.2
  by_cases hpos : 0 < min a (min b R)
  · have he : EqOn f g (Icc 0 (min a (min b R))) :=
      hfg.mono (Icc_subset_Icc_right ((min_le_right a _).trans (min_le_right b R)))
    have H₁ := gt19_restrict h₁ hpos (min_le_left a _) he
    have H₂ := gt19_restrict h₂ hpos ((min_le_right a _).trans (min_le_left b R))
      (fun _ _ => rfl)
    have hpT : p ∈ domainOfDependence (min a (min b R)) := by
      refine ⟨hp₁.1,hp₁.2.1,?_⟩
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      exact le_min hp₁.2.2 (le_min hp₂.2.2 hp.2)
    exact gt19_sameData H₁ H₂ ⟨⟨hp.1.1,hpT⟩,⟨hp.1.2,hpT⟩⟩
  · have hR : R ≤ 0 := by simpa [lt_min_iff,h₁.1,h₂.1] using hpos
    have hv : p.2 = 0 := by linarith [hp₁.1,hp₁.2.1,hcut]
    have hu : p.1 = 0 := by linarith [hp₁.1,hp₁.2.1]
    have hR0 : R = 0 := by linarith [hcut,hv]
    have hep : p = (0,0) := Prod.ext hu hv
    subst p
    have hΩ₁ := Gt06b.gt06_coneOmegaFormula h₁ (v := 0) ⟨le_rfl,by linarith [h₁.1]⟩
    have hΩ₂ := Gt06b.gt06_coneOmegaFormula h₂ (v := 0) ⟨le_rfl,by linarith [h₂.1]⟩
    have hd₁ := Gt06b.gt06_coneRadiusAndScalar h₁ (p := (0,0)) ⟨rfl,le_rfl,by linarith [h₁.1]⟩
    have hd₂ := Gt06b.gt06_coneRadiusAndScalar h₂ (p := (0,0)) ⟨rfl,le_rfl,by linarith [h₂.1]⟩
    have hf0 : f 0 = g 0 := hfg (by simp [hR0])
    simp only [fieldTuple, hΩ₁, hΩ₂, hd₁.1, hd₂.1, hd₁.2, hd₂.2,
      zero_div, intervalIntegral.integral_same, Real.exp_zero, hf0]

/-- Graph node GT-19: global uniqueness and
its domain-of-dependence form, in the source clause order. -/
theorem gt19 {k₁ k₂ : ℕ} {Λ rIn : ℝ} {f : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn f D₁ Ω₁ r₁ φ₁) :
    (IsDevelopment k₂ Λ rIn f D₂ Ω₂ r₂ φ₂ →
      EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) (D₁ ∩ D₂)) ∧
    (∀ (g : ℝ → ℝ) (R : ℝ), IsDevelopment k₂ Λ rIn g D₂ Ω₂ r₂ φ₂ →
      EqOn f g (Icc 0 R) → EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂)
        (D₁ ∩ D₂ ∩ {p | p.2 ≤ 2*R})) :=
  ⟨gt19_sameData h₁,fun _ _ h₂ hfg => gt19_domainOfDependence h₁ h₂ hfg⟩

end CriticalCollapse.GtCore148
