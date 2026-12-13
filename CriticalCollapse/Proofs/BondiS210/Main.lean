module

public import CriticalCollapse.Proofs.BondiS210.Gamma
public import CriticalCollapse.Proofs.BondiS210.Schwarz
public import CriticalCollapse.Proofs.BondiS210.Regularity

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1106–1126): on the
Bondi image of any positive past set off the centre with unique derivatives,
all ten listed fields exist and are continuous, the mixed X derivative equals
the second radial w derivative, and the differentiated gamma-bar equation holds.
Every derivative is within that image; the source clauses are stated directly,
in source order. The differentiability clauses witness existence of the indicated
partials. No pure third u derivative of the scalar field is required. -/
theorem mgW3vBondiForms {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let S := P \ centerLine
    let U := bondiImage D r S
    let φB := bondiPullback D r S φ
    let X := bondiX D r φ S
    let w := bondiW D r φ S
    let Y := bondiY D r φ S
    let γ := bondiGam D Ω2 r S
    let γb := bondiGamBar D r S
    (DifferentiableOn ℝ φB U ∧ ContinuousOn X U ∧
      ∀ p ∈ S, X (chartMap (uB D r) r p) = partialV D φ p / partialV D r p) ∧
    (DifferentiableOn ℝ X U ∧ ContinuousOn (partialV U X) U) ∧
    (DifferentiableOn ℝ (partialV U X) U ∧ ContinuousOn (partialV U (partialV U X)) U) ∧
    ContinuousOn w U ∧
    (DifferentiableOn ℝ w U ∧ ContinuousOn (partialV U w) U) ∧
    (DifferentiableOn ℝ (partialV U w) U ∧ ContinuousOn (partialV U (partialV U w)) U) ∧
    ContinuousOn Y U ∧
    ContinuousOn (partialU U (partialV U X)) U ∧
    ContinuousOn (partialU U (partialV U w)) U ∧
    (DifferentiableOn ℝ γb U ∧ DifferentiableOn ℝ (partialU U γb) U ∧
      DifferentiableOn ℝ (partialV U (partialU U γb)) U ∧
      ContinuousOn (partialV U (partialV U (partialU U γb))) U) ∧
    (∀ q ∈ U, partialU U (partialV U X) q = partialV U (partialV U w) q) ∧
    (∀ q ∈ U, partialV U (partialV U (partialU U γb)) q =
      |Λ| * (partialU U γ q + q.2 * partialU U (fun s => γ s * s.2 * X s ^ 2) q)) := by
  dsimp only
  obtain ⟨hval, hXc, hdrXc, hwc, hYc⟩ := mgW3v_bondiForms_firstOrder hΛ h hSU hP hpast hv
  obtain ⟨hφd, hXd, hwd⟩ := bondiFirst_differentiable hΛ h hSU hP hpast hv
  have hX2 := mgW3v_bondiForms_secondX hΛ h hSU hP hpast hv hf
  have hw2 := mgW3v_bondiForms_secondW hΛ h hSU hP hpast hv hf
  have hγb := mgW3v_bondiForms_gammaBar hΛ h hSU hP hpast hv
  have hγbd := bondiGamBar_differentiable hΛ h hSU hP hpast hv
  have hSD : P \ centerLine ⊆ D := fun q hq => hP hq.1
  have hsD := h.2.2.2.2.2.1
  refine ⟨⟨hφd, hXc, ?_⟩, ⟨hXd, hdrXc⟩, ⟨?_, hX2.2.1⟩, hwc,
    ⟨hwd, mgW3v_bondiForms_drW hΛ h hSU hP hpast hv⟩, ⟨?_, hw2.2.1⟩, hYc,
    hX2.2.2, hw2.2.2, ⟨hγbd.1, hγbd.2, ?_, hγb.2⟩, ?_, ?_⟩
  · intro p hp
    rw [(hval p hp).1,
      Model2.partialV_subset hSD hSU hp (dn_dφ hsD (hSD hp)),
      Model2.partialV_subset hSD hSU hp (dn_dr hsD (hSD hp))]
  · rintro _ ⟨p, hp, rfl⟩
    exact (hX2.1 p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hw2.1 p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hγb.1 p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact mgW3v_bondiForms_schwarz hΛ h hSU hP hpast hv hf p hp
  · rintro _ ⟨p, hp, rfl⟩
    exact (hγb.1 p hp).2

end CriticalCollapse.BondiS210
