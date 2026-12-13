module

public import CriticalCollapse.Proofs.Mgw281.DoubleNull
public import CriticalCollapse.Proofs.Mgw281.BondiY

@[expose] public section

namespace CriticalCollapse.Mgw281

open Set BondiS210

/-- Graph node MG-W3V (MASS-GAP L1043–1048, proof L1050–1126), contract
v2 under: (i) the mixed scalar derivative is C¹ off the centre and
its outgoing derivative exists and is continuous; (ii) the third outgoing
scalar derivative exists, is continuous, and satisfies (T3); (iii) on every
positive past set with unique off-centre derivatives, all six listed Bondi
derivatives exist and are continuous, and the mixed X derivative is the
second radial w derivative. The standing sign is MASS-GAP L17. Classical
regularity and every displayed partial are within the indicated domains. -/
theorem mgW3v {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    (ContDiffOn ℝ 1 (partialU D (partialV D φ)) (D \ centerLine) ∧
      (∀ p ∈ D \ centerLine,
        DifferentiableWithinAt ℝ (partialU D (partialV D φ)) D p) ∧
      ContinuousOn (partialV D (partialU D (partialV D φ))) (D \ centerLine)) ∧
    ((∀ p ∈ D \ centerLine,
        DifferentiableWithinAt ℝ (partialV D (partialV D φ)) D p) ∧
      ContinuousOn (partialV D (partialV D (partialV D φ))) (D \ centerLine) ∧
      (∀ p ∈ D \ centerLine,
        HasDerivWithinAt (fun s => partialV D (partialV D (partialV D φ)) (s, p.2))
          (Ode.mgW3vA D r p * partialV D (partialV D (partialV D φ)) p +
            partialV D (Ode.mgW3vA D r) p * partialV D (partialV D φ) p +
            partialV D (Ode.mgW3vS D r φ) p)
          {s | (s, p.2) ∈ D} p.1)) ∧
    (∀ (P : Set (ℝ × ℝ)), P ⊆ D →
      (∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P) →
      (∀ q ∈ P, 0 < partialV D r q) → UniqueDiffOn ℝ (P \ centerLine) →
      let S := P \ centerLine
      let U := bondiImage D r S
      let φB := bondiPullback D r S φ
      let X := bondiX D r φ S
      let w := bondiW D r φ S
      let Y := bondiY D r φ S
      let γb := bondiGamBar D r S
      (DifferentiableOn ℝ φB U ∧
        DifferentiableOn ℝ (partialV U φB) U ∧
        DifferentiableOn ℝ (partialV U (partialV U φB)) U ∧
        ContinuousOn (partialV U (partialV U (partialV U φB))) U) ∧
      (DifferentiableOn ℝ w U ∧ DifferentiableOn ℝ (partialV U w) U ∧
        ContinuousOn (partialV U (partialV U w)) U) ∧
      (DifferentiableOn ℝ Y U ∧ DifferentiableOn ℝ (partialV U Y) U ∧
        ContinuousOn (partialV U (partialV U Y)) U) ∧
      (DifferentiableOn ℝ (partialV U X) U ∧
        ContinuousOn (partialU U (partialV U X)) U) ∧
      (DifferentiableOn ℝ (partialV U w) U ∧
        ContinuousOn (partialU U (partialV U w)) U) ∧
      (DifferentiableOn ℝ γb U ∧ DifferentiableOn ℝ (partialU U γb) U ∧
        DifferentiableOn ℝ (partialV U (partialU U γb)) U ∧
        ContinuousOn (partialV U (partialV U (partialU U γb))) U) ∧
      (∀ q ∈ U, partialU U (partialV U X) q = partialV U (partialV U w) q)) := by
  obtain ⟨hN, hNd, hNv, hZ, hZv, hT3⟩ := mgW3vDoubleNull h hf
  refine ⟨⟨hN, hNd, hNv⟩, ⟨hZ, hZv, hT3⟩, ?_⟩
  intro P hP hpast hv hSU
  dsimp only
  obtain ⟨hφ, hX, hXr, _, hw, hwr, _, hXu, hwu, hγb, hcomm, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  exact ⟨⟨hφ.1, hX.1, hXr.1, hXr.2⟩, ⟨hw.1, hwr.1, hwr.2⟩,
    mgW3vBondiSecondY hΛ h hf hP hpast hv hSU,
    ⟨hXr.1, hXu⟩, ⟨hwr.1, hwu⟩, hγb, hcomm⟩

end CriticalCollapse.Mgw281
