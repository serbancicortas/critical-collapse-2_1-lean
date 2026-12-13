module

public import CriticalCollapse.Proofs.Gt14p2.Transport
public import CriticalCollapse.Proofs.Gt14p2.Positivity

@[expose] public section

namespace CriticalCollapse.GT14p2

open Set CentreExt

/-- Graph node GT-14p#constraints-and-rc:
the three wave equations and the prescribed centre data imply both constraints on the whole
closed triangle, zero Hawking mass on Γ, and positive radius off Γ whenever `δ²M < 3`,
where `M` bounds the third null-coordinate derivatives of `r`.
No centre normalization or smoothness of `F` is assumed beyond the stated data. -/
theorem gt14p_constraintsAndRC {t₀ δ Λ : ℝ} (hδ : 0 < δ)
    {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle t₀ (t₀+δ)) Ω2 r φ)
    (hdata : ∀ t ∈ Icc t₀ (t₀+δ),
      r (t,t) = 0 ∧
      partialV (centreTriangle t₀ (t₀+δ)) r (t,t) -
        partialU (centreTriangle t₀ (t₀+δ)) r (t,t) = 1 ∧
      Real.log (Ω2 (t,t)) = 0 ∧
      partialV (centreTriangle t₀ (t₀+δ)) (fun q => Real.log (Ω2 q)) (t,t) -
        partialU (centreTriangle t₀ (t₀+δ)) (fun q => Real.log (Ω2 q)) (t,t) = 0 ∧
      φ (t,t) = F t ∧
      partialV (centreTriangle t₀ (t₀+δ)) φ (t,t) -
        partialU (centreTriangle t₀ (t₀+δ)) φ (t,t) = 0) :
    (∀ p ∈ centreTriangle t₀ (t₀+δ),
      GT03.constraintU (centreTriangle t₀ (t₀+δ)) Ω2 r φ p = 0 ∧
      GT03.constraintV (centreTriangle t₀ (t₀+δ)) Ω2 r φ p = 0) ∧
    (∀ t ∈ Icc t₀ (t₀+δ), hawkingMass Λ (centreTriangle t₀ (t₀+δ)) Ω2 r (t,t) = 0) ∧
    (∀ M : ℝ, (∀ p ∈ centreTriangle t₀ (t₀+δ), ∀ d : Fin 3 → Fin 2,
      |iteratedFDerivWithin ℝ 3 r (centreTriangle t₀ (t₀+δ)) p
        (fun i => if d i = 0 then (1,0) else (0,1))| ≤ M) →
      δ^2*M < 3 → ∀ p ∈ centreTriangle t₀ (t₀+δ), p.1 < p.2 → 0 < r p) := by
  have hd : CentreData t₀ (t₀+δ) Ω2 r φ F := hdata
  have hab : t₀ < t₀+δ := by linarith
  obtain ⟨hc, hm⟩ := gt14p_constraintsAndMass hab h hd
  exact ⟨hc, hm, fun M hM hs p hp hsep => gt14p_radius_pos hδ h hd hM hs hp hsep⟩

end CriticalCollapse.GT14p2
