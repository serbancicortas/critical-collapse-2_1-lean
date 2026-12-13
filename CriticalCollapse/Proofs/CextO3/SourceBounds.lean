module

public import CriticalCollapse.Proofs.CextO2.LocalGauge

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO CextO2 BdBondi

/-- Graph node GT-CT-CEXT-O / CTX-PERS#step0, the `(K)` bounds
on the actual punctured triangle supply the lower-region carrier used
by the persistence recurrence. No geometric
constant is assumed separately. -/
theorem cextO_sourceLowerBounds {Λ R K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D)
    (hK : ∀ p ∈ puncturedTriangle R,
      |partialU D φ p|+|partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) :
    LowerBounds K (lowerRegion (2*R) D) D Ω r φ := by
  apply lowerBounds_of_source
  intro p hp
  apply hK p
  exact ⟨hdev.2.1 hp.2.2.2,fun he => ho (he ▸ hp.2.2.2)⟩

/-- Graph node GT-CT-CEXT-O / CTX-PERS#step0, the source `(K)`
inequalities imply `K ≥ 1`, so every fixed-step coefficient is chosen
from a positive geometric bound. -/
theorem cextO_sourceOneLeK {Λ R K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D)
    (hK : ∀ p ∈ puncturedTriangle R,
      |partialU D φ p|+|partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) : 1 ≤ K := by
  exact ctxPersStep0_one_le_K hdev (by linarith [hdev.1])
    (cextO_sourceLowerBounds hdev ho hK)

end CriticalCollapse.CextO3
