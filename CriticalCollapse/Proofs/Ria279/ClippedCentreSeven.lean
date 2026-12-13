module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- R63B-3-SRC-CLIPPED L153: the first centre jets on Delta follow
from the frozen centre-data contract on the contained centre triangle.
No field or flux is extended across the clipping seam. -/
theorem r63b3srcClipped_centre7 {D : Set (ℝ × ℝ)} {u v seam Λ c : ℝ}
    (huv : u < v) (hseam : u < seam)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : clippedDelta7 u v seam ⊆ D) :
    let f := fun q => φ q-phi c q
    ∀ t ∈ Icc u (min v seam), r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2) ∧ partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 := by
  apply riaIe_source_centre (lt_min huv hseam) hs hdata hD0
  intro p hp
  exact hsub ⟨hp.1,le_min hp.2.1 ((hp.2.1.trans hp.2.2).trans (min_le_right _ _)),
    hp.2.2.trans (min_le_left _ _)⟩

end CriticalCollapse.Ria279
