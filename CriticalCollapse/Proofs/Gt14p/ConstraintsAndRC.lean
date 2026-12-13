module

public import CriticalCollapse.Section2.CenterTriangle
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Model.HawkingMass

@[expose] public section

namespace CriticalCollapse
namespace GT14p

open Set DoubleNull

export CriticalCollapse (centerTriangle)

/-- A wave system on the closed centre triangle has both propagated constraint derivatives zero.
This is the GT-14 Step 1 propagation input, discharged by GT-03
; closure of the interior is supplied by GT03/Triangle. -/
theorem gt14p_constraintDerivativesOnCentreTriangle {a b Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (htri : a < b)
    (h : GT03.IsDoubleNullWaveSystem Λ (centerTriangle a b) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ centerTriangle a b) :
    partialU (centerTriangle a b) (GT03.constraintV (centerTriangle a b) Ω2 r φ) p = 0 ∧
      partialV (centerTriangle a b) (GT03.constraintU (centerTriangle a b) Ω2 r φ) p = 0 := by
  have hpi : p ∈ closure (interior (centerTriangle a b)) := by
    change p ∈ closure (interior
      {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b})
    simpa using GT03.mem_closure_interior_centreTriangle htri isOpen_univ
      ⟨mem_univ p, hp⟩
  exact GT03.gt03_constraintPropagation h hp hpi

/-- On the centre, the Hawking-mass expression is zero when the centre gauge has
`r=0`, `Ω²=1`, `∂u r=-1/2`, and `∂v r=1/2` (GT-14 Step 1,;
paper Hawking mass display L.773-L775). -/
theorem gt14p_hawkingMass_zero_at_centre {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hr : r p = 0) (hΩ : Ω2 p = 1)
    (hu : partialU D r p = -(1 / 2 : ℝ))
    (hv : partialV D r p = 1 / 2) :
    hawkingMass Λ D Ω2 r p = 0 := by
  simp [hawkingMass, hr, hΩ, hu, hv]
  norm_num

end GT14p
end CriticalCollapse
