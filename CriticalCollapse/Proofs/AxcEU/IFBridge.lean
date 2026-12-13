module

public import CriticalCollapse.Proofs.AxcEU.IFSystem
public import CriticalCollapse.Proofs.AxcGeo2.IFForm

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory Filter

/-- Bundling a source IF field, CTMAIN-ORDER §B.1 L.227-L.232. This uses
exactly the landed boundedness and continuity-off-corner predicate. -/
noncomputable def bundleField {η : ℝ} {f : ℝ × ℝ → ℝ}
    (h : AxcGeo2.IsTransportField η f) : Field η :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : Domain η => f z.1)
    (continuousOn_iff_continuous_domRestrict.mp h.1)
    (Classical.choose h.2)
    (fun z => by simpa only [Real.norm_eq_abs] using Classical.choose_spec h.2 z.1 z.2.1)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
a bundled source field has its prescribed values at every punctured point. -/
theorem bundleField_apply {η : ℝ} {f : ℝ × ℝ → ℝ}
    (h : AxcGeo2.IsTransportField η f) (z : Domain η) : bundleField h z = f z.1 := rfl

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the zero integration representative agrees with the original source off c. -/
theorem representative_bundleField {η : ℝ} {f : ℝ × ℝ → ℝ}
    (h : AxcGeo2.IsTransportField η f) {z : ℝ × ℝ}
    (hz : z ∈ quadrant η) (hn : z ≠ (0, 0)) : representative (bundleField h) z = f z := by
  classical
  unfold representative
  rw [dite_eq_left (show z ∈ quadrant η ∧ z ≠ (0, 0) from ⟨hz, hn⟩)]
  rfl

/-- The genuine source triple of a landed IF-solution, CTMAIN-ORDER
§B.5 L.350, without any regularity assumption beyond its IF predicate. -/
noncomputable def bundleInput {η Λ : ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (h : AxcGeo2.IsIFSolution η Λ r ω φ) : Input η :=
  ⟨bundleField h.radius_source_field, bundleField h.omega_source_field, bundleField h.p_field⟩

/-- The prescribed H-E traces of an existing IF-solution,
CTMAIN-ORDER §B.1 L.222-L.232. Scalar values are treated separately from
their derivatives, since the reduced map does not depend on their common
additive constant. -/
structure HasIFEdges (η : ℝ) (e : Edges) (r ω φ : ℝ × ℝ → ℝ) : Prop where
  r₁ : ∀ x ∈ Icc 0 η, r (x, 0) = e.r₁ x
  r₂ : ∀ y ∈ Icc 0 η, r (0, y) = e.r₂ y
  ω₁ : ∀ x ∈ Icc 0 η, ω (x, 0) = e.ω₁ x
  ω₂ : ∀ y ∈ Icc 0 η, ω (0, y) = e.ω₂ y
  p₁ : ∀ x ∈ Icc 0 η, AxcGeo2.scalarP η φ (x, 0) = e.p₁ x
  q₂ : ∀ y ∈ Icc 0 η, AxcGeo2.scalarQ η φ (0, y) = e.q₂ y

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
changing a source at c leaves every rectangular integral unchanged. -/
theorem rectangleIntegral_congr_off_corner {η : ℝ} {f g : ℝ × ℝ → ℝ}
    (heq : ∀ z ∈ quadrant η, z ≠ (0, 0) → f z = g z)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) : rectangleIntegral f z = rectangleIntegral g z := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with s hs hsI
  rw [uIoc_of_le hz.1.1] at hsI
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.2.1] at ht
  exact heq (s, t) ⟨⟨hsI.1.le, hsI.2.trans hz.1.2⟩, ⟨ht.1, ht.2.trans hz.2.2⟩⟩
    (fun he => hs (congrArg Prod.fst he))

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the I-r equation identifies an existing radius with its reduced reconstruction. -/
theorem bundleInput_radius {η Λ : ℝ} {e : Edges} {r ω φ : ℝ × ℝ → ℝ}
    (_hη : 0 < η) (h : AxcGeo2.IsIFSolution η Λ r ω φ) (he : HasIFEdges η e r ω φ) :
    EqOn r (reconstructedR e (bundleInput h)) (quadrant η) := by
  intro z hz
  rw [h.radius_integral z.1 hz.1 z.2 hz.2, he.r₁ z.1 hz.1, he.r₂ z.2 hz.2]
  unfold reconstructedR
  congr 1
  exact (rectangleIntegral_congr_off_corner
    (fun w hw hn => representative_bundleField h.radius_source_field hw hn) hz).symm

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the I-omega equation identifies an existing metric field with its reconstruction. -/
theorem bundleInput_omega {η Λ : ℝ} {e : Edges} {r ω φ : ℝ × ℝ → ℝ}
    (hη : 0 < η) (h : AxcGeo2.IsIFSolution η Λ r ω φ) (he : HasIFEdges η e r ω φ) :
    EqOn ω (reconstructedOmega e (bundleInput h)) (quadrant η) := by
  intro z hz
  rw [h.omega_integral z.1 hz.1 z.2 hz.2, he.ω₁ z.1 hz.1, he.ω₂ z.2 hz.2,
    he.ω₁ 0 ⟨le_rfl, hη.le⟩]
  unfold reconstructedOmega
  congr 1
  exact (rectangleIntegral_congr_off_corner
    (fun w hw hn => representative_bundleField h.omega_source_field hw hn) hz).symm

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the reconstructed source derivative B equals the frozen derivative of
the existing radius, by within-domain congruence on the full quadrant. -/
theorem bundleInput_B {η ηe a b E₀ Λ : ℝ} {e : Edges} {r ω φ : ℝ × ℝ → ℝ}
    (hE : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (h : AxcGeo2.IsIFSolution η Λ r ω φ) (he : HasIFEdges η e r ω φ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    coefficientB e ηe (bundleInput h) z = radiusB η r z := by
  rw [← reconstructedR_B hE hη hηe (bundleInput h) hz]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (fderivWithin_congr' (bundleInput_radius hη h he).symm hz)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the explicit A coefficient is the frozen second-coordinate derivative
of the existing IF radius; no extra radius differentiability is assumed. -/
theorem bundleInput_A {η ηe a b E₀ Λ : ℝ} {e : Edges} {r ω φ : ℝ × ℝ → ℝ}
    (hE : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (h : AxcGeo2.IsIFSolution η Λ r ω φ) (he : HasIFEdges η e r ω φ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    coefficientA e ηe (bundleInput h) z = radiusA η r z := by
  rw [← reconstructedR_A hE hη hηe (bundleInput h) hz]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (fderivWithin_congr' (bundleInput_radius hη h he).symm hz)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
every landed IF-solution with the prescribed edge data satisfies the
joint source system used by the weighted Banach proof. Both transports
use the frozen derivatives of r, and values at the single corner are
removed only inside the integrals. -/
theorem bundleInput_ifSystem {η ηe a b E₀ Λ : ℝ} {e : Edges} {r ω φ : ℝ × ℝ → ℝ}
    (hE : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (h : AxcGeo2.IsIFSolution η Λ r ω φ) (he : HasIFEdges η e r ω φ) :
    IsIFSystem e ηe Λ (bundleInput h) (bundleField h.q_field) := by
  have hr := bundleInput_radius hη h he
  have hω := bundleInput_omega hη h he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [← hr z.2.1]
    exact h.radius_pos z.1 z.2.1 z.2.2
  · intro z
    rw [← hr z.2.1, ← hω z.2.1]
    rfl
  · intro z
    rw [← hω z.2.1]
    rfl
  · intro z
    have hi : (∫ t in (0 : ℝ)..z.1.2,
        coefficientB e ηe (bundleInput h) (z.1.1, t) *
          representative (bundleField h.q_field) (z.1.1, t) /
            (2 * Real.sqrt (reconstructedR e (bundleInput h) (z.1.1, t)))) =
        ∫ t in (0 : ℝ)..z.1.2,
          radiusB η r (z.1.1, t) * AxcGeo2.scalarQ η φ (z.1.1, t) /
            (2 * Real.sqrt (r (z.1.1, t))) := by
      apply intervalIntegral.integral_congr_ae
      exact Eventually.of_forall fun t ht => by
        rw [uIoc_of_le z.2.1.2.1] at ht
        have hw : (z.1.1, t) ∈ quadrant η := ⟨z.2.1.1, ⟨ht.1.le, ht.2.trans z.2.1.2.2⟩⟩
        have hn : (z.1.1, t) ≠ (0, 0) := fun he => ht.1.ne' (congrArg Prod.snd he)
        rw [bundleInput_B hE hη hηe h he hw, representative_bundleField h.q_field hw hn,
          ← hr hw]
    rw [hi, ← hr z.2.1]
    change Real.sqrt (r z.1) * AxcGeo2.scalarP η φ z.1 = _
    rw [h.transport_p z.1.1 z.2.1.1 z.1.2 z.2.1.2 z.2.2,
      he.r₁ z.1.1 z.2.1.1, he.p₁ z.1.1 z.2.1.1]
  · intro z
    have hi : (∫ t in (0 : ℝ)..z.1.1,
        coefficientA e ηe (bundleInput h) (t, z.1.2) *
          representative (bundleInput h).p (t, z.1.2) /
            (2 * Real.sqrt (reconstructedR e (bundleInput h) (t, z.1.2)))) =
        ∫ t in (0 : ℝ)..z.1.1,
          radiusA η r (t, z.1.2) * AxcGeo2.scalarP η φ (t, z.1.2) /
            (2 * Real.sqrt (r (t, z.1.2))) := by
      apply intervalIntegral.integral_congr_ae
      exact Eventually.of_forall fun t ht => by
        rw [uIoc_of_le z.2.1.1.1] at ht
        have hw : (t, z.1.2) ∈ quadrant η := ⟨⟨ht.1.le, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩
        have hn : (t, z.1.2) ≠ (0, 0) := fun he => ht.1.ne' (congrArg Prod.fst he)
        have hp : representative (bundleInput h).p (t, z.1.2) =
            AxcGeo2.scalarP η φ (t, z.1.2) := representative_bundleField h.p_field hw hn
        rw [bundleInput_A hE hη hηe h he hw, hp, ← hr hw]
    rw [hi, ← hr z.2.1]
    change Real.sqrt (r z.1) * AxcGeo2.scalarQ η φ z.1 = _
    rw [h.transport_q z.1.1 z.2.1.1 z.1.2 z.2.1.2 z.2.2,
      he.r₂ z.1.2 z.2.1.2, he.q₂ z.1.2 z.2.1.2]

end CriticalCollapse.AxcEU
