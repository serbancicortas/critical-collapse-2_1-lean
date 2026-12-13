module

public import CriticalCollapse.Proofs.AxcLip.Theorem

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- The joint integral-form system, CTMAIN-ORDER §B.1 L.227-L.232 and
§B.4 L.299-L.302. The integral equations I-r and I-omega eliminate r and
omega as `reconstructedR e U` and `reconstructedOmega e U`. The source
fields are U.gr and U.gomega; the equations below identify them with the
nonlinear sources. Their integration representatives take value zero at c,
which does not change any integral. A and B are the explicit derivatives
from L.299, proved equal to the frozen derivatives by reconstructedR_A/B.
No corner continuity of P,Q or higher regularity is built into this carrier. -/
structure IsIFSystem {η : ℝ} (e : Edges) (ηe Λ : ℝ) (U : Input η) (Q : Field η) : Prop where
  radius_pos : ∀ z : Domain η, 0 < reconstructedR e U z.1
  source_r : ∀ z : Domain η, U.gr z =
    |Λ| / 2 * Real.exp (reconstructedOmega e U z.1) * reconstructedR e U z.1
  source_omega : ∀ z : Domain η, U.gω z =
    U.p z * Q z + |Λ| / 2 * Real.exp (reconstructedOmega e U z.1)
  transport_p : ∀ z : Domain η,
    Real.sqrt (reconstructedR e U z.1) * U.p z =
      Real.sqrt (e.r₁ z.1.1) * e.p₁ z.1.1 +
      ∫ t in (0 : ℝ)..z.1.2, coefficientB e ηe U (z.1.1, t) * representative Q (z.1.1, t) /
        (2 * Real.sqrt (reconstructedR e U (z.1.1, t)))
  transport_q : ∀ z : Domain η,
    Real.sqrt (reconstructedR e U z.1) * Q z =
      Real.sqrt (e.r₂ z.1.2) * e.q₂ z.1.2 +
      ∫ t in (0 : ℝ)..z.1.1, coefficientA e ηe U (t, z.1.2) * representative U.p (t, z.1.2) /
        (2 * Real.sqrt (reconstructedR e U (t, z.1.2)))

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.299-L.302):
normalization of a square-root transport identity is reversible at positive
radius, including when the edge radius is zero. -/
theorem sqrt_transport_iff {r edge p data integral : ℝ} (hr : 0 < r) (he : 0 ≤ edge) :
    Real.sqrt r * p = Real.sqrt edge * data + integral ↔
      p = Real.sqrt (edge / r) * data + integral / Real.sqrt r := by
  rw [Real.sqrt_div he]
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 step 1 L.350):
the T-Q equation of an IF-solution gives exactly the eliminated Q_U,
using only H-E and the source geometric smallness conditions. -/
theorem ifSystem_q_eq {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) (z : Domain η) :
    Q z = reducedQ e U ⟨z.1, z.2⟩ := by
  have he₂ := (outgoing_radius_bounds he hη hηe U hU hgeo z.2.1).1
  have hnorm := (sqrt_transport_iff (h.radius_pos z) he₂).mp (h.transport_q z)
  have hi : (∫ t in (0 : ℝ)..z.1.1,
      coefficientA e ηe U (t, z.1.2) * representative U.p (t, z.1.2) /
        (2 * Real.sqrt (reconstructedR e U (t, z.1.2)))) =
      ∫ t in (0 : ℝ)..z.1.1,
        radiusA η (reconstructedR e U) (t, z.1.2) * representative U.p (t, z.1.2) /
          (2 * Real.sqrt (reconstructedR e U (t, z.1.2))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le z.2.1.1.1] at ht
    dsimp only
    rw [reconstructedR_A he hη hηe U (z := (t, z.1.2)) ⟨⟨ht.1, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩]
  rw [hi] at hnorm
  exact hnorm

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 step 1 L.350):
the Q representative in T-P is exactly the reduced-map representative. -/
theorem ifSystem_q_representative {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    representative Q = reducedQRepresentative e U := by
  classical
  funext z
  unfold representative reducedQRepresentative
  split
  · exact ifSystem_q_eq he hη hηe U hU hgeo Q h _
  · rfl

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 step 1 L.350):
the four genuine IF equations imply the pointwise reduced fixed-point
identity. This is a proved bridge, not an additional solution hypothesis. -/
theorem ifSystem_phi_eq {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) (z : Domain η) :
    phi e Λ U ⟨z.1, z.2⟩ = (U.gr z, U.gω z, U.p z) := by
  apply Prod.ext
  · exact (h.source_r z).symm
  · apply Prod.ext
    · change U.p z * reducedQ e U ⟨z.1, z.2⟩ + _ = _
      rw [← ifSystem_q_eq he hη hηe U hU hgeo Q h z]
      exact (h.source_omega z).symm
    · have he₁ := (incoming_radius_bounds he hη hηe U hU hgeo z.2.1).1
      have hnorm := (sqrt_transport_iff (h.radius_pos z) he₁).mp (h.transport_p z)
      have hi : (∫ t in (0 : ℝ)..z.1.2,
          coefficientB e ηe U (z.1.1, t) * representative Q (z.1.1, t) /
            (2 * Real.sqrt (reconstructedR e U (z.1.1, t)))) =
          ∫ t in (0 : ℝ)..z.1.2,
            radiusB η (reconstructedR e U) (z.1.1, t) * representative Q (z.1.1, t) /
              (2 * Real.sqrt (reconstructedR e U (z.1.1, t))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le z.2.1.2.1] at ht
        dsimp only
        rw [reconstructedR_B he hη hηe U (z := (z.1.1, t)) ⟨z.2.1.1, ⟨ht.1, ht.2.trans z.2.1.2.2⟩⟩]
      rw [hi, ifSystem_q_representative he hη hηe U hU hgeo Q h] at hnorm
      exact hnorm.symm

end CriticalCollapse.AxcEU
