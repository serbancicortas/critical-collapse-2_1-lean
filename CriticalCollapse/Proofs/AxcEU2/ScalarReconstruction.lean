module

public import CriticalCollapse.Proofs.AxcEU2.ScalarPrimitive
public import CriticalCollapse.Proofs.AxcEU.ScalarDerivatives
public import CriticalCollapse.Proofs.AxcEU.ScalarEdges
public import CriticalCollapse.Proofs.AxcEU.JointRegularity
public import CriticalCollapse.Proofs.AxcGeo2.Carriers

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338-L.339):
the joint IF transports reconstruct a C1 scalar with the prescribed corner
value and the frozen first derivatives, on the entire closed quadrant. -/
theorem ifSystem_scalar_C1 {e : Edges} {η ηe a b E₀ PiBound G Λ corner : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    let P := cornerExtension U.p (e.p₁ 0)
    let S := cornerExtension Q (e.q₂ 0)
    let φ := scalarPrimitive P S corner
    ContDiffOn ℝ 1 φ (quadrant η) ∧
      EqOn (AxcGeo2.scalarP η φ) P (quadrant η) ∧
      EqOn (AxcGeo2.scalarQ η φ) S (quadrant η) := by
  have hcts := gtAxcExistence_cornerContinuous he hη hηe U hU hgeo Q h hc
  have hh := scalarPrimitive_C1 (corner := corner) hη hcts.1 hcts.2
    (ifSystem_crossSource_continuous he hη hηe U hU hgeo Q h hc)
    (fun z hz => ifSystem_P_derivative he hη hηe U hU hgeo Q h hc ⟨z, hz⟩)
    (fun z hz => ifSystem_Q_derivative he hη hηe U hU hgeo Q h hc ⟨z, hz⟩)
  refine ⟨hh.1, ?_, hh.2.2⟩
  intro z hz
  simp only [AxcGeo2.scalarP, hh.2.1 hz, neg_neg]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.339):
the reconstructed scalar attains both prescribed C1 edge functions, with
their original within-edge derivatives and common additive constant. -/
theorem ifSystem_scalar_edges {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (D : ScalarData e ηe) (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    let φ := scalarPrimitive (cornerExtension U.p (e.p₁ 0))
      (cornerExtension Q (e.q₂ 0)) (D.φ₁ 0)
    (∀ x ∈ Icc 0 η, φ (x, 0) = D.φ₁ x) ∧
      (∀ y ∈ Icc 0 η, φ (0, y) = D.φ₂ y) := by
  constructor
  · intro x hx
    have hi : primitiveX (cornerExtension U.p (e.p₁ 0)) (x, 0) = -(D.φ₁ x - D.φ₁ 0) := by
      change (∫ t in (0 : ℝ)..x, cornerExtension U.p (e.p₁ 0) (t, 0)) = _
      calc
        _ = ∫ t in (0 : ℝ)..x, -derivWithin D.φ₁ (Icc 0 ηe) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hx.1] at ht
          have htη : t ∈ Icc 0 η := ⟨ht.1, ht.2.trans hx.2⟩
          dsimp only
          rw [ifSystem_P_edge he hη hηe U Q h htη, D.p₁ t ⟨ht.1, htη.2.trans hηe⟩]
        _ = _ := by
          rw [intervalIntegral.integral_neg, scalar_edge_FTC he.eta_pos D.regular₁
            (show x ∈ Icc 0 ηe from ⟨hx.1, hx.2.trans hηe⟩)]
    simp only [scalarPrimitive, primitiveY, intervalIntegral.integral_same, add_zero]
    rw [hi]
    ring
  · intro y hy
    have hi : primitiveY (cornerExtension Q (e.q₂ 0)) (0, y) = D.φ₂ y - D.φ₂ 0 := by
      change (∫ t in (0 : ℝ)..y, cornerExtension Q (e.q₂ 0) (0, t)) = _
      calc
        _ = ∫ t in (0 : ℝ)..y, derivWithin D.φ₂ (Icc 0 ηe) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hy.1] at ht
          have htη : t ∈ Icc 0 η := ⟨ht.1, ht.2.trans hy.2⟩
          dsimp only
          rw [ifSystem_Q_edge he hη hηe U Q h htη, D.q₂ t ⟨ht.1, htη.2.trans hηe⟩]
        _ = _ := scalar_edge_FTC he.eta_pos D.regular₂ ⟨hy.1, hy.2.trans hηe⟩
    simp only [scalarPrimitive, primitiveX, intervalIntegral.integral_same, sub_zero]
    rw [hi, D.corner]
    ring

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.339):
the scalar primitive solves W-phi in the closed-domain mixed sense,
including the characteristic edges away from the corner. -/
theorem ifSystem_scalar_equation {e : Edges} {η ηe a b E₀ PiBound G Λ corner : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    let φ := scalarPrimitive (cornerExtension U.p (e.p₁ 0))
      (cornerExtension Q (e.q₂ 0)) corner
    AxcGeo2.MixedEquation η φ (AxcGeo2.scalarSource η (reconstructedR e U) φ) := by
  have hφ := ifSystem_scalar_C1 (corner := corner) he hη hηe U hU hgeo Q h hc
  left
  intro z hz
  have hd := ifSystem_Q_derivative he hη hηe U hU hgeo Q h hc ⟨z, hz⟩
  have hh := hd.congr_of_mem (fun t ht => hφ.2.2 (x := (t, z.2)) ⟨ht, hz.1.2⟩) hz.1.1
  have hh' : HasDerivWithinAt
      (fun t => partialV (quadrant η)
        (scalarPrimitive (cornerExtension U.p (e.p₁ 0)) (cornerExtension Q (e.q₂ 0)) corner) (t, z.2))
      (-scalarCrossSource η (reconstructedR e U) (cornerExtension U.p (e.p₁ 0))
        (cornerExtension Q (e.q₂ 0)) z) (Icc 0 η) z.1 := by
    simpa only [AxcGeo2.scalarQ] using hh
  apply hh'.congr_deriv
  dsimp only [AxcGeo2.scalarSource, scalarCrossSource]
  rw [hφ.2.1 hz.1, hφ.2.2 hz.1]
  ring

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(b)-(c) L.294-L.295):
the IF metric satisfies the mixed omega equation for the reconstructed
scalar, using its actual frozen derivatives rather than independent fields. -/
theorem ifSystem_omega_equation {e : Edges} {η ηe a b E₀ PiBound G Λ corner : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    let φ := scalarPrimitive (cornerExtension U.p (e.p₁ 0))
      (cornerExtension Q (e.q₂ 0)) corner
    AxcGeo2.MixedEquation η (reconstructedOmega e U)
      (AxcGeo2.omegaSource η Λ (reconstructedOmega e U) φ) := by
  have hφ := ifSystem_scalar_C1 (corner := corner) he hη hηe U hU hgeo Q h hc
  left
  intro z hz
  have hd := gtAxcExistence_omega_equation he hη hηe U Q h ⟨z, hz⟩
  convert hd using 1
  dsimp only [AxcGeo2.omegaSource]
  rw [hφ.2.1 hz.1, hφ.2.2 hz.1,
    cornerExtension_apply U.p (e.p₁ 0) ⟨z, hz⟩, cornerExtension_apply Q (e.q₂ 0) ⟨z, hz⟩]

end CriticalCollapse.AxcEU2
