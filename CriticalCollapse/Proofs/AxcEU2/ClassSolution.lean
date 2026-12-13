module

public import CriticalCollapse.Proofs.AxcEU2.ScalarReconstruction
public import CriticalCollapse.Proofs.AxcEU.IFBridge

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set MeasureTheory

/-- The constructed C1-class solution, CTMAIN-ORDER §B.4 L.294-L.295
and step 7 L.339. All derivative fields use the frozen within-quadrant
convention; the scalar edge primitives are the actual H-E data. -/
noncomputable def reconstructedClass {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η) (hηe : η ≤ ηe)
    (D : ScalarData e ηe) (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) : AxcGeo2.C1Class η Λ := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  refine {
    r := reconstructedR e U
    ω := reconstructedOmega e U
    φ := scalarPrimitive (cornerExtension U.p (e.p₁ 0)) (cornerExtension Q (e.q₂ 0)) (D.φ₁ 0)
    eta_pos := hη
    lambda_neg := hΛ
    r_regular := R.regular
    omega_regular := reconstructedOmega_contDiffOn he hη hηe U
    phi_regular := (ifSystem_scalar_C1 he hη hηe U hU hgeo Q h hc).1
    corner := R.corner
    slope_y_pos := (R.coefficients_pos ⟨⟨le_rfl, hη.le⟩, ⟨le_rfl, hη.le⟩⟩).1
    slope_x_pos := (R.coefficients_pos ⟨⟨le_rfl, hη.le⟩, ⟨le_rfl, hη.le⟩⟩).2
    radius_pos := fun _ hz hn => R.pos hz hn
    radius_mixed := fun _ hz => gtAxcExistence_radius_equation he hη hηe U Q h hz
    omega_mixed := ifSystem_omega_equation he hη hηe U hU hgeo Q h hc
    scalar_mixed := ifSystem_scalar_equation he hη hηe U hU hgeo Q h hc
  }

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(c), L.295,L.339):
the reconstructed C1-class solution has all prescribed H-E traces,
including both scalar values and tangential derivatives. -/
theorem reconstructedClass_edges {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η) (hηe : η ≤ ηe)
    (D : ScalarData e ηe) (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    let X := reconstructedClass he hΛ hη hηe D U hU hgeo Q h hc
    HasIFEdges η e X.r X.ω X.φ ∧
      (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
      (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y) := by
  have hφ := ifSystem_scalar_C1 (corner := D.φ₁ 0) he hη hηe U hU hgeo Q h hc
  have hscalar := ifSystem_scalar_edges he hη hηe D U Q h
  refine ⟨?_, hscalar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact (reconstructedR_edges he U x 0).1
  · intro y _
    exact (reconstructedR_edges he U 0 y).2
  · intro x _
    simp [reconstructedClass, reconstructedOmega, rectangleIntegral, he.omega_corner]
  · intro y _
    simp [reconstructedClass, reconstructedOmega, rectangleIntegral]
  · intro x hx
    exact (hφ.2.1 (x := (x, 0)) ⟨hx, ⟨le_rfl, hη.le⟩⟩).trans
      (ifSystem_P_edge he hη hηe U Q h hx)
  · intro y hy
    exact (hφ.2.2 (x := (0, y)) ⟨⟨le_rfl, hη.le⟩, hy⟩).trans
      (ifSystem_Q_edge he hη hηe U Q h hy)

end CriticalCollapse.AxcEU2
