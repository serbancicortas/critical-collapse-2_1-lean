module

public import CriticalCollapse.Proofs.AxcEU.CornerContinuity
public import CriticalCollapse.Proofs.AxcEU.TransportDerivative
public import CriticalCollapse.Proofs.AxcGeo2.TransportCalculus

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.337):
the corner extension retains every genuine punctured scalar value. -/
theorem cornerExtension_apply {η : ℝ} (f : Field η) (value : ℝ) (z : Domain η) :
    cornerExtension f value z.1 = f z := by
  simp [cornerExtension, representative, z.2.1, z.2.2]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
the extended corner value has no effect on a square-root transport kernel;
at c the denominator is zero, and elsewhere the representatives coincide. -/
theorem cornerExtension_kernel {η value : ℝ} (f : Field η) (r k : ℝ × ℝ → ℝ)
    (hr : r (0, 0) = 0) (z : ℝ × ℝ) :
    k z * cornerExtension f value z / (2 * Real.sqrt (r z)) =
      k z * representative f z / (2 * Real.sqrt (r z)) := by
  classical
  by_cases hn : z = (0, 0)
  · simp [hn, hr]
  · simp only [cornerExtension, ite_eq_right hn]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
the P transport identity holds on the full closed quadrant after assigning
the prescribed corner values, with the frozen radius derivative B. -/
theorem ifSystem_transportP_full {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    Real.sqrt (reconstructedR e U z) * cornerExtension U.p (e.p₁ 0) z =
      Real.sqrt (e.r₁ z.1) * e.p₁ z.1 +
      ∫ t in (0 : ℝ)..z.2, radiusB η (reconstructedR e U) (z.1, t) *
        cornerExtension Q (e.q₂ 0) (z.1, t) / (2 * Real.sqrt (reconstructedR e U (z.1, t))) := by
  have hr : reconstructedR e U (0, 0) = 0 := by
    simp [reconstructedR, rectangleIntegral, he.r₁_corner, he.r₂_corner]
  by_cases hn : z = (0, 0)
  · simp [hn, hr, he.r₁_corner]
  · have hh := h.transport_p ⟨z, hz, hn⟩
    rw [← cornerExtension_apply U.p (e.p₁ 0) ⟨z, hz, hn⟩] at hh
    apply hh.trans
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.2.1] at ht
    dsimp only
    rw [reconstructedR_B he hη hηe U (z := (z.1, t)) ⟨hz.1, ⟨ht.1, ht.2.trans hz.2.2⟩⟩,
      cornerExtension_kernel Q (reconstructedR e U) (coefficientB e ηe U) hr (z.1, t)]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
the Q transport likewise holds at every point of the closed quadrant. -/
theorem ifSystem_transportQ_full {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    Real.sqrt (reconstructedR e U z) * cornerExtension Q (e.q₂ 0) z =
      Real.sqrt (e.r₂ z.2) * e.q₂ z.2 +
      ∫ t in (0 : ℝ)..z.1, radiusA η (reconstructedR e U) (t, z.2) *
        cornerExtension U.p (e.p₁ 0) (t, z.2) / (2 * Real.sqrt (reconstructedR e U (t, z.2))) := by
  have hr : reconstructedR e U (0, 0) = 0 := by
    simp [reconstructedR, rectangleIntegral, he.r₁_corner, he.r₂_corner]
  by_cases hn : z = (0, 0)
  · simp [hn, hr, he.r₂_corner]
  · have hh := h.transport_q ⟨z, hz, hn⟩
    rw [← cornerExtension_apply Q (e.q₂ 0) ⟨z, hz, hn⟩] at hh
    apply hh.trans
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1.1] at ht
    dsimp only
    rw [reconstructedR_A he hη hηe U (z := (t, z.2)) ⟨⟨ht.1, ht.2.trans hz.1.2⟩, hz.2⟩,
      cornerExtension_kernel U.p (reconstructedR e U) (coefficientA e ηe U) hr (t, z.2)]

end CriticalCollapse.AxcEU
