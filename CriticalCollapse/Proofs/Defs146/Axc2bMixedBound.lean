module

public import CriticalCollapse.Proofs.Defs146.Axc2bVertex
public import CriticalCollapse.Proofs.AxcEU.ScalarDerivatives

@[expose] public section

namespace CriticalCollapse.Defs146

open Set AxcLip AxcEU AxcK3Verified

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.762–763,L.806):
the transverse derivatives of the actual landed first-order scalar fields
are uniformly bounded, including both characteristic axes. They are the
mixed scalar derivative in the source coordinates, with opposite x sign.
The bound is derived from the C2 edge data and the existing C1 solution;
no second-derivative bound is assumed. -/
theorem gtCtAxc2b_actual_cross_derivatives_bounded
    {e : Edges} {η ηe a E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0)
    (hP : ContDiffOn ℝ 1 e.p₁ (Icc 0 η)) (hQ : ContDiffOn ℝ 1 e.q₂ (Icc 0 η)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Domain η,
      |derivWithin (fun y => cornerExtension U.p (e.p₁ 0) (z.val.1,y))
        (Icc 0 η) z.val.2| ≤ B ∧
      |derivWithin (fun x => cornerExtension Q (e.q₂ 0) (x,z.val.2))
        (Icc 0 η) z.val.1| ≤ B := by
  obtain ⟨B,hB,hbound⟩ := gtCtAxc2b_mixed_quotient_bounded he hη hηe U hU hgeo Q hIF hc hP hQ
  have hgeo' : (E₀+G)*η ≤ (1/50)*min a a := by simpa only [min_self] using hgeo
  refine ⟨B,hB,?_⟩
  intro z
  have hPder := ifSystem_P_derivative he hη hηe U hU hgeo' Q hIF hc z
  have hQder := ifSystem_Q_derivative he hη hηe U hU hgeo' Q hIF hc z
  have hPeq := hPder.derivWithin ((uniqueDiffOn_Icc hη) z.val.2 z.property.1.2)
  have hQeq := hQder.derivWithin ((uniqueDiffOn_Icc hη) z.val.1 z.property.1.1)
  rw [hPeq,hQeq,abs_neg]
  simpa only [scalarCrossSource,cornerExtension_apply] using And.intro (hbound z) (hbound z)

end CriticalCollapse.Defs146
