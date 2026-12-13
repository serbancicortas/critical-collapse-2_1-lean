module

public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Duphia302.Regularity
public import CriticalCollapse.Proofs.RiiOwnerA.ChartWaveSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1487–1492, L.1480–1491): actual RI traces
supply C² regularity of the frozen approximate scalar on Region II. -/
theorem approximate_field_contDiff (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ContDiffOn ℝ 2 φa R := by
  obtain ⟨U, hU, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R θC φC φa hRI hData
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcurve := HC c hc uIn huIn Ω2 r φ hData
  obtain ⟨hθ, _⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hcB.2.2 hΛ huIn.2 Ω2 r φ hRI hcurve
  have hφC2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
    Duphia302.phiC_contDiffOn_two hcB.2.2 RI φ hRI.2.2.2.2.1 (fun u hu =>
      (hcurve (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1)
  exact Duphia302.phiA_contDiffOn_two hcB.2.2 hcB.2.1 hΛ huIn.2 θC φC hθ hφC2

end CriticalCollapse.RiiOwnerA
