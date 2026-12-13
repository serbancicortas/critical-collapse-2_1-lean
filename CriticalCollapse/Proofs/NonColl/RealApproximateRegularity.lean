module

public import CriticalCollapse.Proofs.NonColl.RealScalarCurve
public import CriticalCollapse.Proofs.Duphia302.Regularity
public import CriticalCollapse.Proofs.RiiOwnerA.ChartWaveSource

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1487–1492, L.1480–1491): actual RI traces
supply C² regularity of the frozen approximate scalar on Region II. -/
theorem l94Audit_realApproximateRegularity {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ContDiffOn ℝ 2 φa R := by
  obtain ⟨U, hU, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  refine ⟨U, hU, ?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa hRI hData
  have hcne : c ≠ 0 := by
    intro he
    norm_num [he] at hc
  have hcurve := HC uIn huIn Ω2 r φ hData
  obtain ⟨hθ, _⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hcne hΛ huIn.2 Ω2 r φ hRI hcurve
  have hφC2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
    Duphia302.phiC_contDiffOn_two hcne RI φ hRI.2.2.2.2.1 (fun u hu =>
      (hcurve (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1)
  exact Duphia302.phiA_contDiffOn_two hcne hc1 hΛ huIn.2 θC φC hθ hφC2

end CriticalCollapse.NonColl
