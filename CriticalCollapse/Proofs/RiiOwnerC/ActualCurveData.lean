module

public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set

/-- Source constant for the Region II derivative nodes (arXiv v1 L.1364--1315):
the unique actual centre-data solution has one complete curve-data bound
chosen from n and Lambda. This transfers every source clause by uniqueness
before any derivative-node cutoff or coefficient is chosen. -/
theorem actualSource_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ := by
  obtain ⟨A,hA,UB,hUB,CB,hCB,HB⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UC,hUC,HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨A,hA,min UB UC,lt_min hUB hUC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,min_le_left UB UC],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,min_le_right UB UC],huIn.2⟩
  obtain ⟨hD,Ω₀,r₀,φ₀,hS₀,hData₀,hRI₀,hRIData₀,hCurve₀,hSm₀,hRad₀,hUnique,_⟩ :=
    HB c hc uIn huB
  change D = _ at hD
  have hRID : regionI c Λ uIn ⊆ D := by rw [hD]; exact subset_union_left
  obtain ⟨eΩ,er,eφ⟩ := hUnique Ω r φ hSol hData
  exact RiiOwnerA.riiBc_curveData_congr
    (fun p hp => (HC c hc uIn huC Ω₀ r₀ φ₀ hCurve₀ p hp).1)
    (fun p hp => (eΩ (hRID hp)).symm)
    (fun p hp => (er (hRID hp)).symm)
    (fun p hp => (eφ (hRID hp)).symm) hCurve₀

end CriticalCollapse.RiiOwnerC
