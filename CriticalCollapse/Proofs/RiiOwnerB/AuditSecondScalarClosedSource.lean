module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditRadiusClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarComplete

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): the full source I2
estimate, joint extension and actual B8 interpolation with one coefficient
before both signs, times and fields. Every full named predecessor is
instantiated internally on the same actual source continuation. -/
theorem riiD2Phi_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ D₂ > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ((∀ p ∈ P,
        |∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
            (t, p.2)| ≤ D₂ * (|p.1| ^ (2 * c ^ 2 + 5 / 2) +
              |p.2| ^ (2 * (n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 : ℝ))) ∧
      ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧
        EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
            (t, p.2)) P) ∧
      ∀ p ∈ P,
        |p.1| ^ (c ^ 2) * (|p.2| ^ ((n : ℝ) - 1) *
          |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) ≤
        D₂ * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * c ^ 2 + 1)) := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨UB,hUB,B,hB,HB⟩ := dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨UR,hUR,C2,hC2,HR⟩ := radiusSecond_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨D2,hD2,H2⟩ := riiD2Phi_of_inputs n hn Λ hΛ C0 P0 B C2 hC0 hP0 hB hC2
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UD,UB,UR,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,D2,hD2,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R Φ
  let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have HDu := HD c hc uIn huD Ω2 r φ hSol hData hCurve
  have Hφ := HB c hc uIn huB Ω2 r φ hSol hData hCurve
  have HRad := HR c hc uIn huR Ω2 r φ hSol hData hCurve
  obtain ⟨_,_,hRII,_,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  exact H2 c hc uIn hu1 O R Φ hchart H0.1 HDu H0.2 Hφ HRad

end CriticalCollapse.RiiOwnerB.AuditFix
