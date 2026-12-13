module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RadiusThird
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceC0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdUniform

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory

/-- Graph node RII-D3PHI (RII-MAIN-GAPS §7.4): the literal I3 integral,
its complete three-term estimate and joint continuous extension. All source
predecessors are instantiated on the same actual fields. Standing A is universal. -/
theorem riiD3Phi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
      ∃ UI > 0, ∃ CI > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
        ∀ uIn ∈ Ico (-UI) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
        let P := regionIIV n c Λ uIn
        let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
        let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
        let I3 := fun p : ℝ × ℝ => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          partialV P (partialV P (fun q => (1/(2*Real.sqrt (ρ q)))*
            partialV P ρ q*partialU P Φ q)) (t,p.2)
        (∀ p ∈ P, |I3 p| ≤ CI*(|p.1|^(3*c^2+7/2)+
          |p.2|^(2*(n:ℝ)-3)*|uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ)+
          |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
        ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧ EqOn I I3 P := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := Prio2.duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Prio2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Prio2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Prio2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Prio2.mainPropositionRegionII_rThirdDerivatives n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Prio2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨C,hC,HC⟩ := RiiOwnerC.riiD3Phi_uniform_of_inputs n hn Λ hΛ C0 Cd C1 Cr C2 C3
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Ud,Ur,U1,U2,U3,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P ρ Φ I3
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have Hc := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have Hg' := Hg c hc uIn hug Ω r φ hSol hData
  exact HC c hc uIn huOne _ _ _ Hg'.1 Hg'.2 Hc.1 Hc.2
    (Hr c hc uIn hur Ω r φ hSol hData hCurve)
    (H1 c hc uIn hu1 Ω r φ hSol hData hCurve)
    (H2 c hc uIn hu2 Ω r φ hSol hData hCurve)
    (H3 c hc uIn hu3 Ω r φ hSol hData hCurve)
    (Hd c hc uIn hud Ω r φ hSol hData hCurve)

end CriticalCollapse.B0ChainARecovery.Prio3
