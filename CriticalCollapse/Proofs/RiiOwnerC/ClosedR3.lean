module

public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.C0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.EarlierContracts
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.ActualChart
public import CriticalCollapse.Proofs.RiiOwnerC.RadiusThirdNode

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set

/-- Graph node RII-R3 (RII-MAIN-GAPS 7.3, arXiv v1 L.1826--1768): both
mixed third-radius estimates and both joint extensions, with every source
predecessor instantiated internally. U,C precede either canonical sign and
all fields; the actual source chooses its curve datum from n,Lambda alone. -/
theorem riiR3 (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialU P (partialU P (partialV P R)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |partialU P (partialV P (partialV P R)) p| ≤
          C * (|p.1| ^ (2*c^2+2) + |p.2| ^ (n-1) *
            |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2:ℝ) * |p.1| ^ (c^2+1))) ∧
      ∃ F G : ℝ × ℝ → ℝ,
        ContinuousOn F (P ∪ coneC0Minus uIn) ∧ ContinuousOn G (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialU P (partialU P (partialV P R))) P ∧
        EqOn G (partialU P (partialV P (partialV P R))) P := by
  obtain ⟨A,hA,UD,hUD,HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Closure2.c0Contracts_of_centerData n hn Λ hΛ A hA
  obtain ⟨Uu,hUu,Cu,hCu,Hu⟩ := Closure2.lapseU_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Closure2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨C,hC,HC⟩ := riiR3_of_inputs n hn Λ hΛ C0 Cu Cv
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UD,U0,Uu,Uv,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData P R
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huu : uIn ∈ Ico (-Uu) 0 := ⟨by linarith [huIn.1,HU Uu (by simp)],huIn.2⟩
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have hCurve := HD c hc uIn huD Ω r φ hSol hData
  have H0' := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have HG := Hg c hc uIn hug Ω r φ hSol hData
  exact HC c hc uIn huOne _ R _ Ω HG.1 HG.2 H0'.1 H0'.2
    (Hu c hc uIn huu Ω r φ hSol hData hCurve)
    (Hv c hc uIn huv Ω r φ hSol hData hCurve)

end CriticalCollapse.RiiOwnerC
