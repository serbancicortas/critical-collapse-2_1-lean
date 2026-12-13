module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseSecond
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.C0Contracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.EarlierContracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.ActualChart
public import CriticalCollapse.Proofs.RiiOwnerC.ThirdRadiusSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set

/-- Graph node P:main-proposition-region-ii#r-third-derivatives
(arXiv v1 L.1825--1774): all three exact derivative bounds and all joint
extensions on the actual source solution. Every complete predecessor,
including RII-R3, is instantiated internally with common source constants. -/
theorem mainPropositionRegionII_rThirdDerivatives (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
    0 < C ∧
    (∀ p ∈ P,
        |partialU P (partialU P (partialV P R)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |partialU P (partialV P (partialV P R)) p| ≤
          C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (n - 1) *
            |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        |partialV P (partialV P (partialV P R)) p| ≤
          C * (|p.1| ^ (3*c^2+4) + |p.1| ^ (c^2+2) * |p.2| ^ ((n:ℝ)-2) *
            |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2 : ℝ) + |p.2| ^ (2*(n:ℝ)-3))) ∧
      ∃ F G H : ℝ × ℝ → ℝ,
        ContinuousOn F ((P ∪ coneC0Minus uIn)) ∧ ContinuousOn G ((P ∪ coneC0Minus uIn)) ∧
        ContinuousOn H ((P ∪ coneC0Minus uIn)) ∧
        EqOn F (partialU P (partialU P (partialV P R))) P ∧
        EqOn G (partialU P (partialV P (partialV P R))) P ∧
        EqOn H (partialV P (partialV P (partialV P R))) P := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := c0Contracts_of_centerData n hn Λ hΛ A hA
  obtain ⟨Uu,hUu,Cu,hCu,Hu⟩ := lapseU_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := actual_chart_smooth n hn Λ hΛ
  let K := Classical.choose (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)
  let C3 := Classical.choose (RiiOwnerC.riiR3_of_inputs n hn Λ hΛ C0 Cu Cv)
  let B := 1+|C0|+|Cv|+|Cr|+|C1|+|Cl|+|C2*(C0⁻¹)^(-1/2:ℝ)|
  let C := C3+26*(1+K)^(4*(n:ℝ))*B^3
  have hC3 : 0 < C3 := (Classical.choose_spec (RiiOwnerC.riiR3_of_inputs n hn Λ hΛ C0 Cu Cv)).1
  have hK : 0 < K := (Classical.choose_spec (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)).1
  have hC : 0 < C := by dsimp [C,B]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Uu,Uv,Ur,U1,U2,Ul,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R O Φ
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huu : uIn ∈ Ico (-Uu) 0 := ⟨by linarith [huIn.1,HU Uu (by simp)],huIn.2⟩
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have hul : uIn ∈ Ico (-Ul) 0 := ⟨by linarith [huIn.1,HU Ul (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HC0 := H0 c hc uIn hu0 Ω2 r φ hSol hData hCurve
  have HU := Hu c hc uIn huu Ω2 r φ hSol hData hCurve
  have HV := Hv c hc uIn huv Ω2 r φ hSol hData hCurve
  have HR := Hr c hc uIn hur Ω2 r φ hSol hData hCurve
  have HF := H1 c hc uIn hu1 Ω2 r φ hSol hData hCurve
  have HS := H2 c hc uIn hu2 Ω2 r φ hSol hData hCurve
  have HL := Hl c hc uIn hul Ω2 r φ hSol hData hCurve
  have HG := Hg c hc uIn hug Ω2 r φ hSol hData
  exact RiiOwnerC.rThirdDerivatives_of_inputs n hn Λ hΛ C0 Cu Cv Cr C1 C2 Cl
    c hc uIn huOne O R Φ Ω2 HG.1 HG.2 HC0.1 HC0.2 HU HV HR HF HS HL

end CriticalCollapse.B0ChainARecovery.Prio2
