module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RadiusThird
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceC0Contracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThirdClosed
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.FourthRadius

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.RadiusFourthJet
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseThirdBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set Filter Topology

section LapseInput
variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A)
include hn hΛ hA

/-- Graph node P:main-proposition-region-ii#dV4-r (arXiv v1 L.1874--1818):
the full fourth-radius bound and joint extension, with all actual source
suppliers proved internally. This direct calculus route uses the proved
lapse jet. Standing A is universal. -/
theorem dV4R :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      0 < C ∧
      (∀ p ∈ P,
        |partialV P (partialV P (partialV P (partialV P R))) p| ≤
          C * (|p.1|^(4*c^2+5) + |p.1|^(c^2+2) * |p.2|^((n:ℝ)-2) *
            |uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) + |p.2|^((n:ℝ)-3))) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialV P (partialV P (partialV P (partialV P R)))) P := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Prio3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨Uu,hUu,Cu,hCu,Hu⟩ := Prio2.lapseU_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Prio2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Prio2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Prio2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Prio2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := Prio2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Prio3.dV3Phi n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Prio2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := lapseThird_bounds_and_extension n hn Λ hΛ A hA
  let K := Classical.choose (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)
  let Cr3 := Classical.choose (RiiOwnerC.riiR3_of_inputs n hn Λ hΛ C0 Cu Cv)
  let B3 := 1+|C0|+|Cv|+|Cr|+|C1|+|Cl|+|C2*(C0⁻¹)^(-1/2:ℝ)|
  let C3r := Cr3+26*(1+K)^(4*(n:ℝ))*B3^3
  let B := max 1 (max |C0| (max |Cv| (max |Cr| (max |C1| (max |Cl| (max |C2*(C0⁻¹)^(-1/2:ℝ)| (max |C3r| (max |C3*(C0⁻¹)^(-1/2:ℝ)| |CL|))))))))
  let C := 88*(1+K)^(4*(n:ℝ))*B^3
  have hK : 0 < K := (Classical.choose_spec (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)).1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Uu,Uv,Ur,U1,U2,Ul,U3,Ug,UL] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P R
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huu : uIn ∈ Ico (-Uu) 0 := ⟨by linarith [huIn.1,HU Uu (by simp)],huIn.2⟩
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have hul : uIn ∈ Ico (-Ul) 0 := ⟨by linarith [huIn.1,HU Ul (by simp)],huIn.2⟩
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0S := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have HuS := Hu c hc uIn huu Ω r φ hSol hData hCurve
  have HvS := Hv c hc uIn huv Ω r φ hSol hData hCurve
  have HrS := Hr c hc uIn hur Ω r φ hSol hData hCurve
  have H1S := H1 c hc uIn hu1 Ω r φ hSol hData hCurve
  have H2S := H2 c hc uIn hu2 Ω r φ hSol hData hCurve
  have HlS := Hl c hc uIn hul Ω r φ hSol hData hCurve
  have H3S := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have HgS := Hg c hc uIn hug Ω r φ hSol hData
  have HLS := HL c hc uIn huL Ω r φ hSol hData hCurve
  exact RadiusJet.fourthRadius_of_sourceJets n hn Λ hΛ C0 Cu Cv Cr C1 C2 Cl C3 CL
    c hc uIn huOne _ _ _ Ω HgS.1 HgS.2 H0S.1 H0S.2 HuS HvS HrS H1S H2S HlS
    ⟨hC3,by simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] using H3S⟩ (by
      simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,neg_div] using And.intro hCL HLS)

end LapseInput
end CriticalCollapse.B0ChainARecovery.Prio4
