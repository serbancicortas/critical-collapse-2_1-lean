module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.SmallLapseCoefficient
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseJets
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RadiusThird
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThirdClosed
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedPolynomial
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernel
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseKernelPointwise

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set DoubleNull RiiOwnerC

/-- Actual-field source bound for the cancelled third-lapse transport at
arXiv v1 L.1852--1813. All lower predecessors and the small leading coefficient
are instantiated internally. The four kernels are integrable at the corner;
U,C precede both signs and all source fields, with standing A universal. -/
theorem lapseThird_sourceKernel (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let R := fun p => r (Eiib299.chartW n p)
      let O := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ := fun p => φ (Eiib299.chartW n p)
      let g := partialU P ((partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q))
      (∀ p ∈ P, let X := |p.1|; let Y := |p.2|;
        let m := |uCurve c Λ (-|p.2|^(2*n))|;
        let beta := (6*(n:ℝ)-1)/(4*(n:ℝ)^2);
        |g p| ≤ C*(X^(3*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
          X^(-3/2:ℝ)*Y^((n:ℝ)-2)+X^(beta-3/2)*Y^((n:ℝ)-3))) ∧
      ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (P ∪ coneC0Minus uIn) ∧ EqOn G g P := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Prio3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := Prio2.duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Prio2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Prio2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Prio2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Prio2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := Prio2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨Ur3,hUr3,Cr3,hCr3,Hr3⟩ := Prio2.mainPropositionRegionII_rThirdDerivatives n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Prio3.dV3Phi n hn Λ hΛ A hA
  obtain ⟨Us,hUs,Cs,hCs,Hs⟩ := smallLapseCoefficient_of_centerData n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Prio2.actual_chart_smooth n hn Λ hΛ
  let B := 1+|Λ/2|+|C0|+|Cv|+|Cl|+|Cr|+|C1|+|C2*(C0⁻¹)^(-1/2:ℝ)|+|C3*(C0⁻¹)^(-1/2:ℝ)|+|Cr3|+|1+Cd|+|Cs|+|C2|
  let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
  have hK : 0 < K := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).1
  let C := B^4*76*(1+K)^(4*(n:ℝ))
  have hC : 0 < C := by dsimp [C,B]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith only [abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b0 : |Λ/2| ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (Λ/2),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b1 : (C0) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C0),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b2 : (Cv) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (Cv),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b3 : (Cl) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (Cl),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b4 : (Cr) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (Cr),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b5 : (C1) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C1),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b6 : (C2*(C0⁻¹)^(-1/2:ℝ)) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b7 : (C3*(C0⁻¹)^(-1/2:ℝ)) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b8 : (Cr3) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (Cr3),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b9 : (1+Cd) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (1+Cd),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b10 : (Cs) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (Cs),abs_nonneg (Λ/2),abs_nonneg (C0),abs_nonneg (Cv),abs_nonneg (Cl),abs_nonneg (Cr),abs_nonneg (C1),abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Cr3),abs_nonneg (1+Cd),abs_nonneg (Cs),abs_nonneg C2]
  have b11 : C2 ≤ B := by
    dsimp [B]
    linarith only [le_abs_self C2,abs_nonneg (Λ/2),abs_nonneg C0,abs_nonneg Cv,
      abs_nonneg Cl,abs_nonneg Cr,abs_nonneg C1,abs_nonneg (C2*(C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg (C3*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg Cr3,abs_nonneg (1+Cd),abs_nonneg Cs]
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Ud,Uv,Ur,U1,U2,Ul,Ur3,U3,Us,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P R O Φ g
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have E0 := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have Ed := Hd c hc uIn hud Ω r φ hSol hData hCurve
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have Ev := Hv c hc uIn huv Ω r φ hSol hData hCurve
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have Er := Hr c hc uIn hur Ω r φ hSol hData hCurve
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have E1 := H1 c hc uIn hu1 Ω r φ hSol hData hCurve
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have E2 := H2 c hc uIn hu2 Ω r φ hSol hData hCurve
  have hul : uIn ∈ Ico (-Ul) 0 := ⟨by linarith [huIn.1,HU Ul (by simp)],huIn.2⟩
  have El := Hl c hc uIn hul Ω r φ hSol hData hCurve
  have hur3 : uIn ∈ Ico (-Ur3) 0 := ⟨by linarith [huIn.1,HU Ur3 (by simp)],huIn.2⟩
  have Er3 := Hr3 c hc uIn hur3 Ω r φ hSol hData hCurve
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have E3 := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have hus : uIn ∈ Ico (-Us) 0 := ⟨by linarith [huIn.1,HU Us (by simp)],huIn.2⟩
  have Es := Hs c hc uIn hus Ω r φ hSol hData hCurve
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have EG := Hg c hc uIn hug Ω r φ hSol hData
  have E3' : 0 < C3 ∧ _ := ⟨hC3,E3⟩
  constructor
  · exact lapseKernel_pointwise (n:=n) (hn:=hn) (Λ:=Λ) (hΛ:=hΛ) (C0:=C0) (Cv:=Cv) (C2r:=Cr)
      (C1φ:=C1) (C2φ:=C2) (C2ℓ:=Cl) (C3r:=Cr3) (C3φ:=C3) (Cdu:=Cd) (Cs:=Cs)
      (B:=B) (c:=c) (hc:=hc) (uIn:=uIn) (huIn:=huOne) (Ω2:=O) (r:=R) (φ:=Φ)
      (Ω2I:=Ω) (hSolSource:=EG.1) (hRiiSm:=EG.2) (hRiiC0B:=E0.1)
      (hLapseV:=Ev) (hRadiusSecond:=Er) (hScalarFirst:=E1) (hScalarSecond:=E2)
      (hLapseSecond:=El) (hRThird:=Er3) (hRiiDuphi:=Ed) (hSmall:=Es)
      (hDv3Phi:=by simpa only [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,neg_div] using E3')
      (hB:=hB) (b0:=b0) (b1:=b1) (b2:=b2) (b3:=b3) (b4:=b4) (b5:=b5)
      (b6:=b6) (b7:=b7) (b8:=b8) (b9:=b9) (b10:=b10) (b11:=b11)
  · exact lapseKernel_continuous (n:=n) (hn:=hn) (Λ:=Λ) (hΛ:=hΛ) (C0:=C0) (Cv:=Cv) (C2r:=Cr)
      (C1φ:=C1) (C2φ:=C2) (C2ℓ:=Cl) (C3r:=Cr3) (C3φ:=C3) (Cdu:=Cd) (Cs:=Cs)
      (B:=B) (c:=c) (hc:=hc) (uIn:=uIn) (huIn:=huOne) (Ω2:=O) (r:=R) (φ:=Φ)
      (Ω2I:=Ω) (hSolSource:=EG.1) (hRiiSm:=EG.2) (hRiiC0B:=E0.1)
      (hLapseV:=Ev) (hRadiusSecond:=Er) (hScalarFirst:=E1) (hScalarSecond:=E2)
      (hLapseSecond:=El) (hRThird:=Er3) (hRiiDuphi:=Ed) (hSmall:=Es)
      (hDv3Phi:=by simpa only [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,neg_div] using E3')
      (hB:=hB) (b0:=b0) (b1:=b1) (b2:=b2) (b3:=b3) (b4:=b4) (b5:=b5)
      (b6:=b6) (b7:=b7) (b8:=b8) (b9:=b9) (b10:=b10) (b11:=b11) (hRiiC0X:=E0.2)

end CriticalCollapse.B0ChainARecovery.Prio4
