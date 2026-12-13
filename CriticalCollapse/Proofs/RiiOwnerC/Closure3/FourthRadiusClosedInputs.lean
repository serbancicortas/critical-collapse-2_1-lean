module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.ScalarThirdClosed
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.FourthRadius
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.RadiusThird

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure3
open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#dV4-r (arXiv v1 L.1874--1818).
Every lower and scalar predecessor is instantiated on the actual source.
The sole remaining hypothesis is the COMPLETE source conclusion of
P:main-proposition-region-ii#dV3-lapse-cancellation, including the exact
cancellation, both Theta comparisons and the borderline blow-up. -/
theorem dV4R_of_lapseCancellation (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A)
    (hDv3LapseCancellation :
      ∃ UL > 0, ∃ CL > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
        ∀ uIn ∈ Ico (-UL) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
        let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
    0 < CL ∧
    (∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn)
          (partialV (regionIIV n c Λ uIn) (fun p => Real.log (O p)))))
        (regionIIV n c Λ uIn)) ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      |partialV R (partialV R (partialV R (fun p => Real.log (O p)))) p| ≤
        CL * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (n - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) +
          |p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ))) ∧
    (∀ V ∈ Ico (coordV n (vCurve c Λ uIn)) 0,
      let uC := uCurve c Λ (-|V| ^ (2 * n))
      4 * c ^ 2 * iteratedDerivWithin 3
          (fun W : ℝ => Real.log (1 + |W| ^ n / Real.sqrt |uC|)) (Iio 0) V +
        2 * c * iteratedDerivWithin 3 (GarfEight.chartPhi c n uC) (Iio 0) V = 0) ∧
    (let B : ℝ → ℝ := fun V => 2 * c * iteratedDerivWithin 3
        (GarfEight.chartPhi c n (uCurve c Λ (-|V| ^ (2 * n)))) (Iio 0) V;
      Asymptotics.IsTheta (𝓝[<] 0) B
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsTheta (𝓝[<] 0)
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ))
        (fun V => |V| ^ ((n : ℝ) - 3 - 2 * (n : ℝ) ^ 2 / (6 * n - 1))) ∧
      (n = 4 → Tendsto (fun V => |B V|) (𝓝[<] 0) atTop)) ) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∃ H : ℝ × ℝ → ℝ, ContinuousOn H (P ∪ coneC0Minus uIn) ∧
        EqOn H (partialV P (partialV P (partialV P (partialV P R)))) P) ∧
      (∀ p ∈ P, |partialV P (partialV P (partialV P (partialV P R))) p| ≤
        C*(|p.1|^(4*c^2+5)+|p.1|^(c^2+2)*|p.2|^((n:ℝ)-2)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)+|p.2|^((n:ℝ)-3))) := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨Uu,hUu,Cu,hCu,Hu⟩ := Closure2.lapseU_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Closure2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Closure2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Closure2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Closure2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := Closure2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := dV3Phi n hn Λ hΛ A hA
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := hDv3LapseCancellation
  obtain ⟨Ug,hUg,Hg⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  let K := Classical.choose (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)
  let Caux := Classical.choose (RiiOwnerC.riiR3_of_inputs n hn Λ hΛ C0 Cu Cv)
  let B3 := 1+|C0|+|Cv|+|Cr|+|C1|+|Cl|+|C2*(C0⁻¹)^(-1/2:ℝ)|
  let C3r := Caux+26*(1+K)^(4*(n:ℝ))*B3^3
  let B := max 1 (max |C0| (max |Cv| (max |Cr| (max |C1| (max |Cl| (max |C2*(C0⁻¹)^(-1/2:ℝ)|
    (max |C3r| (max |C3*(C0⁻¹)^(-1/2:ℝ)| |CL|))))))))
  let C := 88*(1+K)^(4*(n:ℝ))*B^3
  have hK : 0 < K := (Classical.choose_spec (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)).1
  have hB : 1 ≤ B := le_max_left _ _
  have hC : 0 < C := by
    have hBpos : 0 < B := by linarith only [hB]
    dsimp [C]
    positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Uu,Uv,Ur,U1,U2,Ul,U3,UL,Ug] (by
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
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HC := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have HG := Hg c hc uIn hug Ω r φ hSol hData
  have HS := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have HS' : 0 < C3 ∧ _ := ⟨hC3,HS⟩
  have H := dV4R_of_inputs (n:=n) (hn:=hn) (Λ:=Λ) (hΛ:=hΛ)
    (C0:=C0) (Cu:=Cu) (Cv:=Cv) (C2r:=Cr) (C1φ:=C1) (C2φ:=C2) (C2ℓ:=Cl)
    (C3φ:=C3) (C3ℓ:=CL) (c:=c) (hc:=hc) (uIn:=uIn) (huIn:=huOne)
    (Ω2:=fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p))
    (r:=R) (φ:=fun p => φ (Eiib299.chartW n p)) (Ω2I:=Ω)
    (hSolSource:=HG.1) (hRiiSm:=HG.2) (hRiiC0B:=HC.1) (hRiiC0X:=HC.2)
    (hLapseU:=Hu c hc uIn huu Ω r φ hSol hData hCurve)
    (hLapseV:=Hv c hc uIn huv Ω r φ hSol hData hCurve)
    (hRadiusSecond:=Hr c hc uIn hur Ω r φ hSol hData hCurve)
    (hScalarFirst:=H1 c hc uIn hu1 Ω r φ hSol hData hCurve)
    (hScalarSecond:=H2 c hc uIn hu2 Ω r φ hSol hData hCurve)
    (hLapseSecond:=Hl c hc uIn hul Ω r φ hSol hData hCurve)
    (hDv3Phi:=by simpa only [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,neg_div] using HS')
    (hDv3LapseCancellation:=HL c hc uIn huL Ω r φ hSol hData hCurve)
  exact ⟨H.2.2,H.2.1⟩

end CriticalCollapse.RiiOwnerC.Closure3
