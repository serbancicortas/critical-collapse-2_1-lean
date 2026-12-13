module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.CombinedFieldCalculus
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.ScalarThirdClosed
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.RadiusThird

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure3
open Set RiiOwnerC

/-- Actual-source joint extension of the cancelled transport source at
arXiv v1 L.1872. All lower and third-jet extensions are instantiated internally
on the same fields; no extension or higher regularity is a source premise. -/
theorem combinedThird_actual_extension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (P ∪ coneC0Minus uIn) ∧
        EqOn G (partialU P ((partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q))) P := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := RiiOwnerB.riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := Closure2.duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Closure2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := Closure2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Closure2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Closure2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Closure2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Closure2.mainPropositionRegionII_rThirdDerivatives n hn Λ hΛ A hA
  obtain ⟨Us,hUs,Cs,hCs,Hs⟩ := dV3Phi n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [U0,Ud,Uv,Ul,Ur,U1,U2,U3,Us,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P O Φ
  let R : ℝ × ℝ → ℝ := fun q => r (Eiib299.chartW n q)
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have h0 := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have hd := Hd c hc uIn hud Ω r φ hSol hData hCurve
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hv := Hv c hc uIn huv Ω r φ hSol hData hCurve
  have hul : uIn ∈ Ico (-Ul) 0 := ⟨by linarith [huIn.1,HU Ul (by simp)],huIn.2⟩
  have hl := Hl c hc uIn hul Ω r φ hSol hData hCurve
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have hr := Hr c hc uIn hur Ω r φ hSol hData hCurve
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have h1 := H1 c hc uIn hu1 Ω r φ hSol hData hCurve
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have h2 := H2 c hc uIn hu2 Ω r φ hSol hData hCurve
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have h3 := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have hus : uIn ∈ Ico (-Us) 0 := ⟨by linarith [huIn.1,HU Us (by simp)],huIn.2⟩
  have hs := Hs c hc uIn hus Ω r φ hSol hData hCurve
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have hg := Hg c hc uIn hug Ω r φ hSol hData
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩; exact ⟨z,Or.inr hz,rfl⟩
  have h4 := Model2.isDoubleNullSolution_mono (solution_all_orders hg.1 hg.2 4 (by norm_num))
    hsub (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  obtain ⟨R0,Ru,hR,eR,hRu,eRu,bR⟩ := h0.1.2
  obtain ⟨_,G0,Rv,W0,Ruv,_,_,_,_,_,_,hRv,eRv,_,hW,eW,_,hRuv,eRuv,_⟩ := h0.2
  obtain ⟨Rvv,_,hRvv,_,eRvv,_⟩ := hr.2.2
  obtain ⟨_,Ruvv,Rvvv,_,hRuvv,hRvvv,_,eRuvv,eRvvv⟩ := h3.2.2
  obtain ⟨Pu,hPu,ePu,_⟩ := hd.2.2
  obtain ⟨Pv,Puv,hPv,hPuv,ePv,ePuv⟩ := h1.2.2
  obtain ⟨Pvv,Puvv,hPvv,hPuvv,ePvv,ePuvv⟩ := h2.2.2.2
  obtain ⟨Pvvv,hPvvv,ePvvv⟩ := hs.2
  obtain ⟨Lv,hLv,eLv⟩ := hv.2.2.2
  obtain ⟨_,Lvv,_,hLvv,_,eLvv⟩ := hl.2.2
  have hRpos : ∀ p ∈ P ∪ coneC0Minus uIn, R0 p ≠ 0 :=
    fun p hp => (bR p hp).2.2.1.ne'
  have eO : EqOn (fun p => (W0 p)^2) O P := by
    intro p hp
    change (W0 p)^2=O p
    rw [eW hp,Real.sq_sqrt (h4.2.2.2.2.2.1 p hp).le]
  exact combinedThird_source_extension h4 (RiiOwnerB.regionIIV_calculus hn hc hΛ).2
    subset_union_left hR hRu hRv hRuv hRvv hRuvv hRvvv hPu hPv hPuv hPvv hPuvv hPvvv
    (hW.pow 2) hLv hLvv hRpos eR eRu eRv eRuv eRvv eRuvv eRvvv
    ePu ePv ePuv ePvv ePuvv ePvvv eO eLv eLvv

end CriticalCollapse.RiiOwnerC.Closure3
