module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseCancelledIntegral
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTraceExtension
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseReconstruction

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set DoubleNull RiiOwnerC

/-- Quantitative and continuous third-lapse conclusions at arXiv v1 L.1872,
proved directly from the actual cancelled transport. Every analytic input
is instantiated internally, with standing A universal. This export does
not claim the separate asymptotic-size and blow-up clauses of the graph node. -/
theorem lapseThird_bounds_and_extension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let O := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialV P (partialV P (partialV P (fun q => Real.log (O q))))) P) ∧
      (∀ p ∈ P, |partialV P (partialV P (partialV P (fun q => Real.log (O q)))) p| ≤
        C*(|p.1|^(3*c^2+3)+|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)+
          |p.2|^((n:ℝ)-3)*|p.1|^(-1/2:ℝ))) := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := lapseThird_cancelledIntegral n hn Λ hΛ A hA
  obtain ⟨UT,hUT,CT,hCT,HT⟩ := Prio3.lapseThird_combined_trace n hn Λ hΛ A hA
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Prio3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Prio3.dV3Phi n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Prio2.actual_chart_smooth n hn Λ hΛ
  let CP := C3*(C0⁻¹)^(-1/2:ℝ)
  have hCP : 0 < CP := by dsimp [CP]; positivity
  let C := CT+CI+2*CP
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UI,UT,U0,U3,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P O
  let R := fun p => r (Eiib299.chartW n p)
  let Φ := fun p => φ (Eiib299.chartW n p)
  let J := fun q => Real.log (O q)+2*c*Φ q
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,HU UI (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have EI := HI c hc uIn huI Ω r φ hSol hData hCurve
  have ET := HT c hc uIn huT Ω r φ hSol hData hCurve
  have E0 := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have E3 := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have EG := Hg c hc uIn hug Ω r φ hSol hData
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨q,Or.inr hq,rfl⟩
  have hP := Model2.isDoubleNullSolution_mono
    (solution_all_orders EG.1 EG.2 4 (by norm_num)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hl : ContDiffOn ℝ 4 (fun q => Real.log (O q)) P :=
    hP.2.2.1.log (fun q hq => (hP.2.2.2.2.2.1 q hq).ne')
  have hlin (p : ℝ × ℝ) (hp : p ∈ P) :=
    Prio3.outgoingJet_linear hP.2.1 (hl.of_le (by norm_num))
      (hP.2.2.2.2.1.of_le (by norm_num)) (2*c) (k:=3) hp
  have hrec (p : ℝ × ℝ) (hp : p ∈ P) :=
    combinedThird_horizontal_integral (c:=c) hP
      (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1
      (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).2
  have hgeom := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).2
  constructor
  · obtain ⟨T,hTc,eT,_⟩ := ET.2
    obtain ⟨I,hIc,eI⟩ := EI.2
    obtain ⟨F,hFc,eF⟩ := E3.2
    refine ⟨fun p => T p+I p-2*c*F p,(hTc.add hIc).sub (hFc.const_mul (2*c)),?_⟩
    intro p hp
    dsimp only
    rw [eT hp,eI hp,eF hp]
    have H := hlin p hp
    have H' := hrec p hp
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at H H' ⊢
    linarith only [H,H']
  · intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,_⟩ := hgeom c hc uIn huOne p hp
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hcHi : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
    have hcn : |c| ≤ 1 := abs_le.2 ⟨by nlinarith only [hcHi],by nlinarith only [hcHi]⟩
    have HE := hlin p hp
    have HR := hrec p hp
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at HE HR
    have H := thirdLapse_reconstruction_bound hX hX1 hY.le hm (hmX.trans hX1)
      (sq_nonneg c) (inv_pos.mpr hC0) hCT.le hCI.le hC3.le hcn
      (E0.1.2.1 p hp).1.1 HE HR (ET.1 p hp) (EI.1 p hp) (E3.1 p hp).2
    simpa only [C,CP] using H

end CriticalCollapse.B0ChainARecovery.Prio4
