module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedActualSource
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedActualExtension
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CurveExact
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.LapseRecovery

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set RiiOwnerC

/-- Quantitative and extension clauses of graph node
P:main-proposition-region-ii#dV3-lapse-cancellation (arXiv v1 L.1872).
Every actual-field source bound, trace and integral extension is proved
internally. The literal Theta clauses are supplied separately. -/
theorem lapseThird_actual_estimate (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      (∀ p ∈ P, |partialV P (partialV P (partialV P (fun q => Real.log (O q)))) p| ≤
        C*(|p.1|^(3*c^2+3)+|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)+
          |p.2|^((n:ℝ)-3)*|p.1|^(-1/2:ℝ))) ∧
      ∃ L : ℝ × ℝ → ℝ, ContinuousOn L (P ∪ coneC0Minus uIn) ∧
        EqOn L (partialV P (partialV P (partialV P (fun q => Real.log (O q))))) P := by
  obtain ⟨Ub,hUb,Cb,hCb,Hb⟩ := combinedThird_actual_source n hn Λ hΛ A hA
  obtain ⟨Ue,hUe,He⟩ := combinedThird_actual_extension n hn Λ hΛ A hA
  obtain ⟨Ut,hUt,Ct,hCt,Ht⟩ := lapseThird_combined_trace n hn Λ hΛ A hA
  obtain ⟨Us,hUs,Cs,hCs,Hs⟩ := dV3Phi n hn Λ hΛ A hA
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := RiiOwnerB.riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Prio2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨k,hk,Hk⟩ := matching_curve_exact n hn Λ hΛ
  let S := Cs*(1/4:ℝ)^(-1/2:ℝ)
  let C := Ct+Cb*(17+8/k)+2*S
  have hS : 0 < S := by dsimp [S]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,Ub,Ue,Ut,Us,U0,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P O
  let R : ℝ × ℝ → ℝ := fun q => r (Eiib299.chartW n q)
  let Φ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q)
  have hub : uIn ∈ Ico (-Ub) 0 := ⟨by linarith [huIn.1,HU Ub (by simp)],huIn.2⟩
  have hb := Hb c hc uIn hub Ω r φ hSol hData hCurve
  have hue : uIn ∈ Ico (-Ue) 0 := ⟨by linarith [huIn.1,HU Ue (by simp)],huIn.2⟩
  have he := He c hc uIn hue Ω r φ hSol hData hCurve
  have hut : uIn ∈ Ico (-Ut) 0 := ⟨by linarith [huIn.1,HU Ut (by simp)],huIn.2⟩
  have ht := Ht c hc uIn hut Ω r φ hSol hData hCurve
  have hus : uIn ∈ Ico (-Us) 0 := ⟨by linarith [huIn.1,HU Us (by simp)],huIn.2⟩
  have hs := Hs c hc uIn hus Ω r φ hSol hData hCurve
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have h0 := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have hg := Hg c hc uIn hug Ω r φ hSol hData
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩; exact ⟨z,Or.inr hz,rfl⟩
  have h4 := Model2.isDoubleNullSolution_mono (solution_all_orders hg.1 hg.2 4 (by norm_num))
    hsub (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hcurve : ∀ p ∈ P, |p.2|=k*|uCurve c Λ (-|p.2|^(2*n))|^((6*(n:ℝ)-1)/(4*(n:ℝ)^2)) := by
    intro p hp
    exact (Hk c hc p.2 ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2).2
  obtain ⟨G,hG,eG⟩ := he
  have hrec := combinedThird_recovery hn hc hΛ huOne hk hCb.le hCt.le h4 hG eG hb hcurve ht.1
  obtain ⟨F,hF,eF⟩ := hrec.2
  obtain ⟨H,hH,eH⟩ := hs.2
  apply lapseThird_uncombine hn hc hΛ huOne (by positivity) hS.le h4 hF hH eF eH hrec.1
  intro p hp
  have hX : 0 < |p.1| := abs_pos.mpr
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1.ne
  have hlo : (1/4:ℝ)*|p.1| ≤ R p := by
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using (h0.1.1 p hp).1.1
  exact combinedThird_unweight_third hX (by norm_num : (0:ℝ)<1/4) hlo (hs.1 p hp).2

end CriticalCollapse.B0ChainARecovery.Prio3
