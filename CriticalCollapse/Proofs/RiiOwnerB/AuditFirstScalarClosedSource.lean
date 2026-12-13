module

public import CriticalCollapse.Proofs.RiiOwnerB.C0FinalSource

public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarSource
public import CriticalCollapse.Proofs.RiiOwnerB.CurveDataRestriction

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1752–1759): the literal integral formula, both estimates and both
joint extensions for the actual source solution, at common U,B before
both signs. Every full named predecessor is instantiated internally. -/
theorem dVPhiFirstDerivatives_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ B > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P,
        Real.sqrt (R p) * partialV P Φ p =
          Real.sqrt (R (uCurve c Λ (-|p.2| ^ (2 * n)), p.2)) *
            partialV P Φ (uCurve c Λ (-|p.2| ^ (2 * n)), p.2) -
          ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
            (1 / (2 * Real.sqrt (R (t, p.2)))) * partialV P R (t, p.2) * partialU P Φ (t, p.2)) ∧
      (∀ p ∈ P,
        |partialV P Φ p| ≤
          B * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |partialU P (partialV P Φ) p| ≤ B *
          (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2))) ∧
      ∃ B₀ H₀ : ℝ × ℝ → ℝ,
        ContinuousOn B₀ (P ∪ coneC0Minus uIn) ∧ EqOn B₀ (partialV P Φ) P ∧
        ContinuousOn H₀ (P ∪ coneC0Minus uIn) ∧ EqOn H₀ (partialU P (partialV P Φ)) P := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨B,hB,HB⟩ := dVPhiFirstDerivatives_of_inputs n hn Λ hΛ A hA C0 P0 hC0 hP0
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UD,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,B,hB,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R Φ
  let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have HDu := HD c hc uIn huD Ω2 r φ hSol hData hCurve
  have HCF := c0EstimatesII_of_inputs n Λ C0 hC0 c uIn O R H0.1 H0.2
  obtain ⟨hRI,_,hRII,hcurve,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hq.2.1)⟩
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hCRI : curveC c Λ uIn ⊆ regionI c Λ uIn := by
    intro q hq
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hq
    exact ⟨hu.1,hu.2,by rw [hv]; exact (hcurve q.1 hu).le,hv.le⟩
  have hCRII : curveC c Λ uIn ⊆ regionII c Λ uIn := by
    intro q hq
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hq
    exact ⟨hu.1,hu.2,hv.symm.le,by rw [hv]; exact Riixi300.xi_vCurve_neg_of_neg hcne hΛ hu.2⟩
  have hCurveD := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 hRID hCRI hCurve
  have hCurveRII := curveData_restrict hSol hRII.2.1 hRIIData hCRII hCurveD
  exact HB c hc uIn hu1 Ω2 r φ hRII hCurveRII H0.1 HDu HCF.2

end CriticalCollapse.RiiOwnerB.AuditFix
