module

public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set

/-- Radius remainder at arXiv v1 L.1663, on the caller's actual Region II
chart. The complete bootstrap continuation is instantiated internally and
its uniqueness identifies the radius with the caller's solution. -/
theorem radiusError_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      ∀ p ∈ regionIIV n c Λ uIn,
        |r (Eiib299.chartW n p)-|p.1|/2| ≤ C*|p.1|^(c^2+2) := by
  obtain ⟨UB,hUB,C,hC,HB⟩ := RiiOwnerB.bootstrapClosureII_of_regionIData n hn Λ hΛ A hA
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UD,hUD,HD⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min UB (min UR UD)
  refine ⟨U,lt_min hUB (lt_min hUR hUD),C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,min_le_left UB (min UR UD)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,min_le_right UB (min UR UD),min_le_left UR UD],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,min_le_right UB (min UR UD),min_le_right UR UD],huIn.2⟩
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hRID : regionI c Λ uIn ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
      (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hRI := HR c hc uIn huR D Ω r φ hRID hSol
  have hDataRI := RiiOwnerB.centerData_restrict hSol hRI.2.1 hRID hData
  obtain ⟨O,R,F,_,_,_,_,_,hUnique,hFinal⟩ := HB c hc uIn huB Ω r φ hRI hDataRI hCurve
  have er := (hUnique Ω r φ hSol hData).2.1
  intro p hp
  rcases hp with ⟨q,hq,rfl⟩
  have he : Eiib299.chartW n (q.1,coordV n q.2)=q := by
    apply Prod.ext
    · rfl
    · simpa only [Eiib299.chartW] using SmallB151.negPow_coordV (by omega : 1 ≤ n) hq.2.2.2.le
  have hqD : q ∈ D := by
    change q ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    rw [← HD c hc uIn huD]
    exact Or.inr hq
  rw [he,← er hqD]
  simpa only [abs_of_neg hq.2.1,neg_div,sub_neg_eq_add] using (hFinal q hq).2.2.2.1

end CriticalCollapse.B0ChainARecovery.Prio4
