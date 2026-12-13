module

public import CriticalCollapse.Proofs.RiiOwnerB.GlobalBootstrapData
public import CriticalCollapse.Proofs.RiiOwnerA.GlobalFinalBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Radius asymptotic used in arXiv v1 L.1860: the actual source fields
satisfy r=|u|/2+O(|u|^(c²+2)). The full final bootstrap theorem is
instantiated internally before projecting this coefficient-cancellation input. -/
theorem actual_radius_error (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      ∀ p ∈ regionIIV n c Λ uIn,
        |r (Eiib299.chartW n p)-|p.1|/2| ≤ C*|p.1|^(c^2+2) := by
  obtain ⟨UG,hUG,HG⟩ := RiiOwnerB.globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨UF,hUF,C,hC,HF⟩ := RiiOwnerA.riiBc_global_final_bounds n hn Λ hΛ A hA
  refine ⟨min UG UF,lt_min hUG hUF,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve p hp
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,min_le_left UG UF],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,min_le_right UG UF],huIn.2⟩
  obtain ⟨hRI,_,_,hcurve,hhalf⟩ := HG c hc uIn huG Ω r φ hSol hData hCurve
  have hraw : Eiib299.chartW n p ∈ regionII c Λ uIn := by
    rcases hp with ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le] using hz
  have H := HF c hc uIn huF Ω r φ hRI hCurve hSol hcurve
    (fun i q hq => hhalf q hq i) _ hraw
  have hpneg : p.1 < 0 := hraw.2.1
  simpa only [Eiib299.chartW,abs_of_neg hpneg,neg_div,sub_neg_eq_add] using H.2.2.2.1

end CriticalCollapse.B0ChainARecovery.Prio3
