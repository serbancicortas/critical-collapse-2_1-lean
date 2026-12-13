module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.RadiusError
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceC0Contracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.EarlierContracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedCoefficient

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set

/-- Actual small top coefficient in the cancelled third-lapse transport
at arXiv v1 L.1860. The scalar and radius leading terms cancel internally;
no error estimate is assumed. Standing A precedes U,C and both signs. -/
theorem smallLapseCoefficient_of_centerData (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let R := fun p => r (Eiib299.chartW n p)
      let Φ := fun p => φ (Eiib299.chartW n p)
      ∀ p ∈ P, |partialU P Φ p+c*partialU P R p/R p| ≤ C*|p.1|^(1-alphaC c) := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Prio3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := Prio2.duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := radiusError_of_centerData n hn Λ hΛ A hA
  let C := Cd+C0*(C0+Cr)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Ud,Ur] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P R Φ p hp
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have h0 := (H0 c hc uIn hu0 Ω r φ hSol hData hCurve).1
  have hd := Hd c hc uIn hud Ω r φ hSol hData hCurve
  have hr := Hr c hc uIn hur Ω r φ hSol hData hCurve p hp
  have hp' := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  have hX : 0 < |p.1| := abs_pos.mpr hp'.2.1.ne
  have hX1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp'.2.1]
    linarith [hp'.1,huIn.1,HU 1 (by simp)]
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.2 ⟨by nlinarith only [hcB.2.1],by nlinarith only [hcB.2.1]⟩
  have hα := SmallB151.two_sub_alphaC_mem n hn c hc
  have he : 2-alphaC c-1=1-alphaC c := by ring
  have H := Prio3.combinedThird_smallCoefficient hX hX1 (inv_pos.mpr hC0)
    hCr.le hC0.le hCd.le hcn (q:=c^2) (β:=2-alphaC c)
    (by unfold alphaC; nlinarith only [hcB.1,sq_nonneg (c^2-3/4)])
    (by linarith only [hα.2]) (h0.2.1 p hp).1.1 hr (h0.2.1 p hp).2.2.2.2.1
    (by simpa only [he] using hd.2.1 p hp)
  simpa only [C,inv_inv,he] using H

end CriticalCollapse.B0ChainARecovery.Prio4
