module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.SourceC0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarCorrectionSource
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.EarlierContracts

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure3
open Set MeasureTheory Filter Topology RiiOwnerC

/-- Actual lower-jet contribution to P:main-proposition-region-ii#dV3-phi
(arXiv v1 L.1846). All lower source exports are instantiated internally on the
caller's fields, giving the correction bound and continuous extension with
one coefficient before both signs, time and fields. Standing A is universal.
This is a correction contribution, not a full-node claim. -/
theorem scalarThird_correction_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let R := regionIIV n c Λ uIn
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let g := fun p => (ρ p)^(-1/2:ℝ)*partialV R ρ p*partialV R (partialV R Φ) p +
        ((1/2:ℝ)*(ρ p)^(-1/2:ℝ)*partialV R (partialV R ρ) p -
          (1/4:ℝ)*(ρ p)^(-3/2:ℝ)*(partialV R ρ p)^2)*partialV R Φ p
      (∀ p ∈ R,
        |g p| ≤ C*(|p.1|^(3*c^2+7/2)+|p.2|^(2*(n:ℝ)-3)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ) +
          |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
      ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (R ∪ coneC0Minus uIn) ∧ EqOn G g R := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨UR,hUR,C2r,hC2r,HR⟩ := Closure2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1φ,hC1φ,H1⟩ := Closure2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2φ,hC2φ,H2⟩ := Closure2.scalarSecond_contract n hn Λ hΛ A hA
  let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
  let B := 1+|C0|+|(C0⁻¹)^(-1/2:ℝ)|+|(C0⁻¹)^(-3/2:ℝ)|+
    |C2r|+|C1φ|+|C2φ*(C0⁻¹)^(-1/2:ℝ)|
  let C := B^4*18*(1+K)^(6*(n:ℝ))
  have hK := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).1
  have hC : 0 < C := by dsimp [C,B]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UR,U1,U2] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve R ρ Φ g
  have huIn1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  obtain ⟨hRiiC0B,hRiiC0X⟩ := HC c hc uIn huC Ω r φ hSol hData hCurve
  exact (scalarThird_correction_of_sourceInputs n hn Λ hΛ C0 C1φ C2r C2φ
    c hc uIn huIn1 (fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p))
    ρ Φ hRiiC0B hRiiC0X
    (HR c hc uIn huR Ω r φ hSol hData hCurve)
    (H1 c hc uIn hu1 Ω r φ hSol hData hCurve)
    (H2 c hc uIn hu2 Ω r φ hSol hData hCurve)).2

end CriticalCollapse.RiiOwnerC.Closure3
