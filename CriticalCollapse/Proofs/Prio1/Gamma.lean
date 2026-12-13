module

public import CriticalCollapse.Proofs.Prio1.DvPhi
public import CriticalCollapse.Proofs.RiiOwnerB.GammaSource

@[expose] public section

namespace CriticalCollapse.Prio1

open Set RiiOwnerB

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the gamma clause for the actual
source solution, including its positive joint limit and both comparison
bounds on the closed region. Full C0B and pointwise scalar source estimates
are proved and instantiated internally. The outgoing-radius limit remains
separate. -/
theorem gammaExtension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C₀ > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      (∀ p ∈ regionII c Λ uIn,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
        RiiOwnerA.bootstrapQII n c Λ D (regionIIV n c Λ uIn) Ω2 r φ φa 0 p ≤ 1) →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ)-1)) * Ω2 (Eiib299.chartW n p)
    ∃ Γ₀ : ℝ × ℝ → ℝ,
      ContinuousOn Γ₀ (P ∪ coneC0Minus uIn) ∧
      EqOn Γ₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < Γ₀ p) ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ Γ₀ p ∧
        Γ₀ p ≤ C₀ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_sourceBootstrap n hn Λ hΛ A hA
  obtain ⟨UV,hUV,Cφ,hCφ,HV⟩ := riiDvphiB n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UV,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C0,hC0,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P R O
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1,HU UV (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HB := HC c hc uIn huC Ω2 r φ hSol hCurve hA34
  have Hφ := HV c hc uIn huV Ω2 r φ hSol hCurve hA34 hA1
  obtain ⟨_,hRII,_⟩ := HG c hc uIn huG Ω2 r φ hSol
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  exact riiC0X_gamma_of_inputs hn hc hΛ hu1 hC0 hCφ O R
    (fun p => φ (Eiib299.chartW n p)) hchart HB Hφ

end CriticalCollapse.Prio1
