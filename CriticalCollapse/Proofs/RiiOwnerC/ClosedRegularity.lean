module

public import CriticalCollapse.Proofs.RiiOwnerC.ClosedScalarThird
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedLapseThird
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.ActualChart
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.SourceC0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.RegularityNodes

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#mixed-derivative-continuity
and the qualitative clauses of #pure-du-derivative-continuity (L.1776--1819):
all named mixed/pure extensions and the actual one-sided C3/C4/C3 solution.
Every complete source predecessor is instantiated on the same fields;
no higher jet, trace, cancellation, smoothness or curve datum is assumed. -/
theorem regionII_regularity (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialV R (partialV R (fun p => Real.log (O p))))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialV R (partialV R ρ)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialV R (partialV R (partialV R ρ)))) R)) ∧
      (let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    (∀ f ∈ ({Φ, fun p => Real.log (O p)} : Set (ℝ × ℝ → ℝ)),
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F (partialU R (partialU R f)) R) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
        EqOn F (partialU R (partialU R (partialV R f))) R) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
        EqOn F (partialU R (partialU R (partialU R f))) R)) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialU R ρ))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialU R (partialV R ρ)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialU R (partialU R ρ)))) R)) ∧
      (∃ O' ρ' Φ' : ℝ × ℝ → ℝ,
      EqOn O' O (regionIIV n c Λ uIn) ∧
      EqOn ρ' ρ (regionIIV n c Λ uIn) ∧
      EqOn Φ' Φ (regionIIV n c Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (regionIIV n c Λ uIn ∪ coneC0Minus uIn) O' ρ' Φ') := by
  obtain ⟨A,hA,UD,hUD,HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Closure3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨US,hUS,CS,hCS,HS⟩ := mainPropositionRegionII_dV3Phi n hn Λ hΛ
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := mainPropositionRegionII_dV3LapseCancellation n hn Λ hΛ
  obtain ⟨UG,hUG,HG⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [UD,U0,US,UL,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData ρ O Φ
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hCurve := HD c hc uIn huD Ω r φ hSol hData
  have hC0B := (H0 c hc uIn hu0 Ω r φ hSol hData hCurve).1
  have hSmooth := HG c hc uIn huG Ω r φ hSol hData
  have hS := HS c hc uIn huS Ω r φ hSol hData
  have hL := HL c hc uIn huL Ω r φ hSol hData
  exact ⟨mixedDerivativeContinuity_of_sourceTopNodes n hn Λ C0 CS CL hΛ c hc uIn
      O ρ Φ hSmooth.1 hSmooth.2 hC0B ⟨hCS,by simpa only [← Real.rpow_natCast,(Nat.cast_sub (by omega : 3 ≤ n)),
        (Nat.cast_sub (by omega : 2 ≤ n)),Nat.cast_ofNat] using hS⟩ hL,
    pureDuDerivativeContinuity_of_sourceTopNodes n hn Λ C0 CS CL hΛ c hc uIn
      O ρ Φ hSmooth.1 hSmooth.2 hC0B ⟨hCS,by simpa only [← Real.rpow_natCast,(Nat.cast_sub (by omega : 3 ≤ n)),
        (Nat.cast_sub (by omega : 2 ≤ n)),Nat.cast_ofNat] using hS⟩ hL,
    extensionToC0Minus_of_sourceTopNodes n hn Λ C0 CS CL hΛ c hc uIn
      O ρ Φ hSmooth.1 hSmooth.2 hC0B ⟨hCS,by simpa only [← Real.rpow_natCast,(Nat.cast_sub (by omega : 3 ≤ n)),
        (Nat.cast_sub (by omega : 2 ≤ n)),Nat.cast_ofNat] using hS⟩ hL⟩

end CriticalCollapse.RiiOwnerC
