module

public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section
namespace CriticalCollapse.Cext206
open Set Bnc181

/-- Source class C^{2,1}(K),: C² on the
closed domain with its within-domain second derivative Lipschitz on K. -/
def C21On (K : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f K ∧
    ∃ C : NNReal, LipschitzOnWith C (iteratedFDerivWithin ℝ 2 f K) K

/-- Source class 𝒦,: a C^{2,1} triple,
positive lapse, and all five equations on the closed set, including the
multiplied scalar equation at the centre. No derived centre data is added. -/
def MemClassK (Λ : ℝ) (K : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) : Prop :=
  C21On K Ω ∧ C21On K r ∧ C21On K φ ∧
    (∀ p ∈ K, 0 < Ω p) ∧ ∀ p ∈ K, Model2.DoubleNullSystemAt Λ K Ω r φ p

/-- Graph node BN-17, BNC-03 bridge:
source class 𝒦 automatically has r ∈ C³ and is a frozen C² solution.
Domain differentiability and mixed-partial typing follow from its geometry. -/
theorem bn17_solution_of_classK {Λ u₁ uS X₂ : ℝ} (hu : u₁ < uS) (hX : uS < X₂)
    {Ω r φ : ℝ × ℝ → ℝ} (h : MemClassK Λ (bnc04Domain u₁ uS X₂) Ω r φ) :
    IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω r φ := by
  exact Model2.bnc03_isDoubleNullSolution_two (bn17_uniqueDiff hu hX)
    (bn17_mem_closure_interior hu hX) h.1.1 h.2.1.1 h.2.2.1.1 h.2.2.2.1
    (fun p hp => Model2.doubleNullSystemAt_iff.mp (h.2.2.2.2 p hp))

/-- Graph node BN-17 (corrected proof
): two source-class 𝒦 solutions on the mixed
closed domain with positive outgoing radius derivative, the same smooth
centre datum and identical top-edge fields coincide throughout K. -/
theorem bn17 {Λ uIn u₁ uS X₂ : ℝ} (hΛ : Λ < 0) (hin : uIn ≤ u₁)
    (hu : u₁ < uS) (hS : uS < 0) (hX : uS < X₂)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Icc u₁ uS))
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemClassK Λ (bnc04Domain u₁ uS X₂) Ω₁ r₁ φ₁)
    (h₂ : MemClassK Λ (bnc04Domain u₁ uS X₂) Ω₂ r₂ φ₂)
    (hξ₁ : ∀ p ∈ bnc04Domain u₁ uS X₂, 0 < partialV (bnc04Domain u₁ uS X₂) r₁ p)
    (hξ₂ : ∀ p ∈ bnc04Domain u₁ uS X₂, 0 < partialV (bnc04Domain u₁ uS X₂) r₂ p)
    (hc₁ : ∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r₁ p = 0 ∧
      partialV (bnc04Domain u₁ uS X₂) r₁ p = 1/2 ∧ Ω₁ p = 1 ∧ φ₁ p = a p.1)
    (hc₂ : ∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r₂ p = 0 ∧
      partialV (bnc04Domain u₁ uS X₂) r₂ p = 1/2 ∧ Ω₂ p = 1 ∧ φ₂ p = a p.1)
    (hE : ∀ v ∈ Icc uS X₂,
      Ω₁ (uS,v) = Ω₂ (uS,v) ∧ r₁ (uS,v) = r₂ (uS,v) ∧ φ₁ (uS,v) = φ₂ (uS,v)) :
    EqOn Ω₁ Ω₂ (bnc04Domain u₁ uS X₂) ∧
      EqOn r₁ r₂ (bnc04Domain u₁ uS X₂) ∧
      EqOn φ₁ φ₂ (bnc04Domain u₁ uS X₂) := by
  exact bnc04 hΛ hin hu hS hX ha (bn17_solution_of_classK hu hX h₁)
    (bn17_solution_of_classK hu hX h₂) hξ₁ hξ₂ hc₁ hc₂ hE

end CriticalCollapse.Cext206
