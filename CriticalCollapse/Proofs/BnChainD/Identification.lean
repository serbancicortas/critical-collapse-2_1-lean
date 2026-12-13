module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.Model2.BNC03
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-06, identification step: a limit in the actual classical C² model class with the
same centre datum and top trace coincides with the fixed backward
solution on the entire closed polygon, including the vertex.
The actual comparison-class inputs are displayed; this helper does
not assert that a fragment is a full BN-05 or BNC-02 export. -/
theorem bnc06_limit_identification {Λ uIn u₀ X : ℝ}
    (hΛ : Λ < 0) (hu : uIn < u₀) (hu₀ : u₀ < 0) (hX : u₀ < X)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Icc uIn u₀))
    {Ω r φ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hQ : IsDoubleNullSolution 2 Λ (Bnc181.bnc04Domain uIn u₀ X) Ω r φ)
    (hB : IsDoubleNullSolution 2 Λ (Bnc181.bnc04Domain uIn u₀ X) Ω₀ r₀ φ₀)
    (hξQ : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X,
      0 < partialV (Bnc181.bnc04Domain uIn u₀ X) r p)
    (hξB : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X,
      0 < partialV (Bnc181.bnc04Domain uIn u₀ X) r₀ p)
    (hcQ : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X ∩ centerLine,
      r p = 0 ∧ partialV (Bnc181.bnc04Domain uIn u₀ X) r p = 1/2 ∧
        Ω p = 1 ∧ φ p = a p.1)
    (hcB : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X ∩ centerLine,
      r₀ p = 0 ∧ partialV (Bnc181.bnc04Domain uIn u₀ X) r₀ p = 1/2 ∧
        Ω₀ p = 1 ∧ φ₀ p = a p.1)
    (hedge : ∀ ξ ∈ Icc u₀ X,
      Ω (u₀,ξ) = Ω₀ (u₀,ξ) ∧ r (u₀,ξ) = r₀ (u₀,ξ) ∧ φ (u₀,ξ) = φ₀ (u₀,ξ)) :
    EqOn Ω Ω₀ (Bnc181.bnc04Domain uIn u₀ X) ∧
      EqOn r r₀ (Bnc181.bnc04Domain uIn u₀ X) ∧
      EqOn φ φ₀ (Bnc181.bnc04Domain uIn u₀ X) :=
  Bnc181.bnc04 hΛ le_rfl hu hu₀ hX ha hQ hB hξQ hξB hcQ hcB hedge

/-- Graph node BNC-06, identification in the source limit class
: the limit initially has only C²
regularity for all three fields. Landed BNC-03 derives the additional
radius derivative from its equations, supplying precisely the
frozen C² solution carrier required by landed BNC-04. -/
theorem bnc06_classK_identification {Λ uIn u₀ X : ℝ}
    (hΛ : Λ < 0) (hu : uIn < u₀) (hu₀ : u₀ < 0) (hX : u₀ < X)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Icc uIn u₀))
    {Ω r φ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hK : UniqueDiffOn ℝ (Bnc181.bnc04Domain uIn u₀ X))
    (hacc : Bnc181.bnc04Domain uIn u₀ X ⊆ closure (interior (Bnc181.bnc04Domain uIn u₀ X)))
    (hΩ : ContDiffOn ℝ 2 Ω (Bnc181.bnc04Domain uIn u₀ X))
    (hr : ContDiffOn ℝ 2 r (Bnc181.bnc04Domain uIn u₀ X))
    (hφ : ContDiffOn ℝ 2 φ (Bnc181.bnc04Domain uIn u₀ X))
    (hpos : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X, 0 < Ω p)
    (heq : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X,
      2*r p*partialU (Bnc181.bnc04Domain uIn u₀ X)
        (partialV (Bnc181.bnc04Domain uIn u₀ X) φ) p =
        -(partialU (Bnc181.bnc04Domain uIn u₀ X) r p *
          partialV (Bnc181.bnc04Domain uIn u₀ X) φ p)-
        partialV (Bnc181.bnc04Domain uIn u₀ X) r p *
          partialU (Bnc181.bnc04Domain uIn u₀ X) φ p ∧
      2*partialU (Bnc181.bnc04Domain uIn u₀ X)
        (partialV (Bnc181.bnc04Domain uIn u₀ X) r) p = Λ*Ω p*r p ∧
      2*partialU (Bnc181.bnc04Domain uIn u₀ X)
        (partialV (Bnc181.bnc04Domain uIn u₀ X) (fun q => Real.log (Ω q))) p =
        -2*partialU (Bnc181.bnc04Domain uIn u₀ X) φ p *
          partialV (Bnc181.bnc04Domain uIn u₀ X) φ p+Λ*Ω p ∧
      partialU (Bnc181.bnc04Domain uIn u₀ X)
        (fun q => (Ω q)⁻¹*partialU (Bnc181.bnc04Domain uIn u₀ X) r q) p =
        -((Ω p)⁻¹*r p*partialU (Bnc181.bnc04Domain uIn u₀ X) φ p^2) ∧
      partialV (Bnc181.bnc04Domain uIn u₀ X)
        (fun q => (Ω q)⁻¹*partialV (Bnc181.bnc04Domain uIn u₀ X) r q) p =
        -((Ω p)⁻¹*r p*partialV (Bnc181.bnc04Domain uIn u₀ X) φ p^2))
    (hB : IsDoubleNullSolution 2 Λ (Bnc181.bnc04Domain uIn u₀ X) Ω₀ r₀ φ₀)
    (hξQ : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X,
      0 < partialV (Bnc181.bnc04Domain uIn u₀ X) r p)
    (hξB : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X,
      0 < partialV (Bnc181.bnc04Domain uIn u₀ X) r₀ p)
    (hcQ : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X ∩ centerLine,
      r p = 0 ∧ partialV (Bnc181.bnc04Domain uIn u₀ X) r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1)
    (hcB : ∀ p ∈ Bnc181.bnc04Domain uIn u₀ X ∩ centerLine,
      r₀ p = 0 ∧ partialV (Bnc181.bnc04Domain uIn u₀ X) r₀ p = 1/2 ∧ Ω₀ p = 1 ∧ φ₀ p = a p.1)
    (hedge : ∀ ξ ∈ Icc u₀ X,
      Ω (u₀,ξ)=Ω₀ (u₀,ξ) ∧ r (u₀,ξ)=r₀ (u₀,ξ) ∧ φ (u₀,ξ)=φ₀ (u₀,ξ)) :
    EqOn Ω Ω₀ (Bnc181.bnc04Domain uIn u₀ X) ∧
      EqOn r r₀ (Bnc181.bnc04Domain uIn u₀ X) ∧
      EqOn φ φ₀ (Bnc181.bnc04Domain uIn u₀ X) := by
  have hQ := Model2.bnc03_isDoubleNullSolution_two hK hacc hΩ hr hφ hpos heq
  exact bnc06_limit_identification hΛ hu hu₀ hX ha hQ hB hξQ hξB hcQ hcB hedge

/-- Graph node BNC-06, whole-sequence argument: if every subsequence has a further subsequence with the same
limit, the original sequence converges to that limit. This applies
to each compact set's C² jet carrier after model-level identification. -/
theorem bnc06_whole_sequence {E : Type*} [TopologicalSpace E]
    {x : ℕ → E} {b : E}
    (hcompact : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => x (σ (τ n))) atTop (𝓝 b)) :
    Tendsto x atTop (𝓝 b) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ,hφ,hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨τ,_,hτ⟩ := hcompact (ns ∘ φ) hnsφ
  exact ⟨φ ∘ τ,hτ⟩

/-- Graph node BN-19, sequential-to-parameter closure
: the
sequential data-level C² convergence at every positive epsilon
implies continuity in that same norm, with no uniformity across
background cones required. -/
theorem bn19_sequential_continuity {εFam : ℝ} {E : Type*} [TopologicalSpace E]
    {d : ℝ → E} {ε₀ : ℝ}
    (hseq : ∀ ε : ℕ → ℝ, (∀ n, ε n ∈ Ioo 0 εFam) →
      Tendsto ε atTop (𝓝 ε₀) → Tendsto (fun n => d (ε n)) atTop (𝓝 (d ε₀))) :
    ContinuousWithinAt d (Ioo 0 εFam) ε₀ := by
  rw [ContinuousWithinAt]
  apply Filter.tendsto_of_subseq_tendsto
  intro ε hε
  obtain ⟨_,hevent⟩ := tendsto_nhdsWithin_iff.mp hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  refine ⟨fun n => n+N,?_⟩
  apply hseq (fun n => ε (n+N)) (fun n => hN _ (by omega))
  exact (tendsto_nhdsWithin_iff.mp hε).1.comp (tendsto_add_atTop_nat N)

end CriticalCollapse.BnChainD
