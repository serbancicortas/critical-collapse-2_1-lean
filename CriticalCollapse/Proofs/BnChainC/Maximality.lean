module

public import CriticalCollapse.Proofs.GtCore148.GT19
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set

/-- Graph node BN-13, single-member maximality step
: a development on the whole finite
triangle is maximal, and every maximal development has that domain. -/
theorem bn13_single_of_bn12 {Λ rIn : ℝ} {d : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hBn12 : IsDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ) :
    IsMaximalDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn d D Ω' r' φ' →
        D = domainOfDependence rIn := by
  refine ⟨⟨hBn12, ?_⟩, ?_⟩
  · intro D' Ω' r' φ' hD' hsub _ _ _
    exact Subset.antisymm hD'.2.1 hsub
  · intro D Ω' r' φ' hmax
    have hsub := hmax.1.2.1
    have heq := GtCore148.gt19_sameData hmax.1 hBn12
    have hΩ : EqOn Ω' Ω D := by
      intro p hp
      exact congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (heq ⟨hp, hsub hp⟩)
    have hr : EqOn r' r D := by
      intro p hp
      exact congrArg Prod.fst (heq ⟨hp, hsub hp⟩)
    have hφ : EqOn φ' φ D := by
      intro p hp
      exact congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (heq ⟨hp, hsub hp⟩)
    exact (hmax.2 _ Ω r φ hBn12 hsub hΩ hr hφ).symm

/-- Graph node BN-13, conditional
on the full BN-12 export: for every negative family parameter a
classical C³ maximal development exists, and every such development
has the whole finite triangle as its domain. The predecessor includes
all regular-centre, data, domain and solution clauses of IsDevelopment. -/
theorem bn13_of_inputs {Λ rIn εFam : ℝ} {family : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hBn12 : ∀ ε ∈ Ioo 0 εFam,
      IsDevelopment 3 Λ rIn (family (-ε)) (domainOfDependence rIn)
        (Ω ε) (r ε) (φ ε)) :
    ∀ lam ∈ Ioo (-εFam) 0,
      (∃ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (family lam) D Ω' r' φ') ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (family lam) D Ω' r' φ' →
        D = domainOfDependence rIn := by
  intro lam hlam
  have hneg := hlam.2
  have hε : -lam ∈ Ioo 0 εFam := ⟨by linarith, by linarith [hlam.1]⟩
  have hd : IsDevelopment 3 Λ rIn (family lam) (domainOfDependence rIn)
      (Ω (-lam)) (r (-lam)) (φ (-lam)) := by
    simpa only [neg_neg] using hBn12 (-lam) hε
  obtain ⟨hm, hall⟩ := bn13_single_of_bn12 hd
  exact ⟨⟨_, _, _, _, hm⟩, hall⟩

end CriticalCollapse.BnChainC
