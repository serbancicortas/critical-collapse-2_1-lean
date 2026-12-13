module

public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom LocRi191 Gcc258

/-- Graph node BND-O1, continuation implication: the source radius and fixed-epsilon lapse bounds outside
the smaller collar put the entire compact retained polygon in the same
maximal backward development. Its full joint classical regularity,
data and centre conditions then hold on that polygon. This is the
analytic implication of GT-CONT-M for already supplied DM data; it
does not claim to instantiate the separate DM6/regional predecessors. -/
theorem bndO1_continuation_of_bounds {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData 3 Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (d : BackwardDevelopment 3 Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) :
    ∃ aN > 0, aN ≤ η ∧ ∀ c₀ M : ℝ, 0 < c₀ →
      (∀ p ∈ d.domain \ mixedCollar u₁ uS X₂
        (mixedCentreWidth Λ u₁ uS η a₀ / 4) (aN / 2),
        c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M) →
      d.domain=kM u₁ uS X₂ ∧
      IsDoubleNullSolution 3 Λ (kM u₁ uS X₂) d.lapse d.radius d.scalar ∧
      (EqOn d.lapse (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1) (dataM u₁ uS X₂) ∧
        EqOn d.radius (fun p => (mixedDatum uS a₀ XL p).1) (dataM u₁ uS X₂) ∧
        EqOn d.scalar (fun p => (mixedDatum uS a₀ XL p).2.2) (dataM u₁ uS X₂)) ∧
      (∀ p ∈ kM u₁ uS X₂, p ∉ centerLine → 0 < d.radius p) ∧
      (∀ p ∈ kM u₁ uS X₂ ∩ centerLine, d.radius p=0 ∧
        partialV (kM u₁ uS X₂) d.radius p=1/2 ∧ d.lapse p=1 ∧ d.scalar p=a₀ p.1) := by
  obtain ⟨aN,haN,haNη,hCont⟩ := Rm267.gtContM hΛ hdata d hmax
  refine ⟨aN,haN,haNη,?_⟩
  intro c₀ M hc₀ hBound
  have hpast : IsBPast (kM u₁ uS X₂) (kM u₁ uS X₂) :=
    ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩
  have hsub := hCont (kM u₁ uS X₂) c₀ M (isCompact_kM _ _ _) hpast hc₀
    (fun p hp => hBound p ⟨hp.1.1,hp.2⟩)
  have he : d.domain=kM u₁ uS X₂ := Subset.antisymm d.sub hsub
  refine ⟨he,?_,d.data,?_,?_⟩
  · simpa only [he] using d.solution
  · simpa only [he] using d.positive
  · simpa only [he] using d.centre

end CriticalCollapse.BnChainA
