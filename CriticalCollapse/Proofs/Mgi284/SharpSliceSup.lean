module

public import CriticalCollapse.Proofs.Mgi284.SharpCompactIntegral

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: a uniform tail
bound for a continuous slice density and compact-prefix regularity make the
full source slice-energy family bounded above. -/
theorem mgPsiPrime_slice_sup_bdd_of_tail {k : ℕ} {Λ R B : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu₂ : u₂ ∈ Ico 0 a) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (bondiImage D r a))
    (htail : ∀ t ∈ Ico u₂ a, (∫ y in (0 : ℝ)..r (t,a), f (uB D r t,y)) ≤ B) :
    BddAbove ((fun t => ∫ y in (0 : ℝ)..r (t,a), f (uB D r t,y)) '' Ico 0 a) := by
  obtain ⟨C,_hC,hprefix⟩ := mgPsiPrime_compact_integral_bound hΛ hd hDp hv hu₂ hf
  refine ⟨max B C,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  by_cases ht₂ : t ≤ u₂
  · exact ((le_abs_self _).trans (hprefix t ⟨ht.1,ht₂⟩)).trans (le_max_right _ _)
  · exact (htail t ⟨(lt_of_not_ge ht₂).le,ht.2⟩).trans (le_max_left _ _)

end CriticalCollapse.Mgi284
