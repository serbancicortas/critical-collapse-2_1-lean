module

public import CriticalCollapse.Proofs.BnChainB.Backward

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull

/-- Graph node BN-05, exact identification of the two chart domains
(GT-32). The null-reparametrization
carrier is constructed from the source incoming diffeomorphism and
the original domain containment; it is not an additional hypothesis. -/
theorem bn05_chart_from_diffeo {I J J' : Set ℝ} {χ χi : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hχ : IsIncrDiffeoOn 4 χ χi J J') (hD : D ⊆ I ×ˢ J') :
    IsNullReparam 4 id id χ χi I I J J' (paperChartDomain I J χ D) D := by
  have hi : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id I I :=
    ⟨hI,hI,hIn,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  refine ⟨hi,hχ,fun _ hp => hp.1,?_⟩
  ext p
  constructor
  · intro hp
    have hv := (hD hp).2
    refine ⟨(p.1,χi p.2),⟨⟨(hD hp).1,hχ.mapsTo_inv hv⟩,?_⟩,?_⟩
    · change (p.1,χ (χi p.2)) ∈ D
      rwa [hχ.rightInvOn hv]
    · exact Prod.ext rfl (hχ.rightInvOn hv)
  · rintro ⟨q,hq,rfl⟩
    exact hq.2

/-- Graph node BN-05, two-chart representation from the source chart
. The second solution and exact domain
link both follow from the first solution and a C4 chart diffeomorphism. -/
theorem bn05_two_charts {Λ : ℝ} {I J J' : Set ℝ} {χ χi : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hχ : IsIncrDiffeoOn 4 χ χi J J') (hD : D ⊆ I ×ˢ J')
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    D = (fun p : ℝ × ℝ => (p.1,χ p.2)) '' paperChartDomain I J χ D ∧
    IsDoubleNullSolution 3 Λ (paperChartDomain I J χ D)
      (paperChartLapse J χ Ω) (paperChartField χ r) (paperChartField χ φ) := by
  have hchart := bn05_chart_from_diffeo hI hIn hχ hD
  exact ⟨hchart.image,bn05_paper_representation hchart hsol⟩

end CriticalCollapse.BnChainB
