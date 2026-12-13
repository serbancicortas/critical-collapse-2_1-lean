module

public import CriticalCollapse.Proofs.NonColl.RealBootstrapFunctionals

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300 RiiOwnerA

/-- On the actual negative-v triangle the two endpoint energies have the
same values on the triangle and on the ambient real chart. The equality
at a collapsed triangle follows from its zero-width intervals. -/
theorem l94Audit_realEnergyCarrier {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {Q : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Q) :
    let m := 1 / (2 * (1 - c ^ 2))
    let a := fun t => l94VChart m (vCurve c Λ t)
    let b := fun W => uCurve c Λ (inverseVChart m W)
    let V := l94VChart m v
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    S ⊆ Q →
    ((∫ W in a u..V, partialV S ψ (u,W) ^ 2) +
      (∫ t in u..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) =
     (∫ W in a u..V, partialV Q ψ (u,W) ^ 2) +
      (∫ t in u..b V, ∫ W in a t..V, |t|⁻¹ * partialV Q ψ (t,W) ^ 2)) ∧
    (∀ W ∈ Icc (a u) V,
      (∫ t in u..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) =
      (∫ t in u..b W, |t| ^ (c ^ 2) * partialU Q ψ (t,W) ^ 2)) := by
  intro m a b V S hSQ
  obtain ⟨hu,ha,_,hvert,hhor,hunique⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  change a u ≤ V at ha
  rcases lt_or_eq_of_le ha with hwidth | hwidth
  · have hS : UniqueDiffOn ℝ S := hunique hwidth
    have hV (p : ℝ × ℝ) (hp : p ∈ S) : partialV S ψ p = partialV Q ψ p :=
      Model2.partialV_subset hSQ hS hp (hψ.differentiableOn (by norm_num) p (hSQ hp))
    have hU (p : ℝ × ℝ) (hp : p ∈ S) : partialU S ψ p = partialU Q ψ p :=
      Model2.partialU_subset hSQ hS hp (hψ.differentiableOn (by norm_num) p (hSQ hp))
    refine ⟨congrArg₂ (· + ·) ?_ ?_,?_⟩
    · apply intervalIntegral.integral_congr
      intro W hW
      rw [uIcc_of_le ha] at hW
      dsimp only
      rw [hV _ ((hvert u ⟨le_rfl,hu⟩).2.2 W hW)]
    · apply intervalIntegral.integral_congr
      intro t ht
      change u ≤ b V at hu
      rw [uIcc_of_le hu] at ht
      apply intervalIntegral.integral_congr
      intro W hW
      have H := hvert t ht
      rw [uIcc_of_le H.2.1] at hW
      dsimp only
      rw [hV _ (H.2.2 W hW)]
    · intro W hW
      have H := hhor W hW
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le H.1] at ht
      dsimp only
      rw [hU _ (H.2.2 t ht)]
  · have hc0 : 0 < c ^ 2 := by linarith
    have hcne := sq_pos_iff.mp hc0
    have hm : 0 < m := by dsimp [m]; positivity
    let χ := l94Audit_realChartDiffeomorphism hm 1
    have hb : b V = u := by
      rw [← hwidth]
      change uCurve c Λ (inverseVChart m (l94VChart m (vCurve c Λ u))) = u
      rw [χ.leftInvOn (xi_vCurve_neg_of_neg hcne hΛ hp.2.1),
        Riid288.uCurve_vCurve hc0 hΛ hp.2.1]
    constructor
    · simp only [hwidth,hb,intervalIntegral.integral_same]
    · intro W hW
      have he : W = V := le_antisymm hW.2 (hwidth ▸ hW.1)
      simp only [he,hb,intervalIntegral.integral_same]


/-- Every incoming slice is the top edge of a source past based at the same
incoming coordinate. This includes the collapsed curve slice. -/
theorem l94Audit_realSliceCorner {c Λ uIn u v : ℝ}
    (hcne : c ≠ 0) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    {W : ℝ} (hp : (u,v) ∈ regionII c Λ uIn) :
    let m := 1 / (2 * (1 - c ^ 2))
    W ∈ Icc (l94VChart m (vCurve c Λ u)) (l94VChart m v) →
    (u,inverseVChart m W) ∈ regionIIBootXi c Λ uIn u v ∧
    l94VChart m (inverseVChart m W) = W := by
  intro m hW
  have hm : 0 < m := by dsimp [m]; positivity
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hV0 : l94VChart m v < 0 := χ.mapsTo hp.2.2.2
  have hW0 : W < 0 := hW.2.trans_lt hV0
  have hback := χ.rightInvOn hW0
  have hvW : inverseVChart m W < 0 := χ.symm.mapsTo hW0
  have hvc := xi_vCurve_neg_of_neg hcne hΛ hp.2.1
  have hlo : vCurve c Λ u ≤ inverseVChart m W := by
    rw [← χ.strictMonoOn.le_iff_le hvc hvW, hback]
    exact hW.1
  have hhi : inverseVChart m W ≤ v := by
    rw [← χ.strictMonoOn.le_iff_le hvW hp.2.2.2,hback]
    exact hW.2
  exact ⟨⟨⟨hp.1,hp.2.1,hlo,hvW⟩,le_rfl,
    (xi_vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1,hhi⟩,hback⟩

end CriticalCollapse.NonColl
