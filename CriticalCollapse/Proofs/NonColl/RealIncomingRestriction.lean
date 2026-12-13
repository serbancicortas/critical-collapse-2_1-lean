module

public import CriticalCollapse.Proofs.NonColl.RealEnergyRestriction

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §2, bootstrap step BS2):
incoming improvements on the nested real source triangles hold on one
fixed derivative carrier. The collapsed slice follows from the same
energy input; no separate positivity premise on the bound is required. -/
theorem l94Audit_realFixedIncomingFlux {c Λ uIn u v L : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun s => l94VChart m (vCurve c Λ s)
    let V := l94VChart m v
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let S := fun W => (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) ''
      regionIIUVRect c Λ uIn u (inverseVChart m W)
    ∀ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ (S V) →
    (∀ W ∈ Icc (a u) V,
      (∫ s in u..b W, |s| ^ (c ^ 2) * partialU (S W) ψ (s,W) ^ 2) ≤ L) →
    ∀ W ∈ Icc (a u) V,
      (∫ s in u..b W, |s| ^ (c ^ 2) * partialU (S V) ψ (s,W) ^ 2) ≤ L := by
  intro m a V b S ψ hψ hEnergy W hW
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hcn : c ≠ 0 := (l94Audit_sourceParameters hc hc1).2.2.2
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hV0 : V < 0 := χ.mapsTo hp.2.2.2
  have hW0 : W < 0 := hW.2.trans_lt hV0
  have hback : inverseVChart m V = v := χ.leftInvOn hp.2.2.2
  have hbackW : l94VChart m (inverseVChart m W) = W := χ.rightInvOn hW0
  have hGeom := l94Audit_realTriangle hc hc1 hΛ hp
  have hvW : inverseVChart m W < 0 := χ.symm.mapsTo hW0
  have hpW : (u,inverseVChart m W) ∈ regionII c Λ uIn := by
    refine ⟨hp.1,hp.2.1,?_,hvW⟩
    change vCurve c Λ u ≤ inverseVChart m W
    rw [← χ.strictMonoOn.le_iff_le (vCurve_neg_of_neg hcn hΛ hp.2.1) hvW,hbackW]
    exact hW.1
  rcases lt_or_eq_of_le hW.1 with hnd | hdeg
  · obtain ⟨huW,haW,_,_,hhorW,hUniqueW⟩ := l94Audit_realTriangle hc hc1 hΛ hpW
    change u ≤ b (l94VChart m (inverseVChart m W)) at huW
    change a u ≤ l94VChart m (inverseVChart m W) at haW
    change (∀ W' ∈ Icc (a u) (l94VChart m (inverseVChart m W)),
      u ≤ b W' ∧ b W' ≤ b (l94VChart m (inverseVChart m W)) ∧
        ∀ s ∈ Icc u (b W'), (s,W') ∈ S W) at hhorW
    change a u < l94VChart m (inverseVChart m W) → UniqueDiffOn ℝ (S W) at hUniqueW
    rw [hbackW] at huW haW hhorW hUniqueW
    have hUnique : UniqueDiffOn ℝ (S W) := hUniqueW hnd
    have hUpperU : uCurve c Λ (inverseVChart m W) ≤ uCurve c Λ v := by
      have H : b W ≤ b V := (hGeom.2.2.2.2.1 W hW).2.1
      change uCurve c Λ (inverseVChart m W) ≤ uCurve c Λ (inverseVChart m V) at H
      rwa [hback] at H
    have hUpperV : inverseVChart m W ≤ v := by
      have H := χ.symm.strictMonoOn.monotoneOn hW0 hV0 hW.2
      simpa only [hback] using H
    have hsub : S W ⊆ S V := by
      rintro q ⟨z,hz,rfl⟩
      refine ⟨z,?_,rfl⟩
      rw [hback]
      exact ⟨hz.1,hz.2.1,hz.2.2.1.trans hUpperU,hz.2.2.2.1,hz.2.2.2.2.trans hUpperV⟩
    have heq (q : ℝ × ℝ) (hq : q ∈ S W) : partialU (S W) ψ q = partialU (S V) ψ q :=
      Model2.partialU_subset hsub hUnique hq (hψ.differentiableOn (by norm_num) q (hsub hq))
    have hInt : (∫ s in u..b W, |s| ^ (c ^ 2) * partialU (S V) ψ (s,W) ^ 2) =
        ∫ s in u..b W, |s| ^ (c ^ 2) * partialU (S W) ψ (s,W) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le huW] at hs
      have hsS : (s,W) ∈ S W := (hhorW W ⟨haW,le_rfl⟩).2.2 s hs
      dsimp only
      rw [heq _ hsS]
    rw [hInt]
    exact hEnergy W hW
  · have hb : b W = u := by
      dsimp only [b]
      rw [← hdeg,χ.leftInvOn (vCurve_neg_of_neg hcn hΛ hp.2.1),
        Riid288.uCurve_vCurve (show 0 < c ^ 2 by linarith only [hc]) hΛ hp.2.1]
    rw [hb,intervalIntegral.integral_same]
    have H := hEnergy W hW
    rwa [hb,intervalIntegral.integral_same] at H

end CriticalCollapse.NonColl
