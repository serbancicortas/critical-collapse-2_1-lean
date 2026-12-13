module

public import CriticalCollapse.Proofs.NonColl.RealBootstrapImprovements
public import CriticalCollapse.Proofs.NonColl.RealIncomingRestriction

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §2 BS2 and §3):
all four half-bootstrap bounds, including the full incoming slice family
on a fixed within-domain derivative carrier, hold with one cutoff for
the actual real-parameter fields. -/
theorem l94Audit_realUniformBootstrapImprovements {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    let δ₁ := l94Delta1 (1 - c ^ 2)
    let δ₂ := l94Delta2 (1 - c ^ 2)
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde,vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V,
          (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₂) ∧
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  intro m δ₁ δ₂
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hcn : c ≠ 0 := (l94Audit_sourceParameters hc hc1).2.2.2
  obtain ⟨UE,hUE,HE⟩ := l94Audit_realBootstrapImprovements hc hc1 hΛ A hA
  obtain ⟨UW,hUW,HW⟩ := l94Audit_realBootstrapWave hc hc1 hΛ A hA
  refine ⟨min UE UW,lt_min hUE hUW,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b hEnergy p hp V S
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huIn.1,min_le_left UE UW],huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith only [huIn.1,min_le_right UE UW],huIn.2⟩
  have HI := HE uIn huE Ω2 r φ uTilde vTilde hTilde hSol hData hBoot hEnergy
  have HIp := HI p hp
  have hGeom := l94Audit_realTriangle hc hc1 hΛ hp.1
  have hFull : ∀ W ∈ Icc (a p.1) V,
      (∫ s in p.1..b W, |s| ^ (c ^ 2) * partialU S ψ (s,W) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₂ := by
    by_cases hwidth : vCurve c Λ p.1 < p.2
    · obtain ⟨_,_,hψ,_⟩ := HW uIn huW Ω2 r φ uTilde vTilde hTilde hSol hData hBoot p hp hwidth
      let T := fun W => (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) ''
        regionIIUVRect c Λ uIn p.1 (inverseVChart m W)
      have hback : inverseVChart m V = p.2 := (l94Audit_chartInverse hm).2.2.1 p.2 hp.1.2.2.2
      have hTS : T V = S := by dsimp only [T,S]; rw [hback]
      have hψS : ContDiffOn ℝ 2 ψ S := hψ
      have hψT : ContDiffOn ℝ 2 ψ (T V) := hTS.symm ▸ hψS
      have H := l94Audit_realFixedIncomingFlux hc hc1 hΛ hp.1 ψ hψT (L := (1 / 2) * |p.1| ^ δ₂) (by
          intro W hW
          have hW0 : W < 0 := hW.2.trans_lt ((l94Audit_realChartDiffeomorphism hm 1).mapsTo hp.1.2.2.2)
          have hbackW : l94VChart m (inverseVChart m W) = W := (l94Audit_chartInverse hm).2.2.2 W hW0
          have hqS : (p.1,W) ∈ S := (hGeom.2.2.2.2.1 W hW).2.2 p.1 ⟨le_rfl,(hGeom.2.2.2.2.1 W hW).1⟩
          have hwQ : w (p.1,W) ∈ regionIIUVRect c Λ uIn p.1 p.2 := by
            obtain ⟨z,hz,hzEq⟩ := hqS
            have heq : w (z.1,l94VChart m z.2) = z := Prod.ext rfl
              ((l94Audit_chartInverse hm).2.2.1 z.2 hz.1.2.2.2)
            rw [← hzEq,heq]
            exact hz
          have hwE : w (p.1,W) ∈ E := by
            have hsub : regionIIUVRect c Λ uIn p.1 p.2 ⊆ E := by
              rw [regionIIUVRect_eq_sourceSet]
              exact Bulk.sourceBoot_subset hcn hΛ hTilde hp
            exact hsub hwQ
          have H := (HI (w (p.1,W)) hwE).2.1
          change (∫ s in p.1..b (l94VChart m (inverseVChart m W)),
            |s| ^ (c ^ 2) * partialU (T W) ψ (s,l94VChart m (inverseVChart m W)) ^ 2) ≤
              (1 / 2) * |p.1| ^ δ₂ at H
          simpa only [hbackW] using H)
      change (∀ W ∈ Icc (a p.1) V,
        (∫ s in p.1..b W, |s| ^ (c ^ 2) * partialU (T V) ψ (s,W) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₂) at H
      rw [hTS] at H
      exact H
    · have hv : vCurve c Λ p.1 = p.2 := le_antisymm hp.1.2.2.1 (le_of_not_gt hwidth)
      have haV : a p.1 = V := congrArg (l94VChart m) hv
      have hbV : b V = p.1 := by
        dsimp only [b,V]
        rw [(l94Audit_chartInverse hm).2.2.1 p.2 hp.1.2.2.2,← hv,
          Riid288.uCurve_vCurve (show 0 < c ^ 2 by linarith only [hc]) hΛ hp.1.2.1]
      intro W hW
      have heq : W = V := le_antisymm hW.2 (haV ▸ hW.1)
      rw [heq,hbV,intervalIntegral.integral_same]
      positivity
  exact ⟨HIp.1,hFull,HIp.2.2.1,HIp.2.2.2⟩

end CriticalCollapse.NonColl
