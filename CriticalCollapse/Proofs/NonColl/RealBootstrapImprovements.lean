module

public import CriticalCollapse.Proofs.NonColl.RealActualEnergyClosure
public import CriticalCollapse.Proofs.NonColl.RealA4

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3; source L.1541–1677):
one positive cutoff supplies all four strict bootstrap improvements at
every real parameter, for the actual solution and its actual curve traces.
This is the quantitative bootstrap step; cutwise existence is not an input. -/
theorem l94Audit_realBootstrapImprovements {c Λ : ℝ}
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
        (∫ t in p.1..b V, |t| ^ (c ^ 2) * partialU S ψ (t,V) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₂ ∧
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  intro m δ₁ δ₂
  let t := 1 - c ^ 2
  have ht : 0 < t := sub_pos.mpr hc1
  have ht4 : t ≤ 1 / 4 := by dsimp only [t]; linarith
  have htsq : t ^ 2 ≤ t / 4 := by nlinarith
  have hα : alphaC c = l94Alpha t := by dsimp [l94Alpha,l94Q,alphaC,t]; ring
  have hδ₁ : 2 - alphaC c < δ₁ := by
    rw [hα]
    change 2 - l94Alpha t < l94Delta1 t
    dsimp [l94Alpha,l94Q,l94Delta1]
    nlinarith
  have hδ₂ : 0 < δ₂ := by
    change 0 < 5 * t / 2 - t ^ 2
    nlinarith
  obtain ⟨UE,hUE,HE⟩ := l94Audit_realActualEnergyClosure hc hc1 hΛ A hA
  obtain ⟨UG,hUG,CG,_,HG⟩ := l94Audit_realImproveA3 hc hc1 hΛ A hA
  obtain ⟨UR,hUR,CR,_,HR⟩ := l94Audit_realImproveA4 hc hc1 hΛ A hA
  obtain ⟨U,hU,Hcut⟩ := RiiOwnerA.common_positive_cutoff [UE,UG,UR] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b hEnergy p hp V S
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,Hcut UE (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,Hcut UG (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,Hcut UR (by simp)],huIn.2⟩
  have HEp := HE uIn huE Ω2 r φ uTilde vTilde hTilde hSol hData hBoot hEnergy p hp
  have HGp := HG uIn huG Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
    δ₁ δ₂ hδ₁ hδ₂ hEnergy p hp
  have HRp := HR uIn huR Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
    δ₁ δ₂ hδ₁ hδ₂ hEnergy p hp
  exact ⟨HEp.1,HEp.2,HGp.2.2.2.2,HRp.2.2.2.2.2.2⟩

end CriticalCollapse.NonColl
