module

public import CriticalCollapse.Proofs.Rii283.BulkExports
public import CriticalCollapse.Proofs.Rii283.SourceRestriction

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the universal source export with only the actual extension solution premise.
Region I solution regularity and equations are derived by the landed restriction
lemma, removing the redundant solution bundle identified in.
Constants precede both signs, fields, corners and bootstrap exponents. -/
theorem bulkPhiProduct_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ R →
      let E := Riixi300.regionIIBoot c Λ uIn uTilde vTilde
      let S := RI ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      ∀ p ∈ E, ∀ δ₁ δ₂ : ℝ,
      let V := coordV n p.2
      let D := regionIIRect n c Λ uIn p.1 V
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2) +
        (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
          ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
        (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂) →
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2,
        |partialU S φ (t, v') * partialV S φ (t, v')|) ≤
        C * (|p.1| ^ (alphaC c / (2 * c ^ 2)) + |p.1| ^ (1 + δ₂ / 2) +
          |p.1| ^ ((δ₁ + 2 - alphaC c) / 2) +
          |p.1| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2)) := by
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UB, hUB, C, hC, HB⟩ := bulkPhiProduct n hn Λ hΛ A hA
  refine ⟨min UR UB, lt_min hUR hUB, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R θC φC φa hdata uTilde vTilde hTilde E S hSol
    p hp δ₁ δ₂ V D ψ hA1 hA2
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, min_le_left UR UB], huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1, min_le_right UR UB], huIn.2⟩
  have hRI : IsDoubleNullSolution 2 Λ RI Ω2 r φ := HR c hc uIn huR S Ω2 r φ subset_union_left hSol
  exact HB c hc uIn huB Ω2 r φ hRI hdata uTilde vTilde hTilde hSol p hp δ₁ δ₂ hA1 hA2

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the same source export with C(n,|Lambda|), using the earlier fixed curve datum. -/
theorem bulkPhiProduct_source_fixedCurveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ R →
      let E := Riixi300.regionIIBoot c Λ uIn uTilde vTilde
      let S := RI ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      ∀ p ∈ E, ∀ δ₁ δ₂ : ℝ,
      let V := coordV n p.2
      let D := regionIIRect n c Λ uIn p.1 V
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2) +
        (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
          ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
        (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂) →
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2,
        |partialU S φ (t, v') * partialV S φ (t, v')|) ≤
        C * (|p.1| ^ (alphaC c / (2 * c ^ 2)) + |p.1| ^ (1 + δ₂ / 2) +
          |p.1| ^ ((δ₁ + 2 - alphaC c) / 2) +
          |p.1| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2)) := by
  obtain ⟨_, _, A, hA, _⟩ := Rii283.uniformCurveCData n hn Λ hΛ
  obtain ⟨U, hU, C, hC, H⟩ := bulkPhiProduct_source n hn Λ hΛ A hA
  exact ⟨A, hA, U, hU, C, hC, H⟩

end CriticalCollapse.Rii283.Bulk
