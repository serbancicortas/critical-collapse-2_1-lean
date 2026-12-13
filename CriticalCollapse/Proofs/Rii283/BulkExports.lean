module

public import CriticalCollapse.Proofs.Rii283.BulkSource
public import CriticalCollapse.Proofs.Rii283.UniformCurveData

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the four literal source powers with U,C(n,|Lambda|,A) before either canonical
sign, every caller field, the initial time, the bootstrap rectangle and both
energy exponents. The source scalar asymptotic predecessors are discharged. -/
theorem bulkPhiProduct (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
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
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  let c₀ := Real.sqrt q
  have hc₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq.le
  have hcn : (-c₀) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hc₀
  obtain ⟨UP, hUP, CP, hCP, HP⟩ := bulkPhiProduct_fixedC n hn c₀ Λ hc₀ hΛ A hA
  obtain ⟨UN, hUN, CN, hCN, HN⟩ := bulkPhiProduct_fixedC n hn (-c₀) Λ hcn hΛ A hA
  refine ⟨min UP UN, lt_min hUP hUN, max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R θC φC φa hRI hdata uTilde vTilde hTilde E S hSol
    p hp δ₁ δ₂ V D ψ hA1 hA2
  have hsign : c = c₀ ∨ c = -c₀ := (sq_eq_sq_iff_eq_or_eq_neg).1 (hc.trans hc₀.symm)
  rcases hsign with rfl | rfl
  · have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, min_le_left UP UN], huIn.2⟩
    have H := HP uIn huP Ω2 r φ hRI hdata uTilde vTilde hTilde hSol p hp δ₁ δ₂ hA1 hA2
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity))
  · have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1, min_le_right UP UN], huIn.2⟩
    have H := HN uIn huN Ω2 r φ hRI hdata uTilde vTilde hTilde hSol p hp δ₁ δ₂ hA1 hA2
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity))

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
fixing the data-on-C predecessor's constant first yields C(n,|Lambda|).
Fields remain universal, with their solution and source-data premises. -/
theorem bulkPhiProduct_fixedCurveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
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
  obtain ⟨U, hU, C, hC, H⟩ := bulkPhiProduct n hn Λ hΛ A hA
  exact ⟨A, hA, U, hU, C, hC, H⟩

end CriticalCollapse.Rii283.Bulk
