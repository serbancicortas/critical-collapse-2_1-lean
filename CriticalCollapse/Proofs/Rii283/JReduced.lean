module

public import CriticalCollapse.Proofs.Rii283.JExports
public import CriticalCollapse.Proofs.Rii283.SourceRestriction

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1651–1664): the universal source
J estimate with only the actual extension solution premise. The source Region I
solution is derived, so no redundant solution bundle remains in the interface. -/
theorem boundOnJ_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let S := RI ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV S r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV S r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := coordV n p.2
        let D := regionIIRect n c Λ uIn p.1 V
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂)) →
      let α := alphaC c
      let γ := Model2.renormLapse S Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU S (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤ C * |p.1| ^ (2 - α) := by
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UJ, hUJ, C, hC, HJ⟩ := boundOnJ n hn Λ hΛ A hA
  refine ⟨min UR UJ, lt_min hUR hUJ, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI θC φC φa hdata uTilde vTilde hTilde E S hSol
    hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy α γ γC ξ I p hp
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, min_le_left UR UJ], huIn.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith [huIn.1, min_le_right UR UJ], huIn.2⟩
  have hRI : IsDoubleNullSolution 2 Λ RI Ω2 r φ := HR c hc uIn huR S Ω2 r φ subset_union_left hSol
  exact HJ c hc uIn huJ Ω2 r φ hRI hdata uTilde vTilde hTilde hSol hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy p hp

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1651–1664; CONSTANT_SCOPE):
the source J estimate with C(n,|Lambda|), all source bootstrap hypotheses,
and universal caller fields. -/
theorem boundOnJ_source_fixedCurveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let S := RI ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV S r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV S r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := coordV n p.2
        let D := regionIIRect n c Λ uIn p.1 V
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂)) →
      let α := alphaC c
      let γ := Model2.renormLapse S Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU S (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤ C * |p.1| ^ (2 - α) := by
  obtain ⟨_, _, A, hA, _⟩ := Rii283.uniformCurveCData n hn Λ hΛ
  obtain ⟨U, hU, C, hC, H⟩ := boundOnJ_source n hn Λ hΛ A hA
  exact ⟨A, hA, U, hU, C, hC, H⟩

end CriticalCollapse.Rii283.Xi
