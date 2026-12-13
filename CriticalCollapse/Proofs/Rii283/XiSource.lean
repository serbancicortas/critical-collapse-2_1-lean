module

public import CriticalCollapse.Proofs.Rii283.XiData

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes RII-XI and P:main-proposition-region-ii#xi-ode-and-I-bound
(arXiv v1 L.1364–1370, L.1533–1581): consumer interface with the actual Region I
curve-data predecessor. The source solution on Region I and its C² extension on
Region I union the bootstrap rectangle have identical within-domain curve jets.
Those jets are transported in the proof, including the zero-area corner. -/
theorem xiOdeAndIBound_sourceCurveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU D (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU D ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU D ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) ∧
      ContDiffOn ℝ 1 ξ E ∧ ContinuousOn I E := by
  obtain ⟨UX, hUX, CI, hCI, HX⟩ := riiXi n hn Λ hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨min UX UC, lt_min hUX hUC, CI, hCI, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hRI hdata hBoot
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, min_le_left UX UC], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, min_le_right UX UC], huIn.2⟩
  have hcurve := HC c hc uIn huC Ω2 r φ hdata
  have hdataD : HasCurveCData c Λ uIn D A Ω2 r φ :=
    hasCurveCData_extension hSol hRI.2.1 subset_union_left (fun p hp => (hcurve p hp).1) hdata
  exact HX c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hdataD hBoot

end CriticalCollapse.Rii283.Xi
