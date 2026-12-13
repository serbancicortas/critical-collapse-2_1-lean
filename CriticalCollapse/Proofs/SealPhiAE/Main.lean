module

public import CriticalCollapse.Proofs.RiiOwnerA.ScalarLeadingCurveData

@[expose] public section

namespace CriticalCollapse.SealPhiAE

/-- Graph node P:dv-phi-a-leading-asymptotic (arXiv v1 L.1503–1532):
the four estimates with the exact frozen Lemma 4.1 statement. -/
theorem phiAEstimates_proof (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ A > 0, ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let α := alphaC c
      let N : ℝ := n
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun q =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) →
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ R,
        -- `dv phi a leading asymptotic`
        |partialV R φa p - c / Real.sqrt (p.1 * p.2)| ≤
          C * (|c / Real.sqrt (p.1 * p.2)| * |p.1| ^ (2 - α)) ∧
        -- `phi a leading asymptotic`
        |φa p - (-c * Real.log (-p.1) + 2 * c * Real.log 2)| ≤ C * |p.1| ^ (2 - α) ∧
        -- `du phi a leading asymptotic`
        |partialU R φa p - (c / |p.1|)| ≤ C * (|(c / |p.1|)| * |p.1| ^ (2 - α)) ∧
        -- `estimate for F a`
        |Fa p| ≤ C * (|p.1| ^ (1 / 2 - α) * |coordV n p.2| ^ (-N) +
          |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * N + 1)) := by
  intro A hA
  obtain ⟨U, hU, C, hC, H⟩ :=
    RiiOwnerA.dvPhiALeadingAsymptotic_of_curveData n hn Λ hΛ A hA
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn Ω2 r φ RI R α N θC φC φa Fa hsol hData p hp
  obtain ⟨⟨eV, heV, hV⟩, hvalue, ⟨eU, heU, hdu⟩, hF⟩ :=
    H c hcn uIn huIn Ω2 r φ (hsol 2 le_rfl) hData p hp
  refine ⟨?_, hvalue, ?_, hF⟩
  · have hdiff : partialV R φa p - c / Real.sqrt (p.1 * p.2) =
        (c / Real.sqrt (p.1 * p.2)) * eV := by
      rw [hV]
      ring
    calc
      |partialV R φa p - c / Real.sqrt (p.1 * p.2)| =
          |c / Real.sqrt (p.1 * p.2)| * |eV| := by rw [hdiff, abs_mul]
      _ ≤ |c / Real.sqrt (p.1 * p.2)| * (C * |p.1| ^ (2 - α)) :=
        mul_le_mul_of_nonneg_left heV (abs_nonneg _)
      _ = C * (|c / Real.sqrt (p.1 * p.2)| * |p.1| ^ (2 - α)) := by ring
  · have hdiff : partialU R φa p - c / |p.1| = (c / |p.1|) * eU := by
      rw [hdu]
      ring
    calc
      |partialU R φa p - (c / |p.1|)| = |(c / |p.1|)| * |eU| := by rw [hdiff, abs_mul]
      _ ≤ |(c / |p.1|)| * (C * |p.1| ^ (2 - α)) :=
        mul_le_mul_of_nonneg_left heU (abs_nonneg _)
      _ = C * (|(c / |p.1|)| * |p.1| ^ (2 - α)) := by ring

end CriticalCollapse.SealPhiAE
