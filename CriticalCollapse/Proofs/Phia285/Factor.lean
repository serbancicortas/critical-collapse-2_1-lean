module

public import CriticalCollapse.Proofs.Rii295.ScalarApprox

@[expose] public section
namespace CriticalCollapse.Phia285

open Set MeasureTheory

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1518–1519), first equality: cancel the approximate radius derivative in
`θ_a (∂_v r)_a / √r_a` against the exponential factor. The trace regularity is
supplied by the scalar-field-approximation-definition predecessor. -/
theorem dvPhiA_thetaTrace (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c : ℝ, 0 < c →
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn : ℝ, uIn < 0 → ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
      ContDiffOn ℝ 1 φC (Ico uIn 0) →
      ∀ p ∈ regionII c Λ uIn, ∃ e : ℝ,
        |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        partialV (regionII c Λ uIn) (phiA c Λ θC φC) p =
          θC p.2 / (2 * Real.sqrt (-p.1 / 2)) * (1 + e) := by
  obtain ⟨C, hC, hfactor⟩ :=
    Mixed204.dvPhiALeadingAsymptotic_expIntegralFactor n (by omega) Λ hΛ
  refine ⟨C, hC, ?_⟩
  intro c hc hcn uIn huIn θC φC hθ hφ p hp
  obtain ⟨e, he, hexp⟩ := hfactor c hcn uIn p hp
  refine ⟨e, he, ?_⟩
  have hd := (Rii295.phiA_contDiffOn_and_partialV hn hc hcn hΛ huIn θC φC hθ hφ).2 p hp
  change partialV (regionII c Λ uIn) (phiA c Λ θC φC) p =
    thetaA c Λ θC p * dvRA c Λ p / Real.sqrt (-p.1 / 2) at hd
  have hvra : dvRA c Λ p ≠ 0 := by
    have hpos : 0 < dvRA c Λ p := by
      unfold dvRA
      have : 0 ≤ 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) *
          (|Λ| / (c ^ 2 + 2)) * |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2) := by
        positivity
      linarith
    exact hpos.ne'
  rw [hd, thetaA, hexp]
  field_simp

end CriticalCollapse.Phia285
