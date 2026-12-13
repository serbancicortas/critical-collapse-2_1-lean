module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.SealPhiAE.Main

/-!
# Provider for `CriticalCollapse.phiAEstimates`

This module restates the frozen statement verbatim and proves it using
the theorem `CriticalCollapse.SealPhiAE.phiAEstimates_proof`
(`CriticalCollapse/Proofs/SealPhiAE/Main.lean`).
It must not import the frozen anchor `CriticalCollapse.Section4.PhiAEstimates`.
-/

public section

namespace CriticalCollapse.Internal

theorem phiAEstimates (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
          |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * N + 1)) :=
  by exact CriticalCollapse.SealPhiAE.phiAEstimates_proof n hn c hc hcn Λ hΛ

end CriticalCollapse.Internal

end