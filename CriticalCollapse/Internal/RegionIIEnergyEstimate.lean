module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.SealEii.Main

/-!
# Provider for `CriticalCollapse.regionIIEnergyEstimate`

This module restates the frozen statement verbatim and proves it using
the theorem `CriticalCollapse.SealEii.regionIIEnergyEstimate_proof`
(`CriticalCollapse/Proofs/SealEii/Main.lean`).
It must not import the frozen anchor `CriticalCollapse.Section4.RegionIIEnergyEstimate`.
-/

public section

namespace CriticalCollapse.Internal

theorem regionIIEnergyEstimate (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ A > 0, ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let D := regionIIRect n c Λ uIn p.1 p.2
      let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
      let S := RI ∪ Dv
      let α := alphaC c
      let κ := kappaLN n c Λ
      let N : ℝ := n
      let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
      let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun q =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
      let Err : ℝ × ℝ → ℝ := fun q =>
        -Fa (w q) -
          ((r (w q))⁻¹ * partialU S r (w q) - (-(w q).1 / 2)⁻¹ * (-(1 / 2))) *
            partialV S φ (w q) -
          ((r (w q))⁻¹ * partialV S r (w q) - (-(w q).1 / 2)⁻¹ * dvRA c Λ (w q)) *
            partialU S φ (w q)
      let dU := partialU D ψ
      let dV := partialV D ψ
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) →
      IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
      (∀ q ∈ Dv, 0 < r q) →
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      -- `a priori estimate dV psi`
      (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
          (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
        C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
            (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
              N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
              N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|)) ∧
      -- `a priori estimate du psi`
      (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
        C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
            (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
              |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|)) :=
  by exact CriticalCollapse.SealEii.regionIIEnergyEstimate_proof n hn c hc hcn Λ hΛ

end CriticalCollapse.Internal

end
