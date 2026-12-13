module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinkleR
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleGamma
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.HasCurveCData

@[expose] public section

namespace CriticalCollapse

/-- Background locally naked singularity spacetime of Sections 3–5 on
`ℛ^I ∪ ℛ^II ∪ ℛ_Ext` (`main-2026-12-04.tex` L.2293, L.1838–1849 at `k = 3`). -/
noncomputable def IsSection3to5Background (n : ℕ) (c Λ uIn V₀ Cbg : ℝ)
    (Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ) : Prop :=
  let RI := regionI c Λ uIn
  let RII := regionII c Λ uIn
  let D_bg := RI ∪ RII
  let RIIV := regionIIV n c Λ uIn
  let RExt := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
  let P_bg := RIIV ∪ RExt
  let α := alphaC c
  let κ := kappaLN n c Λ
  let N : ℝ := n
  let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
  (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D_bg Ω2 r φ) ∧
  HasCenterData D_bg (phiCenterLog c) Ω2 r φ ∧
  HasCurveCData c Λ uIn D_bg Cbg Ω2 r φ ∧
  IsDoubleNullSolution 3 Λ P_bg Ω2V rV φV ∧
  (∀ p ∈ RII, rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
    Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω2 p) ∧
  (∀ p ∈ D_bg, 0 < partialV D_bg r p) ∧
  (∀ p ∈ P_bg, 0 < rV p ∧ 0 < partialV P_bg rV p) ∧
  (∀ p ∈ RExt,
    Cbg⁻¹ * |Real.log (-p.1)| ≤ |φV p| ∧ |φV p| ≤ Cbg * |Real.log (-p.1)| ∧
    Cbg⁻¹ * |p.1|⁻¹ ≤ |partialU P_bg φV p| ∧ |partialU P_bg φV p| ≤ Cbg * |p.1|⁻¹ ∧
    |partialV P_bg φV p| ≤ Cbg * |p.1| ^ (c ^ 2 + 1) ∧
    |partialV P_bg (partialV P_bg φV) p| ≤ Cbg * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
    |partialV P_bg (partialV P_bg (partialV P_bg φV)) p| ≤
      Cbg * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
    |partialU P_bg (partialV P_bg φV) p| ≤ Cbg * |p.1| ^ (c ^ 2 + 1 - 1) ∧
    |partialV P_bg (partialU P_bg (partialV P_bg φV)) p| ≤
      Cbg * |p.1| ^ (2 * (c ^ 2 + 1) - 1) ∧
    |partialV P_bg (partialV P_bg (partialU P_bg (partialV P_bg φV))) p| ≤
      Cbg * |p.1| ^ (3 * (c ^ 2 + 1) - 1) ∧
    |rV p - -p.1 / 2| ≤ Cbg * |p.1| ^ (c ^ 2 + 2) ∧
    |partialU P_bg rV p + 1 / 2| ≤ Cbg * |p.1| ^ (c ^ 2 + 1) ∧
    |partialV P_bg rV p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
      Cbg * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
    |rV p| ≤ Cbg * |p.1| ∧
    |partialV P_bg rV p| ≤ Cbg * |p.1| ^ (c ^ 2 + 2) ∧
    |partialV P_bg (partialV P_bg rV) p| ≤ Cbg * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
    |partialV P_bg (partialV P_bg (partialV P_bg rV)) p| ≤
      Cbg * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
    |partialV P_bg (partialV P_bg (partialV P_bg (partialV P_bg rV))) p| ≤
      Cbg * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
    |partialU P_bg rV p| ≤ Cbg ∧
    |partialU P_bg (partialV P_bg rV) p| ≤ Cbg * |p.1| ^ (c ^ 2 + 1) ∧
    |partialV P_bg (partialU P_bg (partialV P_bg rV)) p| ≤
      Cbg * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
    |partialV P_bg (partialV P_bg (partialU P_bg (partialV P_bg rV))) p| ≤
      Cbg * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
    |partialV P_bg (partialV P_bg (partialV P_bg
        (partialU P_bg (partialV P_bg rV)))) p| ≤
      Cbg * |p.1| ^ (4 * (c ^ 2 + 1)) ∧
    Cbg⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ Cbg * |p.1| ^ (c ^ 2) ∧
    |partialU P_bg Ω2V p| ≤ Cbg * |p.1| ^ (c ^ 2 - 1) ∧
    |partialV P_bg lΩV p| ≤ Cbg * |p.1| ^ (c ^ 2 + 1) ∧
    |partialV P_bg (partialV P_bg lΩV) p| ≤ Cbg * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
    |partialV P_bg (partialV P_bg (partialV P_bg lΩV)) p| ≤
      Cbg * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
    |partialU P_bg (partialV P_bg lΩV) p| ≤ Cbg * |p.1| ^ (c ^ 2 + 1 - 1) ∧
    |partialV P_bg (partialU P_bg (partialV P_bg lΩV)) p| ≤
      Cbg * |p.1| ^ (2 * (c ^ 2 + 1) - 1) ∧
    |partialV P_bg (partialV P_bg (partialU P_bg (partialV P_bg lΩV))) p| ≤
      Cbg * |p.1| ^ (3 * (c ^ 2 + 1) - 1))

end CriticalCollapse
