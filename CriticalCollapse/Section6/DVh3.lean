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

/-- Third renormalized derivative `∂_{V̂}³` (`main-2026-12-04.tex` L.2565; `RR-64-B'`). -/
noncomputable def dVh3 (S1V : Set (ℝ × ℝ)) (Hhat : ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let h1 := deriv Hhat q.2
  let h2 := deriv (deriv Hhat) q.2
  Real.exp (-3 * Hhat q.2) *
    (partialV S1V (partialV S1V (partialV S1V f)) q -
      3 * h1 * partialV S1V (partialV S1V f) q + (2 * h1 ^ 2 - h2) * partialV S1V f q)

end CriticalCollapse
