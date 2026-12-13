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
public import CriticalCollapse.Section6.DVh3

@[expose] public section

namespace CriticalCollapse

/-- Fourth renormalized derivative `∂_{V̂}⁴` (`main-2026-12-04.tex` L.2565; `RR-64-B'`). -/
noncomputable def dVh4 (S1V : Set (ℝ × ℝ)) (Hhat : ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-Hhat q.2) * partialV S1V (dVh3 S1V Hhat f) q

end CriticalCollapse
