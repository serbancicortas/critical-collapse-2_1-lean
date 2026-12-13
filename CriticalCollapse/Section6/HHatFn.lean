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
public import CriticalCollapse.Section6.UEpsVal

@[expose] public section

namespace CriticalCollapse

/-- Renormalizing weight `Ĥ` (`main-2026-12-04.tex` L.2565; `RR-64-B'`). -/
noncomputable def hHatFn (c Λ uIn ε : ℝ) (r : ℝ × ℝ → ℝ) (W : ℝ) : ℝ :=
  let uEps := uEpsVal ε
  let cε := (1 - ε) * c
  let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
  let vW := -|W| ^ (2 * nε)
  let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
  if uEps < vW then ε * (2 - ε) * Real.log (2 * partialV D_bg r (uEps, vW)) else 0

end CriticalCollapse
