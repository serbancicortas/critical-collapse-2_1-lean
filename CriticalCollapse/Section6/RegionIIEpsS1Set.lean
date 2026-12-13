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

/-- Lower strip `S₁ := ℛ^II_ε ∩ {v ≤ v_ε}` (`main-2026-12-04.tex` L.2561, L.2564). -/
noncomputable def regionIIEpsS1Set (c Λ uIn ε : ℝ) : Set (ℝ × ℝ) :=
  let cε := (1 - ε) * c
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEpsVal ε ∧ vCurve cε Λ p.1 ≤ p.2 ∧
    p.2 ≤ vCurve cε Λ (uEpsVal ε)}

end CriticalCollapse
