module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA

@[expose] public section

namespace CriticalCollapse

/-- The approximate scalar field `φ_a` of the region near the cone (paper L.1431–1433,
`def of phi a`), the solution of `∂_v φ_a = θ_a (∂_v r)_a / √r_a` with
`φ_a(u, v_𝒞(u)) = φ(u, v_𝒞(u))`, written in integrated form:
`φ_a(u, v) = φ(u, v_𝒞(u)) + ∫_{v_𝒞(u)}^v θ_a(u, v') (∂_v r)_a(u, v') / √(r_a(u)) dv'`, where
`r_a(u) = -u/2` (L.1344), the trace `u ↦ φ(u, v_𝒞(u))` of `φ` on `𝒞` is the argument `φC`, the
trace of `θ` on `𝒞` is the argument `θC` (see `thetaA`), `v_𝒞 = vCurve c Λ`, and
`(∂_v r)_a = dvRA c Λ`. -/
noncomputable def phiA (c Λ : ℝ) (θC φC : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  φC p.1 + ∫ v' in vCurve c Λ p.1..p.2,
    thetaA c Λ θC (p.1, v') * dvRA c Λ (p.1, v') / Real.sqrt (-p.1 / 2)

end CriticalCollapse
