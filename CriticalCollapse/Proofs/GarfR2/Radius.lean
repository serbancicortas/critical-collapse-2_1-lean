module

public import CriticalCollapse.Proofs.GarfR.Radius

@[expose] public section

namespace CriticalCollapse.GarfR2

open Set GarfExact DoubleNull

/-- P:garfinkle-approximation-proposition#r-gar-formula (arXiv v1 L.1055-1058, centre L733): on `D_0 = {u ≤ v < 0}` with `Γ = {(t,t) : t < 0}`,
if `r = 0` on `Γ`, `∂_v r|_Γ = -∂_u r|_Γ = 1/2`, `r ∈ C²` on `D_0` (within-domain
derivatives) and `∂_u ∂_v r = 0` on `D_0`, then `r(u,v) = (v-u)/2` for
every `(u,v) ∈ D_0`. The hypothesis `hu` (the incoming half of the gauge) is part
of the statement; the proof does not need it. -/
theorem rGarFormula_root {r : ℝ × ℝ → ℝ}
    (hz : ∀ t : ℝ, t < 0 → r (t, t) = 0)
    (hv : ∀ t : ℝ, t < 0 → partialV D0 r (t, t) = 1/2)
    (_hu : ∀ t : ℝ, t < 0 → partialU D0 r (t, t) = -(1/2))
    (hr : ContDiffOn ℝ 2 r D0)
    (hw : ∀ p ∈ D0, partialU D0 (partialV D0 r) p = 0) :
    ∀ p ∈ D0, r p = (p.2 - p.1) / 2 := by
  intro p hp
  have h := (GarfR.rGarFormula_characterization hr hw hv).2 hz p hp
  simpa only [radius] using h

end CriticalCollapse.GarfR2
