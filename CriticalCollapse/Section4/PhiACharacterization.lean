-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
import CriticalCollapse.Internal.PhiACharacterization

@[expose] public section

namespace CriticalCollapse

/-- **Characterization of `φ_a`** (paper L.1431–1433, `def of phi a`): the integrated form `phiA` is
the solution of `∂_v φ_a = θ_a (∂_v r)_a / √r_a`, `φ_a(u, v_𝒞(u)) = φ(u, v_𝒞(u))`, with `r_a =
-u/2`. For `c > 0`, `Λ < 0`, `u < 0` and a trace `θ_𝒞` continuous on `[v_𝒞(u), 0)`: `φ_a(u,
v_𝒞(u)) = φ_𝒞(u)`, and for every `v ∈ [v_𝒞(u), 0)` the map `v ↦ φ_a(u, v)` has derivative
`θ_a(u, v) (∂_v r)_a(u, v) / √(-u/2)` within `[v_𝒞(u), ∞)` at `v` (one-sided at `v = v_𝒞(u)`),
and is the unique such solution on `[v_𝒞(u), 0)`. Here `v_𝒞 = vCurve c Λ`, `θ_a = thetaA c Λ
θ_𝒞` and `(∂_v r)_a = dvRA c Λ`. -/
theorem phiACharacterization (c : ℝ) (hc : 0 < c) (Λ : ℝ) (hΛ : Λ < 0) (θC φC : ℝ → ℝ)
    (u : ℝ) (hu : u < 0) (hθ : ContinuousOn θC (Set.Ico (vCurve c Λ u) 0)) :
    phiA c Λ θC φC (u, vCurve c Λ u) = φC u ∧
      (∀ v ∈ Set.Ico (vCurve c Λ u) 0,
        HasDerivWithinAt (fun v' => phiA c Λ θC φC (u, v'))
          (thetaA c Λ θC (u, v) * dvRA c Λ (u, v) / Real.sqrt (-u / 2))
          (Set.Ici (vCurve c Λ u)) v) ∧
      ∀ g : ℝ → ℝ, g (vCurve c Λ u) = φC u →
        (∀ v ∈ Set.Ico (vCurve c Λ u) 0,
          HasDerivWithinAt g (thetaA c Λ θC (u, v) * dvRA c Λ (u, v) / Real.sqrt (-u / 2))
            (Set.Ici (vCurve c Λ u)) v) →
        ∀ v ∈ Set.Ico (vCurve c Λ u) 0, g v = phiA c Λ θC φC (u, v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.phiACharacterization c hc Λ hΛ θC φC u hu hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
