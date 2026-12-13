-- FROZEN_ANCHOR_PREFIX_BEGIN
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
import CriticalCollapse.Internal.PhiAEstimates

@[expose] public section

namespace CriticalCollapse

/-- **Lemma 4.1** (unlabelled; paper L.1444–1455, `dv phi a leading asymptotic`,
`phi a leading asymptotic`, `du phi a leading asymptotic`, `estimate for F a`). Let `Λ < 0`,
`n ≥ 4`, `c > 0` with `c² = (2n - 1)/(2n)`, and `A > 0`. For `|u_in|` small in terms of `n`, `Λ`,
`A` there is a constant `C` (depending only on `n`, `Λ`, `A`) such that the following holds for
any `C^∞` solution `(Ω², r, φ)` on `ℛ^I` (as `∀ k ≥ 2, IsDoubleNullSolution k`; the solution of
Proposition 3.1) that satisfies the data on `𝒞` (L.1307–1311) with constant `A`, derivatives
taken within `ℛ^I`. Let `θ_𝒞(v) = θ(u_𝒞(v), v)`
with `θ = √r ∂_v φ / ∂_v r`, `φ_𝒞(u) = φ(u, v_𝒞(u))`, `φ_a = phiA c Λ θ_𝒞 φ_𝒞` on `ℛ^II`, and
`F_a = 2 ∂_u ∂_v φ_a + r_a⁻¹ (∂_u r)_a ∂_v φ_a + r_a⁻¹ (∂_v r)_a ∂_u φ_a` with `r_a = -u/2`,
`(∂_u r)_a = -1/2`, `(∂_v r)_a = dvRA c Λ` (L.1344, L.1405, L.1451). Then at every
`(u, v) ∈ ℛ^II`, with `α = alphaC c`, `V = -|v|^{1/(2n)}`, and derivatives within `ℛ^II`:
`∂_v φ_a = (c/√(uv)) (1 + O(|u|^{2-α}))`, `φ_a = -c log(-u) + 2c log 2 + O(|u|^{2-α})`,
`∂_u φ_a = (c/|u|) (1 + O(|u|^{2-α}))`, and `|F_a| ≲ |u|^{1/2-α} |V|^{-n} + |u|^{c²} |V|^{-2n+1}`.
Here `A' = B + O(h)` is read as `|A' - B| ≤ C h`, `A' = B(1 + O(h))` as `|A' - B| ≤ C |B| h`, and
`x ≲ y` as `|x| ≤ C y`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.phiAEstimates n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
