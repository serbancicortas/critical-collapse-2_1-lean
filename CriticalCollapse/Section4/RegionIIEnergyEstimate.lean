-- FROZEN_ANCHOR_PREFIX_BEGIN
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
import CriticalCollapse.Internal.RegionIIEnergyEstimate

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 4.2** (energy estimates in the region near the cone; paper L.1479–1531, `a priori
estimate dV psi`, `a priori estimate du psi`). Let `Λ < 0`, `n ≥ 4`, `c > 0` with `c² = (2n -
1)/(2n)`, and `A > 0`. For `|u_in|` small in terms of `n`, `Λ`, `A` there is a constant `C`
(depending only on `n`, `Λ`, `A`) such that the following holds for every point `(u, V)` of
`ℛ^II` in the `(u, V)` chart. Let `ℛ^II_{u,V}` be as in L.1494 and `D_v` its image in `(u, v)`
under `v = -|V|^{2n}`. Let `(Ω², r, φ)` be a `C^∞` solution on `ℛ^I`
(as `∀ k ≥ 2, IsDoubleNullSolution k`) and a `C²` solution (`IsDoubleNullSolution 2`) on
`ℛ^I ∪ D_v`, with `r > 0` on `D_v` (`Err` contains `r⁻¹`), satisfying the data on `𝒞`
(L.1307–1311) with constant `A`, derivatives taken within `ℛ^I`. Let `φ_a`, `F_a` be built from
it as in Lemma 4.1 (`phiAEstimates`), and, as functions of `(u, V)` (L.1480–1490), `ψ := φ -
φ_a` and `Err := -F_a - (r⁻¹ ∂_u r - r_a⁻¹ (∂_u r)_a) ∂_v φ - (r⁻¹ ∂_v r - r_a⁻¹ (∂_v r)_a) ∂_u
φ` (`definition of Err`, L.1485–1486), with `r_a = -u/2`, `(∂_u r)_a = -1/2`, `(∂_v r)_a = dvRA
c Λ` and `(u, v)` derivatives within `ℛ^I ∪ D_v`. Then, with `∂_u`, `∂_V` taken within
`ℛ^II_{u,V}`: `∫_{V_𝒞(u)}^V (∂_V ψ)²(u, V') dV' + ∬ |u'|⁻¹ (∂_V ψ)² ≤ C (|u|^{2 + (4n-1)/(4n²)}
+ ∬ (κ_{Λ,n} |u'|^{c²+1} |∂_u ψ ∂_V ψ| + n |u'|⁻¹ |V'|^{2n-1} |∂_u ψ ∂_V ψ| + n |V'|^{2n-1} |Err
∂_V ψ|))` and `∫_u^{u_𝒞(V)} |u'|^{c²} (∂_u ψ)²(u', V) du' ≤ C (|u|^{(5n-1)/(2n²)} + ∬
(|u'|^{c²-1} |∂_u ψ ∂_V ψ| + |u'|^{c²} |V'|^{2n-1} |Err ∂_u ψ|))`. Here `∬ E = ∫_u^{u_𝒞(V)}
∫_{V_𝒞(u')}^V E(u', V') dV' du'` (L.1496), `α = alphaC c`, `κ_{Λ,n} = kappaLN n c Λ`, `V_𝒞(u') =
V(v_𝒞(u'))` and `u_𝒞(V) = u_𝒞(-|V|^{2n})`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.regionIIEnergyEstimate n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
