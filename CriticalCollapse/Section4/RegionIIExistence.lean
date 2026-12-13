-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
import CriticalCollapse.Internal.RegionIIExistence

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 4.1** (the region near the cone; paper L.1235–1243, made precise in §4.3.2–§4.3.3,
L.1532–1822), joint form, together with the values on `C₀⁻` used by Proposition 5.1 (L.1852, with
the hypotheses `phi on C0-`–`Omega on C0-`, L.1838–1843, at `k = 3`). Let `Λ < 0`, let `n ≥ 4` be
an integer, and let `c > 0` with `c² = (2n - 1)/(2n)`. For `|u_in|` sufficiently small in terms of
`n` and `Λ` (the threshold `U` and the one constant `C` depend only on `n`, `Λ`) there are fields
`(Ω², r, φ)` in the centre-normalized double-null gauge `(u, v)` and `(Ω̄², r̄, φ̄)` in the
coordinates `(u, V)`, `V = -|v|^{1/(2n)}`, such that:
* `(Ω², r, φ)` is a `C^∞` solution (as `∀ k ≥ 2, IsDoubleNullSolution k`) on
  `𝒟 = ℛ^I ∪ ℛ^II = {u_in ≤ u ≤ v < 0}` with centre data `φ_Γ(u) = -c log(-u)` (Def. 2.4), i.e.
  the continuation to `ℛ^II` of the centre-data solution of Proposition 3.1, and it satisfies the
  data on `𝒞` (L.1307–1311) with constant `C`;
* `(Ω̄², r̄, φ̄)` is a `C³` solution (`IsDoubleNullSolution 3`: `Ω̄² ∈ C³`, `r̄ ∈ C⁴`, `φ̄ ∈ C³`,
  all partial derivatives, one-sided at `V = 0`) on `ℛ^II ∪ C₀⁻` in `(u, V)`, and on `ℛ^II` it is
  the same solution: `r̄(u, V(v)) = r(u, v)`, `φ̄(u, V(v)) = φ(u, v)` and
  `Ω̄²(u, V(v)) = 2n |V(v)|^{2n-1} Ω²(u, v)` (L.1706);
* the final bootstrap bounds A1–A4 (L.1535–1538, retained at L.1679), with coefficient one:
  for `ψ(u, V) = φ(u, -|V|^{2n}) - φ_a(u, -|V|^{2n})`,
  `∫ (∂_V ψ)² + ∬ |u'|⁻¹ (∂_V ψ)² ≤ |u|^{2+(4n-1)/(8n²)}` and
  `∫ |u'|^{c²} (∂_u ψ)² ≤ |u|^{(5n-1)/(4n²)}` at every `(u, V) ∈ ℛ^II`, with the
  integration limits and within-region derivatives of Proposition 4.2, and
  `|γ - γ_a| ≤ |u|^{(2-α)/2} (|v|^{c²}|u|^{-c²} + |u|²)⁻¹`,
  `|∂_v r - (∂_v r)_a| ≤ |u|^{(2-α)/2} (1 + |u|^{c²+2}|v|^{-c²})` on `ℛ^II`;
* the §4.3.2 bounds at every `(u, v) ∈ ℛ^II`: `preliminary bounds II` (L.1546–1547),
  `preliminary bounds r II` (L.1550–1551), `preliminary bounds du r II` (L.1554–1555),
  `approx formula for gamma in RII` (L.1608–1609), `du log dv r using xi approx` (L.1616–1617),
  `improved A4 II` (L.1626–1627), L.1645 and L.1648;
* the §4.3.3 bounds at every `(u, V) ∈ ℛ^II` (so `V < 0`): `C0 estimates II` (L.1685–1686),
  `du phi leading asymptotic` (L.1689–1690), `bound for dV phi II` (L.1698–1699),
  `bound for du Omega II` (L.1707–1708), `bound for dV Omega II` (L.1720–1721),
  `bound for dV2 r II` (L.1729–1730), L.1732, `bound for dV2 phi II` (L.1742–1743),
  `bound for dudV Omega II` (L.1748–1749), `bound for dV2 Omega II` (L.1762–1763),
  `bound for 3 der of r II` (L.1767–1768), `bound for dV3 r II` (L.1771–1772),
  `bound for dV3 phi II` (L.1787–1788), `bound for dV3 Omega II` (L.1811–1812) and
  `bound for dV4 r II` (L.1816–1817), in this order;
* the mixed derivatives `∂_u ∂_V φ̄`, `∂_u ∂_V log Ω̄²` are `C²` and `∂_u ∂_V r̄` is `C³` on
  `ℛ^II ∪ C₀⁻` (so the top mixed derivatives below, one order above the class, are classical;
  they are read as `∂_u ∂_V^j f := ∂_V^{j-1} (∂_u ∂_V f)`);
* at every point `(u, 0)` of `C₀⁻` (L.1852 with L.1838–1843, `k = 3`): `|φ̄| ∼ |log(-u)|`,
  `|∂_u φ̄| ∼ |u|⁻¹`, `|∂_V^j φ̄| ≲ |u|^{j(c²+1)}`, `|∂_u ∂_V^j φ̄| ≲ |u|^{j(c²+1)-1}`
  (`1 ≤ j ≤ 3`), `r̄ = -u/2 + O(|u|^{c²+2})`, `∂_u r̄ = -1/2 + O(|u|^{c²+1})`,
  `∂_V r̄ = (κ_{Λ,n}/2) |u|^{c²+2} (1 + O(|u|^{2-α}))`, `|∂_V^i r̄| ≲ |u|^{i(c²+1)+1}`,
  `|∂_u ∂_V^i r̄| ≲ |u|^{i(c²+1)}` (`0 ≤ i ≤ 4`), `Ω̄² ∼ |u|^{c²}`, `|∂_u Ω̄²| ≲ |u|^{c²-1}`,
  `|∂_V^j log Ω̄²| ≲ |u|^{j(c²+1)}`, `|∂_u ∂_V^j log Ω̄²| ≲ |u|^{j(c²+1)-1}` (`1 ≤ j ≤ 3`), and
  the limit of `approx formula for gamma in RII` at `V = 0`,
  `γ = 4(c² + 2) |Λ|⁻¹ |u|⁻² (1 + O(|u|^{2-α}))`.

Here `x ≲ y` is read as `|x| ≤ C y`, `x ∼ y` as `C⁻¹ y ≤ x ≤ C y`, `A = B + O(h)` as
`|A - B| ≤ C h` and `A = B(1 + O(h))` as `|A - B| ≤ C |B| h`; `α = alphaC c`,
`κ_{Λ,n} = kappaLN n c Λ`, `γ = Ω² / ∂_v r = Ω̄² / ∂_V r̄`, `ξ(u, v) = γ(u, v) / γ(u, v_𝒞(u))`,
`r_a = -u/2`, `(∂_u r)_a = -1/2`, `(∂_v r)_a = dvRA c Λ`, `γ_a = gammaA c Λ`,
`u_𝒞(V) = u_𝒞(-|V|^{2n})`; `(u, v)` derivatives are taken within `𝒟` and `(u, V)` derivatives
within `ℛ^II ∪ C₀⁻`. -/
theorem regionIIExistence (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∃ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      let D := regionI c Λ uIn ∪ regionII c Λ uIn
      let R := regionII c Λ uIn
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let α := alphaC c
      let κ := kappaLN n c Λ
      let N : ℝ := n
      let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV D r q
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1, vCurve c Λ q.1)
      let lr : ℝ × ℝ → ℝ := fun q => Real.log (partialV D r q)
      let γB : ℝ × ℝ → ℝ := fun q =>
        ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) +
          |Λ| / (4 * (c ^ 2 + 2)) * |q.1| ^ 2)⁻¹
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
      let VC : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      HasCenterData D (phiCenterLog c) Ω2 r φ ∧
      HasCurveCData c Λ uIn D C Ω2 r φ ∧
      IsDoubleNullSolution 3 Λ P Ω2V rV φV ∧
      (∀ p ∈ R, rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
        Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω2 p) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n c Λ uIn p.1 p.2
        let eU := partialU E ψ
        let eV := partialV E ψ
        -- (A1 II), with delta_1 fixed at L.1654
        (∫ W in VC p.1..p.2, eV (p.1, W) ^ 2) +
            (∫ u' in p.1..uCV p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * eV (u', W) ^ 2) ≤
          |p.1| ^ (2 + (4 * N - 1) / (8 * N ^ 2)) ∧
        -- (A2 II), with delta_2 fixed at L.1677
        (∫ u' in p.1..uCV p.2, |u'| ^ (c ^ 2) * eU (u', p.2) ^ 2) ≤
          |p.1| ^ ((5 * N - 1) / (4 * N ^ 2))) ∧
      (∀ p ∈ R,
        -- (A3 II)
        |γ p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        -- (A4 II)
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) ∧
      (∀ p ∈ R,
        -- `preliminary bounds II`
        C⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        C⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ C * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        C⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        -- `preliminary bounds r II`
        |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
        -- `preliminary bounds du r II`
        |partialU D r p + 1 / 2| ≤ C * |p.1| ^ 2 ∧
        -- `approx formula for gamma in RII`
        |γ p - γB p| ≤ C * (|γB p| * |p.1| ^ (2 - α)) ∧
        |γ p - gammaA c Λ p| ≤ C * (|gammaA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- `du log dv r using xi approx`
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤
          C * (|(|p.1| ^ (1 - α) * ξ p)| * |p.1| ^ (2 - α)) ∧
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `improved A4 II`
        |partialV D r p - dvRA c Λ p| ≤ C * (|dvRA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- L.1645
        |(r p)⁻¹ * partialU D r p - (-p.1 / 2)⁻¹ * (-(1 / 2))| ≤ C * |p.1| ^ (c ^ 2) ∧
        -- L.1648
        |(r p)⁻¹ * partialV D r p - (-p.1 / 2)⁻¹ * dvRA c Λ p| ≤
          C * (|p.1| ^ (1 - α) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))) ∧
      (∀ p ∈ RV,
        -- `C0 estimates II`
        C⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ C * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ C * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ C * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ C * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ C * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          C * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ C * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) ∧
      ContDiffOn ℝ 2 (dU (dV φV)) P ∧ ContDiffOn ℝ 2 (dU (dV lΩV)) P ∧
      ContDiffOn ℝ 3 (dU (dV rV)) P ∧
      ∀ u ∈ Set.Ico uIn 0,
        -- `phi on C0-`
        C⁻¹ * |Real.log (-u)| ≤ |φV (u, 0)| ∧ |φV (u, 0)| ≤ C * |Real.log (-u)| ∧
        C⁻¹ * |u|⁻¹ ≤ |dU φV (u, 0)| ∧ |dU φV (u, 0)| ≤ C * |u|⁻¹ ∧
        |dV φV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV (dV φV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dV (dV (dV φV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dU (dV φV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 - 1) ∧
        |dU (dV (dV φV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) - 1) ∧
        |dV (dV (dU (dV φV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) - 1) ∧
        -- `r on C0-`
        |rV (u, 0) - -u / 2| ≤ C * |u| ^ (c ^ 2 + 2) ∧
        |dU rV (u, 0) + 1 / 2| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV rV (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
          C * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
        -- `der r on C0-`
        |rV (u, 0)| ≤ C * |u| ∧
        |dV rV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 + 1) ∧
        |dV (dV rV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) + 1) ∧
        |dV (dV (dV rV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) + 1) ∧
        |dV (dV (dV (dV rV))) (u, 0)| ≤ C * |u| ^ (4 * (c ^ 2 + 1) + 1) ∧
        |dU rV (u, 0)| ≤ C ∧
        |dU (dV rV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dU (dV (dV rV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dU (dV (dV (dV rV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dV (dV (dV (dU (dV rV)))) (u, 0)| ≤ C * |u| ^ (4 * (c ^ 2 + 1)) ∧
        -- `Omega on C0-`
        C⁻¹ * |u| ^ (c ^ 2) ≤ Ω2V (u, 0) ∧ Ω2V (u, 0) ≤ C * |u| ^ (c ^ 2) ∧
        |dU Ω2V (u, 0)| ≤ C * |u| ^ (c ^ 2 - 1) ∧
        |dV lΩV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV (dV lΩV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dV (dV (dV lΩV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dU (dV lΩV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 - 1) ∧
        |dU (dV (dV lΩV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) - 1) ∧
        |dV (dV (dU (dV lΩV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) - 1) ∧
        -- limit of `approx formula for gamma in RII` at `V = 0`
        |Ω2V (u, 0) / dV rV (u, 0) - 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| ≤
          C * (|4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| * |u| ^ (2 - α)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.regionIIExistence n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
