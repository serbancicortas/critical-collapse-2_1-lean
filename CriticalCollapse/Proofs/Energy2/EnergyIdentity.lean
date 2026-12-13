module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# L22-ENERGY: the two energy identities of Proposition 4.2 and their integration

Graph nodes
* `P:energy-estimates-ii-proposition#energy-identity-dV-and-integration` (L.1510–1512);
* `P:energy-estimates-ii-proposition#energy-identity-du-and-integration` (L.1520–1522)

of `source/amendments/main-2026-12-04.tex`.

Both nodes start from `wave eq for psi II` (L.1489–1491), written in the `(u, V)` chart:
`2 ∂_u ∂_V ψ - |u|⁻¹ ∂_V ψ + (2n |u|⁻¹ |V|^{2n-1} + κ |u|^{c²+1}) ∂_u ψ = 2n |V|^{2n-1} Err`.
Partials are the frozen within-domain carriers `partialU D`, `partialV D` (first slot `u`, second
slot `V`), taken within the integration domain `D = ℛ^II_{u,V}` as in the pending
`regionIIEnergyEstimate`.

Carrier convention. The Section 4 carriers (`regionIIRect`, `uCurve`, `vCurve`, `coordV`) are
pending and not importable from the prover tree. The domain `D` and the curve maps
`u_𝒞(·)`, `V_𝒞(·)` are therefore arbitrary here; the theorems use only the following
properties of `D = ℛ^II_{u,V}` (L.1494–1496), which the consumer discharges for the concrete set:
* `UniqueDiffOn ℝ D` and, for the `∂_u ψ` identity, `D ⊆ closure (interior D)` (symmetry of mixed
  within-domain partials) and `u' < 0` on `D` (`ℛ^II ⊆ {u < 0}`);
* the characteristic segments used by the iterated integrals of L.1496 lie in `D`:
  `{u' ∈ [u, u_𝒞(V')]} × {V'}` for `V' ∈ [V_𝒞(u), V]` (the `∂_V ψ` identity), and
  `{u'} × [V_𝒞(u'), V]` for `u' ∈ [u, u_𝒞(V)]` (the `∂_u ψ` identity).
`κ`, `c` are arbitrary reals (the identities hold for every value, in particular for
`κ = κ_{Λ,n} = kappaLN n c Λ`); `n` is a natural number with `N = (n : ℝ)` as in the pending
statement.
-/

namespace CriticalCollapse
namespace Energy2

open Set intervalIntegral

/-! ## FTC along characteristic segments for within-domain partials -/

/-- FTC along a `u`-segment inside `D`: for `g ∈ C¹(D)` (within-domain), and a segment
`[a, b] × {V}` contained in `D`, `∫_a^b ∂_u g (t, V) dt = g (b, V) - g (a, V)`. -/
theorem integral_partialU_segment {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hg : ContDiffOn ℝ 1 g D) {a b V : ℝ} (hseg : ∀ t ∈ uIcc a b, (t, V) ∈ D) :
    ∫ t in a..b, partialU D g (t, V) = g (b, V) - g (a, V) := by
  have hmaps : MapsTo (fun t : ℝ => (t, V)) (uIcc a b) D := fun t ht => hseg t ht
  have hcont_line : ContinuousOn (fun t : ℝ => (t, V)) (uIcc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hcont : ContinuousOn (fun t => g (t, V)) (uIcc a b) :=
    hg.continuousOn.comp hcont_line hmaps
  have hpart : ContinuousOn (partialU D g) D :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hg) hD).continuousOn
  have hint : IntervalIntegrable (fun t => partialU D g (t, V)) MeasureTheory.volume a b :=
    (hpart.comp hcont_line hmaps).intervalIntegrable
  refine integral_eq_sub_of_hasDeriv_right hcont (fun x hx => ?_) hint
  have hxI : x ∈ uIcc a b := by
    rw [uIcc]; exact Ioo_subset_Icc_self hx
  have hdiff : DifferentiableWithinAt ℝ g D (x, V) :=
    hg.differentiableOn (by norm_num) _ (hseg x hxI)
  have hl : HasDerivWithinAt (fun t : ℝ => (t, V)) ((1 : ℝ), (0 : ℝ)) (uIcc a b) x :=
    (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ V)
  have h1 : HasDerivWithinAt (fun t => g (t, V)) (partialU D g (x, V)) (uIcc a b) x :=
    hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt x hl hmaps
  have hnhds : uIcc a b ∈ nhds x := by
    rw [uIcc]; exact Icc_mem_nhds hx.1 hx.2
  exact (h1.hasDerivAt hnhds).hasDerivWithinAt

/-- FTC along a `V`-segment inside `D`: for `g ∈ C¹(D)` (within-domain), and a segment
`{u} × [a, b]` contained in `D`, `∫_a^b ∂_V g (u, t) dt = g (u, b) - g (u, a)`. -/
theorem integral_partialV_segment {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hg : ContDiffOn ℝ 1 g D) {a b u : ℝ} (hseg : ∀ t ∈ uIcc a b, (u, t) ∈ D) :
    ∫ t in a..b, partialV D g (u, t) = g (u, b) - g (u, a) := by
  have hmaps : MapsTo (fun t : ℝ => (u, t)) (uIcc a b) D := fun t ht => hseg t ht
  have hcont_line : ContinuousOn (fun t : ℝ => (u, t)) (uIcc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hcont : ContinuousOn (fun t => g (u, t)) (uIcc a b) :=
    hg.continuousOn.comp hcont_line hmaps
  have hpart : ContinuousOn (partialV D g) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hg) hD).continuousOn
  have hint : IntervalIntegrable (fun t => partialV D g (u, t)) MeasureTheory.volume a b :=
    (hpart.comp hcont_line hmaps).intervalIntegrable
  refine integral_eq_sub_of_hasDeriv_right hcont (fun x hx => ?_) hint
  have hxI : x ∈ uIcc a b := by
    rw [uIcc]; exact Ioo_subset_Icc_self hx
  have hdiff : DifferentiableWithinAt ℝ g D (u, x) :=
    hg.differentiableOn (by norm_num) _ (hseg x hxI)
  have hl : HasDerivWithinAt (fun t : ℝ => (u, t)) ((0 : ℝ), (1 : ℝ)) (uIcc a b) x :=
    (hasDerivWithinAt_const x _ u).prodMk (hasDerivWithinAt_id x _)
  have h1 : HasDerivWithinAt (fun t => g (u, t)) (partialV D g (u, x)) (uIcc a b) x :=
    hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt x hl hmaps
  have hnhds : uIcc a b ∈ nhds x := by
    rw [uIcc]; exact Icc_mem_nhds hx.1 hx.2
  exact (h1.hasDerivAt hnhds).hasDerivWithinAt

/-! ## The `∂_V ψ` energy identity -/

/-- Pointwise `∂_V ψ` identity (L.1510–1511): multiplying `wave eq for psi II` at `q` by
`-∂_V ψ` gives
`-∂_u (∂_V ψ)² + |u|⁻¹ (∂_V ψ)² - κ |u|^{c²+1} ∂_u ψ ∂_V ψ - 2n |u|⁻¹ |V|^{2n-1} ∂_u ψ ∂_V ψ
  = -2n |V|^{2n-1} Err ∂_V ψ`. -/
theorem energyIdentityDV_pointwise (n : ℕ) (c κ : ℝ) {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ)
    {q : ℝ × ℝ} (hDq : UniqueDiffWithinAt ℝ D q)
    (hdiff : DifferentiableWithinAt ℝ (partialV D ψ) D q)
    (heq : 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) :
    -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
        κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
        2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * partialU D ψ q * partialV D ψ q =
      -2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q * partialV D ψ q := by
  rw [DoubleNull.partialU_sq hDq hdiff]
  linear_combination (-partialV D ψ q) * heq

/-- Graph node `P:energy-estimates-ii-proposition#energy-identity-dV-and-integration`
(`source/amendments/main-2026-12-04.tex` L.1510–1512): let `ψ ∈ C²(D)` (within-domain
partials, `D` with unique derivatives) solve `wave eq for psi II` at every point of `D`. Then
(i) at every point of `D`,
`-∂_u (∂_V ψ)² + |u|⁻¹ (∂_V ψ)² - κ |u|^{c²+1} ∂_u ψ ∂_V ψ - 2n |u|⁻¹ |V|^{2n-1} ∂_u ψ ∂_V ψ
  = -2n |V|^{2n-1} Err ∂_V ψ`;
(ii) integrating (i) over `ℛ^II_{u,V}` in the iterated form of L.1496 (`u'` from `u` to
`u_𝒞(V')`, then `V'` from `V_𝒞(u)` to `V`), provided these `u`-segments lie in `D`:
`∫_{V_𝒞(u)}^V ((∂_V ψ)²(u, V') - (∂_V ψ)²(u_𝒞(V'), V')) dV'
  = ∫_{V_𝒞(u)}^V ∫_u^{u_𝒞(V')} (-|u'|⁻¹ (∂_V ψ)² + κ |u'|^{c²+1} ∂_u ψ ∂_V ψ
      + 2n |u'|⁻¹ |V'|^{2n-1} ∂_u ψ ∂_V ψ - 2n |V'|^{2n-1} Err ∂_V ψ)(u', V') du' dV'`,
i.e. the integrated identity behind `a priori estimate dV psi`, with the boundary term
`(∂_V ψ)²(u_𝒞(V'), V')` on `𝒞`. -/
theorem energyIdentityDVAndIntegration (n : ℕ) (c κ : ℝ) {D : Set (ℝ × ℝ)}
    (ψ Err : ℝ × ℝ → ℝ) (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D)
    (heq : ∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) :
    (∀ q ∈ D,
      -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
          κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
          2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * partialU D ψ q * partialV D ψ q =
        -2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q * partialV D ψ q) ∧
    ∀ (u V : ℝ) (uC VC : ℝ → ℝ),
      (∀ V' ∈ uIcc (VC u) V, ∀ u' ∈ uIcc u (uC V'), (u', V') ∈ D) →
      (∫ V' in VC u..V, (partialV D ψ (u, V') ^ 2 - partialV D ψ (uC V', V') ^ 2)) =
        ∫ V' in VC u..V, ∫ u' in u..uC V',
          (-|u'|⁻¹ * partialV D ψ (u', V') ^ 2 +
            κ * |u'| ^ (c ^ 2 + 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * (n : ℝ) * |u'|⁻¹ * |V'| ^ (2 * (n : ℝ) - 1) *
              partialU D ψ (u', V') * partialV D ψ (u', V') -
            2 * (n : ℝ) * |V'| ^ (2 * (n : ℝ) - 1) * Err (u', V') * partialV D ψ (u', V')) := by
  have hdV : ContDiffOn ℝ 1 (partialV D ψ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hψ.of_le (by norm_num)) hD
  have hpt : ∀ q ∈ D,
      -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
          κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
          2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * partialU D ψ q * partialV D ψ q =
        -2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q * partialV D ψ q := fun q hq =>
    energyIdentityDV_pointwise n c κ ψ Err (hD q hq)
      (hdV.differentiableOn (by norm_num) q hq) (heq q hq)
  refine ⟨hpt, fun u V uC VC hseg => ?_⟩
  refine integral_congr (fun V' hV' => ?_)
  have hg : ContDiffOn ℝ 1 (fun p => partialV D ψ p ^ 2) D := hdV.pow 2
  have hftc := integral_partialU_segment hD hg (a := u) (b := uC V') (V := V')
    (fun t ht => hseg V' hV' t ht)
  rw [← neg_sub, ← hftc, ← intervalIntegral.integral_neg]
  refine integral_congr (fun u' hu' => ?_)
  have h := hpt (u', V') (hseg V' hV' u' hu')
  linear_combination h

/-! ## The `∂_u ψ` energy identity -/

/-- Core of the `∂_u ψ` identity at a point `q` of `D` with `q.1 < 0`:
`|u|^{c²} ∂_V ((∂_u ψ)²) + (κ |u|^{2c²+1} + 2n |u|^{c²-1} |V|^{2n-1}) (∂_u ψ)²
  - |u|^{c²-1} ∂_u ψ ∂_V ψ = 2n |u|^{c²} |V|^{2n-1} Err ∂_u ψ`. -/
theorem energyIdentityDu_core (n : ℕ) (c κ : ℝ) {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ)
    (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D) {q : ℝ × ℝ} (hq : q ∈ D)
    (hqi : q ∈ closure (interior D)) (hq1 : q.1 < 0)
    (heq : 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) :
    |q.1| ^ (c ^ 2) * partialV D (fun p => partialU D ψ p ^ 2) q +
        (κ * |q.1| ^ (2 * c ^ 2 + 1) +
            2 * (n : ℝ) * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * (n : ℝ) - 1)) *
          partialU D ψ q ^ 2 -
        |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
      2 * (n : ℝ) * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q *
        partialU D ψ q := by
  have hdU : DifferentiableWithinAt ℝ (partialU D ψ) D q :=
    DoubleNull.differentiableWithinAt_partialU hψ hD hq
  have hcomm : partialV D (partialU D ψ) q = partialU D (partialV D ψ) q :=
    (DoubleNull.partialU_partialV_comm hψ hD hq hqi).symm
  have habs : 0 < |q.1| := abs_pos.mpr hq1.ne
  have e1 : |q.1| ^ (c ^ 2 - 1) = |q.1| ^ (c ^ 2) * |q.1|⁻¹ := by
    rw [Real.rpow_sub_one habs.ne', div_eq_mul_inv]
  have e2 : |q.1| ^ (2 * c ^ 2 + 1) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 + 1) := by
    rw [← Real.rpow_add habs]; ring_nf
  rw [DoubleNull.partialV_sq (hD q hq) hdU, hcomm, e1, e2]
  linear_combination (|q.1| ^ (c ^ 2) * partialU D ψ q) * heq

/-- Pointwise `∂_u ψ` identity (L.1520–1521), with the weight inside the derivative as in the
source: at `q ∈ D` with `q.1 < 0`,
`∂_V (|u|^{c²} (∂_u ψ)²) + (κ |u|^{2c²+1} + 2n |u|^{c²-1} |V|^{2n-1}) (∂_u ψ)²
  - |u|^{c²-1} ∂_u ψ ∂_V ψ = 2n |u|^{c²} |V|^{2n-1} Err ∂_u ψ`. -/
theorem energyIdentityDu_pointwise (n : ℕ) (c κ : ℝ) {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ)
    (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D) {q : ℝ × ℝ} (hq : q ∈ D)
    (hqi : q ∈ closure (interior D)) (hq1 : q.1 < 0)
    (heq : 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) :
    partialV D (fun p => |p.1| ^ (c ^ 2) * partialU D ψ p ^ 2) q +
        (κ * |q.1| ^ (2 * c ^ 2 + 1) +
            2 * (n : ℝ) * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * (n : ℝ) - 1)) *
          partialU D ψ q ^ 2 -
        |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
      2 * (n : ℝ) * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q *
        partialU D ψ q := by
  have hdU : DifferentiableWithinAt ℝ (partialU D ψ) D q :=
    DoubleNull.differentiableWithinAt_partialU hψ hD hq
  have hdU2 : DifferentiableWithinAt ℝ (fun p => partialU D ψ p ^ 2) D q := hdU.pow 2
  have hne : q.1 ≠ 0 := hq1.ne
  have hφ : DifferentiableAt ℝ (fun x : ℝ => |x| ^ (c ^ 2)) q.1 :=
    (differentiableAt_abs hne).rpow_const (Or.inl (abs_ne_zero.mpr hne))
  have hF : HasFDerivAt (fun p : ℝ × ℝ => |p.1| ^ (c ^ 2))
      (deriv (fun x : ℝ => |x| ^ (c ^ 2)) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hφ.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_fst)
  have hw : partialV D (fun p : ℝ × ℝ => |p.1| ^ (c ^ 2)) q = 0 := by
    rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hF.hasFDerivWithinAt (hD q hq)]
    simp
  rw [DoubleNull.partialV_mul (hD q hq) hF.differentiableAt.differentiableWithinAt hdU2, hw,
    zero_mul, zero_add]
  exact energyIdentityDu_core n c κ ψ Err hD hψ hq hqi hq1 heq

/-- Graph node `P:energy-estimates-ii-proposition#energy-identity-du-and-integration`
(`source/amendments/main-2026-12-04.tex` L.1520–1522): let `ψ ∈ C²(D)` (within-domain partials,
`D` with unique derivatives, `D ⊆ closure (interior D)`, `u < 0` on `D`) solve
`wave eq for psi II` at every point of `D`. Then
(i) at every point of `D`,
`∂_V (|u|^{c²} (∂_u ψ)²) + (κ |u|^{2c²+1} + 2n |u|^{c²-1} |V|^{2n-1}) (∂_u ψ)²
  - |u|^{c²-1} ∂_u ψ ∂_V ψ = 2n |u|^{c²} |V|^{2n-1} Err ∂_u ψ`;
(ii) integrating (i) over `ℛ^II_{u,V}` in the iterated form of L.1496 (`V'` from `V_𝒞(u')` to
`V`, then `u'` from `u` to `u_𝒞(V)`), provided these `V`-segments lie in `D`:
`∫_u^{u_𝒞(V)} (|u'|^{c²} (∂_u ψ)²(u', V) - |u'|^{c²} (∂_u ψ)²(u', V_𝒞(u'))) du'
  = ∫_u^{u_𝒞(V)} ∫_{V_𝒞(u')}^V (-(κ |u'|^{2c²+1} + 2n |u'|^{c²-1} |V'|^{2n-1}) (∂_u ψ)²
      + |u'|^{c²-1} ∂_u ψ ∂_V ψ + 2n |u'|^{c²} |V'|^{2n-1} Err ∂_u ψ)(u', V') dV' du'`,
the integrated identity behind `a priori estimate du psi`, with boundary term on `𝒞`
`|u'|^{c²} (∂_u ψ)²(u', V_𝒞(u'))`; its first bulk term is the non-negative one that the source
discards (see `energyIdentityDu_discard`). -/
theorem energyIdentityDuAndIntegration (n : ℕ) (c κ : ℝ) {D : Set (ℝ × ℝ)}
    (ψ Err : ℝ × ℝ → ℝ) (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hneg : ∀ q ∈ D, q.1 < 0) (hψ : ContDiffOn ℝ 2 ψ D)
    (heq : ∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) :
    (∀ q ∈ D,
      partialV D (fun p => |p.1| ^ (c ^ 2) * partialU D ψ p ^ 2) q +
          (κ * |q.1| ^ (2 * c ^ 2 + 1) +
              2 * (n : ℝ) * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * (n : ℝ) - 1)) *
            partialU D ψ q ^ 2 -
          |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
        2 * (n : ℝ) * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q *
          partialU D ψ q) ∧
    ∀ (u V : ℝ) (uC VC : ℝ → ℝ),
      (∀ u' ∈ uIcc u (uC V), ∀ V' ∈ uIcc (VC u') V, (u', V') ∈ D) →
      (∫ u' in u..uC V, (|u'| ^ (c ^ 2) * partialU D ψ (u', V) ^ 2 -
          |u'| ^ (c ^ 2) * partialU D ψ (u', VC u') ^ 2)) =
        ∫ u' in u..uC V, ∫ V' in VC u'..V,
          (-(κ * |u'| ^ (2 * c ^ 2 + 1) +
              2 * (n : ℝ) * |u'| ^ (c ^ 2 - 1) * |V'| ^ (2 * (n : ℝ) - 1)) *
              partialU D ψ (u', V') ^ 2 +
            |u'| ^ (c ^ 2 - 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * (n : ℝ) * |u'| ^ (c ^ 2) * |V'| ^ (2 * (n : ℝ) - 1) * Err (u', V') *
              partialU D ψ (u', V')) := by
  refine ⟨fun q hq => energyIdentityDu_pointwise n c κ ψ Err hD hψ hq (hint hq) (hneg q hq)
    (heq q hq), fun u V uC VC hseg => ?_⟩
  have hdU : ContDiffOn ℝ 1 (partialU D ψ) D :=
    DoubleNull.contDiffOn_partialU (n := 1) (hψ.of_le (by norm_num)) hD
  have hg : ContDiffOn ℝ 1 (fun p => partialU D ψ p ^ 2) D := hdU.pow 2
  refine integral_congr (fun u' hu' => ?_)
  have hftc := integral_partialV_segment hD hg (a := VC u') (b := V) (u := u')
    (fun t ht => hseg u' hu' t ht)
  rw [← mul_sub, ← hftc, ← intervalIntegral.integral_const_mul]
  refine integral_congr (fun V' hV' => ?_)
  have hq : (u', V') ∈ D := hseg u' hu' V' hV'
  have h := energyIdentityDu_core n c κ ψ Err hD hψ hq (hint hq) (hneg _ hq) (heq _ hq)
  linear_combination h

/-- Discarding the non-negative bulk term (L.1521–1522: "The second term on the LHS leads to a
non-negative bulk term, which we discard"), along one `V`-segment `{u'} × [V₀, V]` of `D`: for
`κ ≥ 0` (true for `κ_{Λ,n}`) and `n ≥ 1`,
`|u'|^{c²} (∂_u ψ)²(u', V) ≤ |u'|^{c²} (∂_u ψ)²(u', V₀)
  + ∫_{V₀}^V (|u'|^{c²-1} ∂_u ψ ∂_V ψ + 2n |u'|^{c²} |V'|^{2n-1} Err ∂_u ψ)(u', V') dV'`.
With `V₀ = V_𝒞(u')` this is the inner integral of `a priori estimate du psi` before the outer
`u'`-integration. -/
theorem energyIdentityDu_discard (n : ℕ) (hn : 1 ≤ n) (c κ : ℝ) (hκ : 0 ≤ κ)
    {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ) (hD : UniqueDiffOn ℝ D)
    (hint : D ⊆ closure (interior D)) (hneg : ∀ q ∈ D, q.1 < 0) (hψ : ContDiffOn ℝ 2 ψ D)
    (heq : ∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q)
    (u' V₀ V : ℝ) (hle : V₀ ≤ V) (hseg : ∀ V' ∈ Icc V₀ V, (u', V') ∈ D) :
    |u'| ^ (c ^ 2) * partialU D ψ (u', V) ^ 2 ≤
      |u'| ^ (c ^ 2) * partialU D ψ (u', V₀) ^ 2 +
        ∫ V' in V₀..V,
          (|u'| ^ (c ^ 2 - 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * (n : ℝ) * |u'| ^ (c ^ 2) * |V'| ^ (2 * (n : ℝ) - 1) * Err (u', V') *
              partialU D ψ (u', V')) := by
  have hseg' : ∀ t ∈ uIcc V₀ V, (u', t) ∈ D := by
    intro t ht; rw [uIcc_of_le hle] at ht; exact hseg t ht
  have hdU : ContDiffOn ℝ 1 (partialU D ψ) D :=
    DoubleNull.contDiffOn_partialU (n := 1) (hψ.of_le (by norm_num)) hD
  have hg : ContDiffOn ℝ 1 (fun p => partialU D ψ p ^ 2) D := hdU.pow 2
  have hftc := integral_partialV_segment hD hg (a := V₀) (b := V) (u := u') hseg'
  have hmaps : MapsTo (fun t : ℝ => (u', t)) (uIcc V₀ V) D := fun t ht => hseg' t ht
  have hline : ContinuousOn (fun t : ℝ => (u', t)) (uIcc V₀ V) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hpV : ContinuousOn (partialV D (fun p => partialU D ψ p ^ 2)) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hg) hD).continuousOn
  have hdUc : ContinuousOn (fun t : ℝ => partialU D ψ (u', t)) (uIcc V₀ V) :=
    hdU.continuousOn.comp hline hmaps
  have hfc : ContinuousOn
      (fun t : ℝ => |u'| ^ (c ^ 2) * partialV D (fun p => partialU D ψ p ^ 2) (u', t))
      (uIcc V₀ V) :=
    continuousOn_const.mul (hpV.comp hline hmaps)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : Continuous (fun t : ℝ => |t| ^ (2 * (n : ℝ) - 1)) :=
    (Real.continuous_rpow_const (by linarith)).comp continuous_abs
  have hBc : ContinuousOn
      (fun t : ℝ => (κ * |u'| ^ (2 * c ^ 2 + 1) +
          2 * (n : ℝ) * |u'| ^ (c ^ 2 - 1) * |t| ^ (2 * (n : ℝ) - 1)) *
        partialU D ψ (u', t) ^ 2) (uIcc V₀ V) :=
    (continuousOn_const.add (continuousOn_const.mul hpow.continuousOn)).mul (hdUc.pow 2)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (hfc.intervalIntegrable (μ := MeasureTheory.volume))
    ((hfc.add hBc).intervalIntegrable (μ := MeasureTheory.volume)) (fun t _ => by
      have hB : 0 ≤ (κ * |u'| ^ (2 * c ^ 2 + 1) +
          2 * (n : ℝ) * |u'| ^ (c ^ 2 - 1) * |t| ^ (2 * (n : ℝ) - 1)) *
            partialU D ψ (u', t) ^ 2 := by
        apply mul_nonneg _ (sq_nonneg _)
        apply add_nonneg (mul_nonneg hκ (Real.rpow_nonneg (abs_nonneg _) _))
        have h0 : (0 : ℝ) ≤ n := by linarith
        have h1 := Real.rpow_nonneg (abs_nonneg u') (c ^ 2 - 1)
        have h2 := Real.rpow_nonneg (abs_nonneg t) (2 * (n : ℝ) - 1)
        positivity
      simp only [Pi.add_apply]
      linarith)
  have hcongr : (∫ t in V₀..V,
      (|u'| ^ (c ^ 2) * partialV D (fun p => partialU D ψ p ^ 2) (u', t) +
        (κ * |u'| ^ (2 * c ^ 2 + 1) +
          2 * (n : ℝ) * |u'| ^ (c ^ 2 - 1) * |t| ^ (2 * (n : ℝ) - 1)) *
            partialU D ψ (u', t) ^ 2)) =
      ∫ V' in V₀..V,
        (|u'| ^ (c ^ 2 - 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
          2 * (n : ℝ) * |u'| ^ (c ^ 2) * |V'| ^ (2 * (n : ℝ) - 1) * Err (u', V') *
            partialU D ψ (u', V')) := by
    refine integral_congr (fun t ht => ?_)
    have hq : (u', t) ∈ D := hseg' t ht
    have h := energyIdentityDu_core n c κ ψ Err hD hψ hq (hint hq) (hneg _ hq) (heq _ hq)
    linear_combination h
  have hkey : ∫ t in V₀..V, |u'| ^ (c ^ 2) * partialV D (fun p => partialU D ψ p ^ 2) (u', t) =
      |u'| ^ (c ^ 2) * partialU D ψ (u', V) ^ 2 - |u'| ^ (c ^ 2) * partialU D ψ (u', V₀) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hftc]; ring
  simp only [Pi.add_apply] at hmono
  rw [hkey, hcongr] at hmono
  linarith

end Energy2
end CriticalCollapse
