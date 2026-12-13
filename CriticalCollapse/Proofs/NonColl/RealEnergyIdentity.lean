module

public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Energy2 intervalIntegral

/-- The outgoing pointwise multiplier identity (source L.1510–1512). -/
private theorem realEnergyDVPointwise (m c κ : ℝ) {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ)
    {q : ℝ × ℝ} (hDq : UniqueDiffWithinAt ℝ D q)
    (hdiff : DifferentiableWithinAt ℝ (partialV D ψ) D q)
    (heq : 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * m * |q.2| ^ (2 * m - 1) * Err q) :
    -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
        κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
        2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * partialU D ψ q * partialV D ψ q =
      -2 * m * |q.2| ^ (2 * m - 1) * Err q * partialV D ψ q := by
  rw [DoubleNull.partialU_sq hDq hdiff]
  linear_combination (-partialV D ψ q) * heq

/-- Graph node L94-AUDIT (real outgoing multiplier)
(`source/amendments/main-2026-12-04.tex` L.1510–1512): let `ψ ∈ C²(D)` (within-domain
partials, `D` with unique derivatives) solve `wave eq for psi II` at every point of `D`. Then
(i) at every point of `D`,
`-∂_u (∂_V ψ)² + |u|⁻¹ (∂_V ψ)² - κ |u|^{c²+1} ∂_u ψ ∂_V ψ - 2m |u|⁻¹ |V|^{2m-1} ∂_u ψ ∂_V ψ
  = -2m |V|^{2m-1} Err ∂_V ψ`;
(ii) integrating (i) over `ℛ^II_{u,V}` in the iterated form of L.1496 (`u'` from `u` to
`u_𝒞(V')`, then `V'` from `V_𝒞(u)` to `V`), provided these `u`-segments lie in `D`:
`∫_{V_𝒞(u)}^V ((∂_V ψ)²(u, V') - (∂_V ψ)²(u_𝒞(V'), V')) dV'
  = ∫_{V_𝒞(u)}^V ∫_u^{u_𝒞(V')} (-|u'|⁻¹ (∂_V ψ)² + κ |u'|^{c²+1} ∂_u ψ ∂_V ψ
      + 2m |u'|⁻¹ |V'|^{2m-1} ∂_u ψ ∂_V ψ - 2m |V'|^{2m-1} Err ∂_V ψ)(u', V') du' dV'`,
i.e. the integrated identity behind `a priori estimate dV psi`, with the boundary term
`(∂_V ψ)²(u_𝒞(V'), V')` on `𝒞`. -/
theorem l94Audit_realEnergyDV (m c κ : ℝ) {D : Set (ℝ × ℝ)}
    (ψ Err : ℝ × ℝ → ℝ) (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D)
    (heq : ∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * m * |q.2| ^ (2 * m - 1) * Err q) :
    (∀ q ∈ D,
      -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
          κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
          2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * partialU D ψ q * partialV D ψ q =
        -2 * m * |q.2| ^ (2 * m - 1) * Err q * partialV D ψ q) ∧
    ∀ (u V : ℝ) (uC VC : ℝ → ℝ),
      (∀ V' ∈ uIcc (VC u) V, ∀ u' ∈ uIcc u (uC V'), (u', V') ∈ D) →
      (∫ V' in VC u..V, (partialV D ψ (u, V') ^ 2 - partialV D ψ (uC V', V') ^ 2)) =
        ∫ V' in VC u..V, ∫ u' in u..uC V',
          (-|u'|⁻¹ * partialV D ψ (u', V') ^ 2 +
            κ * |u'| ^ (c ^ 2 + 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * m * |u'|⁻¹ * |V'| ^ (2 * m - 1) *
              partialU D ψ (u', V') * partialV D ψ (u', V') -
            2 * m * |V'| ^ (2 * m - 1) * Err (u', V') * partialV D ψ (u', V')) := by
  have hdV : ContDiffOn ℝ 1 (partialV D ψ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hψ.of_le (by norm_num)) hD
  have hpt : ∀ q ∈ D,
      -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
          κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
          2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * partialU D ψ q * partialV D ψ q =
        -2 * m * |q.2| ^ (2 * m - 1) * Err q * partialV D ψ q := fun q hq =>
    realEnergyDVPointwise m c κ ψ Err (hD q hq)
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

/-- Core of the `∂_u ψ` identity at a point `q` of `D` with `q.1 < 0`:
`|u|^{c²} ∂_V ((∂_u ψ)²) + (κ |u|^{2c²+1} + 2m |u|^{c²-1} |V|^{2m-1}) (∂_u ψ)²
  - |u|^{c²-1} ∂_u ψ ∂_V ψ = 2m |u|^{c²} |V|^{2m-1} Err ∂_u ψ`. -/
private theorem realEnergyDuCore (m c κ : ℝ) {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ)
    (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D) {q : ℝ × ℝ} (hq : q ∈ D)
    (hqi : q ∈ closure (interior D)) (hq1 : q.1 < 0)
    (heq : 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * m * |q.2| ^ (2 * m - 1) * Err q) :
    |q.1| ^ (c ^ 2) * partialV D (fun p => partialU D ψ p ^ 2) q +
        (κ * |q.1| ^ (2 * c ^ 2 + 1) +
            2 * m * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * m - 1)) *
          partialU D ψ q ^ 2 -
        |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
      2 * m * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * m - 1) * Err q *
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
`∂_V (|u|^{c²} (∂_u ψ)²) + (κ |u|^{2c²+1} + 2m |u|^{c²-1} |V|^{2m-1}) (∂_u ψ)²
  - |u|^{c²-1} ∂_u ψ ∂_V ψ = 2m |u|^{c²} |V|^{2m-1} Err ∂_u ψ`. -/
private theorem realEnergyDuPointwise (m c κ : ℝ) {D : Set (ℝ × ℝ)} (ψ Err : ℝ × ℝ → ℝ)
    (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D) {q : ℝ × ℝ} (hq : q ∈ D)
    (hqi : q ∈ closure (interior D)) (hq1 : q.1 < 0)
    (heq : 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * m * |q.2| ^ (2 * m - 1) * Err q) :
    partialV D (fun p => |p.1| ^ (c ^ 2) * partialU D ψ p ^ 2) q +
        (κ * |q.1| ^ (2 * c ^ 2 + 1) +
            2 * m * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * m - 1)) *
          partialU D ψ q ^ 2 -
        |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
      2 * m * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * m - 1) * Err q *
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
  exact realEnergyDuCore m c κ ψ Err hD hψ hq hqi hq1 heq

/-- Graph node L94-AUDIT (real incoming multiplier)
(`source/amendments/main-2026-12-04.tex` L.1520–1522): let `ψ ∈ C²(D)` (within-domain partials,
`D` with unique derivatives, `D ⊆ closure (interior D)`, `u < 0` on `D`) solve
`wave eq for psi II` at every point of `D`. Then
(i) at every point of `D`,
`∂_V (|u|^{c²} (∂_u ψ)²) + (κ |u|^{2c²+1} + 2m |u|^{c²-1} |V|^{2m-1}) (∂_u ψ)²
  - |u|^{c²-1} ∂_u ψ ∂_V ψ = 2m |u|^{c²} |V|^{2m-1} Err ∂_u ψ`;
(ii) integrating (i) over `ℛ^II_{u,V}` in the iterated form of L.1496 (`V'` from `V_𝒞(u')` to
`V`, then `u'` from `u` to `u_𝒞(V)`), provided these `V`-segments lie in `D`:
`∫_u^{u_𝒞(V)} (|u'|^{c²} (∂_u ψ)²(u', V) - |u'|^{c²} (∂_u ψ)²(u', V_𝒞(u'))) du'
  = ∫_u^{u_𝒞(V)} ∫_{V_𝒞(u')}^V (-(κ |u'|^{2c²+1} + 2m |u'|^{c²-1} |V'|^{2m-1}) (∂_u ψ)²
      + |u'|^{c²-1} ∂_u ψ ∂_V ψ + 2m |u'|^{c²} |V'|^{2m-1} Err ∂_u ψ)(u', V') dV' du'`,
the integrated identity behind `a priori estimate du psi`, with boundary term on `𝒞`
`|u'|^{c²} (∂_u ψ)²(u', V_𝒞(u'))`; its first bulk term is the non-negative one that the source
discards (source L.1521–1522). -/
theorem l94Audit_realEnergyDu (m c κ : ℝ) {D : Set (ℝ × ℝ)}
    (ψ Err : ℝ × ℝ → ℝ) (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hneg : ∀ q ∈ D, q.1 < 0) (hψ : ContDiffOn ℝ 2 ψ D)
    (heq : ∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * m * |q.2| ^ (2 * m - 1) * Err q) :
    (∀ q ∈ D,
      partialV D (fun p => |p.1| ^ (c ^ 2) * partialU D ψ p ^ 2) q +
          (κ * |q.1| ^ (2 * c ^ 2 + 1) +
              2 * m * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * m - 1)) *
            partialU D ψ q ^ 2 -
          |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
        2 * m * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * m - 1) * Err q *
          partialU D ψ q) ∧
    ∀ (u V : ℝ) (uC VC : ℝ → ℝ),
      (∀ u' ∈ uIcc u (uC V), ∀ V' ∈ uIcc (VC u') V, (u', V') ∈ D) →
      (∫ u' in u..uC V, (|u'| ^ (c ^ 2) * partialU D ψ (u', V) ^ 2 -
          |u'| ^ (c ^ 2) * partialU D ψ (u', VC u') ^ 2)) =
        ∫ u' in u..uC V, ∫ V' in VC u'..V,
          (-(κ * |u'| ^ (2 * c ^ 2 + 1) +
              2 * m * |u'| ^ (c ^ 2 - 1) * |V'| ^ (2 * m - 1)) *
              partialU D ψ (u', V') ^ 2 +
            |u'| ^ (c ^ 2 - 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * m * |u'| ^ (c ^ 2) * |V'| ^ (2 * m - 1) * Err (u', V') *
              partialU D ψ (u', V')) := by
  refine ⟨fun q hq => realEnergyDuPointwise m c κ ψ Err hD hψ hq (hint hq) (hneg q hq)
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
  have h := realEnergyDuCore m c κ ψ Err hD hψ hq (hint hq) (hneg _ hq) (heq _ hq)
  linear_combination h

end CriticalCollapse.NonColl
