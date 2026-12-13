module

public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra
public import CriticalCollapse.Proofs.RiiOwnerA.LogStability

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675):
the curve model's exact power normalization. -/
lemma curveGamma_scale {L α x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    ((4 : ℝ) / L * x ^ (-α)) * (L / 4 * x ^ 2) = x ^ (2 - α) := by
  calc
    _ = x ^ (-α) * x ^ (2 : ℝ) := by rw [Real.rpow_two]; field_simp
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr
(arXiv v1 L.1675–1676): the source A3 curve-normalization error and preliminary
radius/lapse bounds give both the multiplicative xi equation and its integrable
additive error, with explicit coefficients independent of the evaluation point. -/
theorem outgoing_log_xi_error {c Λ Cg Cr ξ eC : ℝ} {S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc0 : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hSol : IsDoubleNullSolution 2 Λ S Ω2 r φ) (hp : p ∈ S)
    (hu : p.1 < 0) (hX1 : |p.1| ≤ 1) (hdvr : 0 < partialV S r p)
    (hγ : Model2.renormLapse S Ω2 r p ≤ Cr * |p.1| ^ (-2 : ℝ))
    (hr : |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2))
    (heC : |eC| ≤ Cg * |p.1| ^ (2 - alphaC c))
    (hsmall : Cg * |p.1| ^ (2 - alphaC c) ≤ 1 / 2)
    (hnorm : (1 + eC) / Model2.renormLapse S Ω2 r p =
      (ξ * RiiX2.curveGamma |Λ| (alphaC c) p.1)⁻¹) :
    let Cξ := Cg + 2 * Cr + Cg * (2 * Cr)
    (∃ e : ℝ, |e| ≤ Cξ * |p.1| ^ (2 - alphaC c) ∧
      partialU S (fun z => Real.log (partialV S r z)) p = -|p.1| ^ (1 - alphaC c) * ξ * (1 + e)) ∧
    |partialU S (fun z => Real.log (partialV S r z)) p + |p.1| ^ (1 - alphaC c) * ξ| ≤
      (Cξ * (Cr * |Λ| / 2)) * |p.1| ^ (1 - alphaC c) := by
  intro Cξ
  let x := |p.1|
  let β := 2 - alphaC c
  let δ := x ^ β
  let γ := Model2.renormLapse S Ω2 r p
  let γCa := RiiX2.curveGamma |Λ| (alphaC c) p.1
  change (1 + eC) / γ = (ξ * γCa)⁻¹ at hnorm
  change γ ≤ Cr * x ^ (-2 : ℝ) at hγ
  have hx : 0 < x := abs_pos.mpr hu.ne
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hcq : 0 < c ^ 2 := by linarith
  have hβ : 0 < β := sub_pos.mpr (RiiX2.regionAlpha_lt_two hcq hc1)
  have hβq : β ≤ c ^ 2 + 1 := by dsimp [β, alphaC]; nlinarith [sq_nonneg (c ^ 2)]
  have hδ : 0 ≤ δ := Real.rpow_nonneg hx.le _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hx.le hX1 hβ.le
  have hγpos : 0 < γ := div_pos (hSol.2.2.2.2.2.1 p hp) hdvr
  have hγCa : 0 < γCa := by dsimp [γCa, RiiX2.curveGamma]; positivity
  have heCpos : 0 < 1 + eC := by linarith [(abs_le.mp heC).1]
  have hprod : 0 < ξ * γCa := inv_pos.mp (by rw [← hnorm]; exact div_pos heCpos hγpos)
  have hξ : 0 < ξ := by
    by_contra h
    have H := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hγCa.le
    linarith
  have hγeq : γ = (1 + eC) * ξ * γCa := by
    field_simp [hγpos.ne', hξ.ne', hγCa.ne'] at hnorm
    nlinarith only [hnorm]
  let er := (r p - x / 2) / (x / 2)
  have hrEq : r p = (x / 2) * (1 + er) := by dsimp [er]; field_simp [hx.ne']; ring
  have her : |er| ≤ (2 * Cr) * δ := by
    dsimp [er]
    rw [abs_div, abs_of_pos (by positivity : 0 < x / 2)]
    apply (div_le_iff₀ (by positivity : 0 < x / 2)).2
    have hr' : |r p - x / 2| ≤ Cr * x ^ (c ^ 2 + 2) := by
      simpa only [x, abs_of_neg hu, neg_div, sub_neg_eq_add] using hr
    have hpw : x ^ (c ^ 2 + 2) ≤ δ * x := by
      calc
        _ ≤ x ^ (β + 1) := Real.rpow_le_rpow_of_exponent_ge hx hX1 (by linarith)
        _ = _ := by dsimp [δ]; rw [Real.rpow_add hx, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hpw hCr]
  let e := (1 + eC) * (1 + er) - 1
  have he : |e| ≤ Cξ * δ := product_relative_error hCg (by positivity) hδ hδ1 heC her
  have hscale : γ * (|Λ| / 4 * x ^ 2) = (1 + eC) * ξ * δ := by
    rw [hγeq]
    calc
      _ = ((1 + eC) * ξ) * (γCa * (|Λ| / 4 * x ^ 2)) := by ring
      _ = _ := by rw [show γCa * (|Λ| / 4 * x ^ 2) = δ from curveGamma_scale hL hx]
  have hξδ : ξ * δ ≤ Cr * |Λ| / 2 := by
    have H := mul_le_mul_of_nonneg_right hγ (show 0 ≤ |Λ| / 4 * x ^ 2 by positivity)
    have hpow : x ^ (-2 : ℝ) * x ^ 2 = 1 := by rw [Real.rpow_neg hx.le, Real.rpow_two]; field_simp
    have H' : (1 + eC) * ξ * δ ≤ Cr * |Λ| / 4 := by
      rw [hscale] at H
      convert H using 1
      dsimp [x]
      rw [show Cr * |p.1| ^ (-2 : ℝ) * (|Λ| / 4 * |p.1| ^ 2) =
        Cr * |Λ| / 4 * (x ^ (-2 : ℝ) * x ^ 2) by dsimp [x]; ring, hpow, mul_one]
    have Hhalf : 1 / 2 ≤ 1 + eC := by linarith [(abs_le.mp heC).1]
    have Hlow := mul_le_mul_of_nonneg_right Hhalf (mul_nonneg hξ.le hδ)
    nlinarith [H', Hlow]
  have hlog : partialU S (fun z => Real.log (partialV S r z)) p =
      -x ^ (1 - alphaC c) * ξ * (1 + e) := by
    rw [outgoing_log_derivative hSol hp hdvr.ne']
    change Λ / 2 * γ * r p = _
    rw [hγeq, hrEq]
    have hpw : x ^ (-alphaC c) * x = x ^ (1 - alphaC c) := by
      rw [← Real.rpow_add_one hx.ne']
      congr 1
      ring
    dsimp [γCa, RiiX2.curveGamma, e]
    rw [show Λ / 2 * ((1 + eC) * ξ * (4 / |Λ| * |p.1| ^ (-alphaC c))) *
        (x / 2 * (1 + er)) = (Λ / |Λ|) * (x ^ (-alphaC c) * x) * ξ * ((1 + eC) * (1 + er)) by dsimp [x]; ring,
      hpw, abs_of_neg hΛ]
    field_simp [hΛ.ne]
    ring
  refine ⟨⟨e, he, hlog⟩, ?_⟩
  rw [hlog]
  have hw : 0 ≤ x ^ (1 - alphaC c) := by positivity
  calc
    _ = x ^ (1 - alphaC c) * ξ * |e| := by
      rw [show -x ^ (1 - alphaC c) * ξ * (1 + e) + |p.1| ^ (1 - alphaC c) * ξ =
        -(x ^ (1 - alphaC c) * ξ * e) by dsimp [x]; ring,
        abs_neg, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_pos hξ]
    _ ≤ x ^ (1 - alphaC c) * ξ * (Cξ * δ) := mul_le_mul_of_nonneg_left he (mul_nonneg hw hξ.le)
    _ = (Cξ * x ^ (1 - alphaC c)) * (ξ * δ) := by ring
    _ ≤ (Cξ * x ^ (1 - alphaC c)) * (Cr * |Λ| / 2) :=
      mul_le_mul_of_nonneg_left hξδ (by dsimp [Cξ]; positivity)
    _ = _ := by dsimp [x]; ring

end CriticalCollapse.RiiOwnerA
