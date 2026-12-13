module

public import CriticalCollapse.Proofs.Riia291.Exponents
public import CriticalCollapse.Proofs.Riia291.Smallness
public import CriticalCollapse.Proofs.Rii283.BulkPowers

@[expose] public section

namespace CriticalCollapse.Riia291

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1609–1610, L.1645): the source radius remainder
implies the positive lower bound needed to form its inverse, at the explicit
parameter-only smallness scale. -/
lemma radius_lower_of_remainder {x r q Cr : ℝ} (hx : 0 < x)
    (hr : |r - x / 2| ≤ Cr * x ^ (q + 2))
    (hsmall : Cr * x ^ (q + 1) ≤ 1 / 4) : x / 4 ≤ r := by
  have hpow : x ^ (q + 2) = x ^ (q + 1) * x := by
    calc
      x ^ (q + 2) = x ^ ((q + 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hrem : Cr * x ^ (q + 2) ≤ x / 4 := by
    rw [hpow, ← mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hx.le]
  linarith [(abs_le.mp hr).1]

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1704, L.1648): exact stability estimate for a
normalized radius coefficient. -/
lemma normalized_coefficient_difference {r ra U Ua : ℝ} (hr : 0 < r) (hra : 0 < ra) :
    |r⁻¹ * U - ra⁻¹ * Ua| ≤
      r⁻¹ * |U - Ua| + r⁻¹ * ra⁻¹ * |r - ra| * |Ua| := by
  have heq : r⁻¹ * U - ra⁻¹ * Ua =
      r⁻¹ * (U - Ua) + (ra - r) * (r⁻¹ * ra⁻¹) * Ua := by
    field_simp [hr.ne', hra.ne']
    ring
  rw [heq]
  calc
    _ ≤ |r⁻¹ * (U - Ua)| + |(ra - r) * (r⁻¹ * ra⁻¹) * Ua| := abs_add_le _ _
    _ = _ := by
      simp only [abs_mul, abs_inv, abs_of_pos hr, abs_of_pos hra, abs_sub_comm ra r]
      ring

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1704): the normalized incoming coefficient
has precisely the |u|^(c²) error used by both energy improvements. -/
lemma incoming_coefficient_bound {x r ru q Cr Cu : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : q ≤ 1) (_hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hrlo : x / 4 ≤ r) (hr : |r - x / 2| ≤ Cr * x ^ (q + 2))
    (hru : |ru + 1 / 2| ≤ Cu * x ^ 2) :
    |r⁻¹ * ru - (x / 2)⁻¹ * (-(1 / 2))| ≤ (4 * Cu + 4 * Cr) * x ^ q := by
  have hr0 : 0 < r := (by positivity : 0 < x / 4).trans_le hrlo
  have hinv : r⁻¹ ≤ 4 / x := by
    have H := inv_anti₀ (by positivity : 0 < x / 4) hrlo
    have he : (x / 4)⁻¹ = 4 / x := by field_simp
    exact H.trans_eq he
  have H := normalized_coefficient_difference (U := ru) (Ua := -(1 / 2)) hr0
    (by positivity : 0 < x / 2)
  norm_num at H
  have hraEq : (x / 2)⁻¹ = 2 / x := by field_simp
  rw [← hraEq] at H
  have hbound : r⁻¹ * |ru + 1 / 2| + r⁻¹ * (x / 2)⁻¹ * |r - x / 2| * (1 / 2) ≤
      (4 / x) * (Cu * x ^ 2) + (4 / x) * (x / 2)⁻¹ * (Cr * x ^ (q + 2)) * (1 / 2) := by
    gcongr
  have hformula : (4 / x) * (Cu * x ^ 2) + (4 / x) * (x / 2)⁻¹ * (Cr * x ^ (q + 2)) * (1 / 2) =
      4 * Cu * x + 4 * Cr * x ^ q := by
    rw [Real.rpow_add hx, Real.rpow_two]
    field_simp [hx.ne']
  have hpw : x ≤ x ^ q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 hq
  have hlast : 4 * Cu * x + 4 * Cr * x ^ q ≤ (4 * Cu + 4 * Cr) * x ^ q := by
    nlinarith only [mul_le_mul_of_nonneg_left hpw (show 0 ≤ 4 * Cu by positivity)]
  have hterm : (x / 2)⁻¹ * (1 / 2) = x⁻¹ := by field_simp
  simpa only [mul_neg, sub_neg_eq_add, hterm] using H.trans (hbound.trans (hformula.le.trans hlast))

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1609–1610, L.1645–1648): a parameter-only
cutoff makes the radius positive from the landed preliminary remainder alone. -/
theorem radius_lower_uniform (q Cr : ℝ) (hq : -1 < q) (hCr : 0 < Cr) :
    ∃ U > 0, ∀ x r : ℝ, 0 < x → x ≤ U →
      |r - x / 2| ≤ Cr * x ^ (q + 2) → x / 4 ≤ r := by
  obtain ⟨U, hU, H⟩ := power_absorb (a := 1) (b := q + 2) (by linarith) hCr
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨U, hU, ?_⟩
  intro x r hx hxU hr
  have h := H x hx hxU
  rw [Real.rpow_one] at h
  linarith [(abs_le.mp hr).1]

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1707): the normalized outgoing radius coefficient
has the exact |u|^(1−alpha) times approximate-outgoing-radius weight. -/
lemma outgoing_coefficient_bound {x r rv da q α Cr Cd : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : 1 - α ≤ q)
    (hCr : 0 ≤ Cr) (_hCd : 0 ≤ Cd) (hda : 0 ≤ da)
    (hrlo : x / 4 ≤ r) (hr : |r - x / 2| ≤ Cr * x ^ (q + 2))
    (hrv : |rv - da| ≤ Cd * da * x ^ (2 - α)) :
    |r⁻¹ * rv - (x / 2)⁻¹ * da| ≤ (4 * Cd + 8 * Cr) * da * x ^ (1 - α) := by
  have hr0 : 0 < r := (by positivity : 0 < x / 4).trans_le hrlo
  have hinv : r⁻¹ ≤ 4 / x := by
    have H := inv_anti₀ (by positivity : 0 < x / 4) hrlo
    have he : (x / 4)⁻¹ = 4 / x := by field_simp
    exact H.trans_eq he
  have H := normalized_coefficient_difference (U := rv) (Ua := da) hr0
    (by positivity : 0 < x / 2)
  rw [abs_of_nonneg hda] at H
  have hbound : r⁻¹ * |rv - da| + r⁻¹ * (x / 2)⁻¹ * |r - x / 2| * da ≤
      (4 / x) * (Cd * da * x ^ (2 - α)) + (4 / x) * (x / 2)⁻¹ * (Cr * x ^ (q + 2)) * da := by
    gcongr
  have hp1 : x ^ (2 - α) = x ^ (1 - α) * x := by
    calc
      _ = x ^ ((1 - α) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp2 : x ^ (q + 2) = x ^ q * x ^ 2 := by rw [Real.rpow_add hx, Real.rpow_two]
  have hformula : (4 / x) * (Cd * da * x ^ (2 - α)) +
      (4 / x) * (x / 2)⁻¹ * (Cr * x ^ (q + 2)) * da =
      4 * Cd * da * x ^ (1 - α) + 8 * Cr * da * x ^ q := by
    rw [hp1, hp2]
    field_simp [hx.ne']
    ring
  have hpw := Real.rpow_le_rpow_of_exponent_ge hx hx1 hq
  have hlast : 4 * Cd * da * x ^ (1 - α) + 8 * Cr * da * x ^ q ≤
      (4 * Cd + 8 * Cr) * da * x ^ (1 - α) := by
    nlinarith only [mul_le_mul_of_nonneg_left hpw (show 0 ≤ 8 * Cr * da by positivity)]
  exact H.trans (hbound.trans (hformula.le.trans hlast))

end CriticalCollapse.Riia291
