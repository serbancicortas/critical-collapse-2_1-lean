module

public import CriticalCollapse.Proofs.SmallB151.RegionIICurves

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set

theorem vCurve_nonpos (c Λ u : ℝ) : vCurve c Λ u ≤ 0 := by
  unfold vCurve
  have : 0 ≤ (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2) := by positivity
  linarith

theorem uCurve_nonpos (c Λ v : ℝ) : uCurve c Λ v ≤ 0 := by
  unfold uCurve
  have : 0 ≤ (4 : ℝ) ^ (-(c ^ 2 * zC c) / (c ^ 2 + alphaC c)) *
      |Λ| ^ (-1 / (c ^ 2 + alphaC c)) * |v| ^ (c ^ 2 / (c ^ 2 + alphaC c)) := by positivity
  linarith

theorem uCurve_neg {c Λ v : ℝ} (hΛ : Λ ≠ 0) (hv : v ≠ 0) : uCurve c Λ v < 0 := by
  unfold uCurve
  have : 0 < (4 : ℝ) ^ (-(c ^ 2 * zC c) / (c ^ 2 + alphaC c)) *
      |Λ| ^ (-1 / (c ^ 2 + alphaC c)) * |v| ^ (c ^ 2 / (c ^ 2 + alphaC c)) := by
    have := abs_pos.mpr hΛ
    have := abs_pos.mpr hv
    positivity
  linarith

theorem rpow_inv_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (2 * (n : ℝ)))) ^ (2 * n) = x := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  push_cast
  rw [show 1 / (2 * (n : ℝ)) * (2 * (n : ℝ)) = 1 by field_simp, Real.rpow_one]

theorem pow_rpow_inv {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 * n)) ^ (1 / (2 * (n : ℝ))) = x := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  push_cast
  rw [show (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 by field_simp, Real.rpow_one]

theorem coordV_negPow {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : V ≤ 0) :
    coordV n (-|V| ^ (2 * n)) = V := by
  unfold coordV
  rw [abs_neg, abs_of_nonneg (pow_nonneg (abs_nonneg V) _), pow_rpow_inv hn (abs_nonneg V),
    abs_of_nonpos hV]
  ring

theorem negPow_coordV {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ≤ 0) :
    -|coordV n v| ^ (2 * n) = v := by
  unfold coordV
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _), rpow_inv_pow hn (abs_nonneg v),
    abs_of_nonpos hv]
  ring

theorem coordV_le_iff {n : ℕ} (hn : 1 ≤ n) {v y : ℝ} (hv : v ≤ 0) (hy : y < 0) :
    coordV n v ≤ y ↔ v ≤ -|y| ^ (2 * n) := by
  unfold coordV
  have hy' : |y| = -y := abs_of_neg hy
  have hr : 0 ≤ (1 : ℝ) / (2 * (n : ℝ)) := by positivity
  constructor
  · intro h
    have h1 : |y| ≤ |v| ^ (1 / (2 * (n : ℝ))) := by rw [hy']; linarith
    have h2 : |y| ^ (2 * n) ≤ (|v| ^ (1 / (2 * (n : ℝ)))) ^ (2 * n) :=
      pow_le_pow_left₀ (abs_nonneg y) h1 _
    rw [rpow_inv_pow hn (abs_nonneg v), abs_of_nonpos hv] at h2
    linarith
  · intro h
    have h1 : |y| ^ (2 * n) ≤ |v| := by rw [abs_of_nonpos hv]; linarith
    have h2 : (|y| ^ (2 * n)) ^ (1 / (2 * (n : ℝ))) ≤ |v| ^ (1 / (2 * (n : ℝ))) :=
      Real.rpow_le_rpow (by positivity) h1 hr
    rw [pow_rpow_inv hn (abs_nonneg y), hy'] at h2
    linarith

/-- `V_𝒞(u_𝒞(V)) = V` for `V ≤ 0` (arXiv v1 L.1477: `V_𝒞` and `u_𝒞` are inverse). -/
theorem VC_uC {c Λ : ℝ} (n : ℕ) (hn : 1 ≤ n) (hc : c ^ 2 ≠ 0) (hΛ : Λ ≠ 0) {V : ℝ}
    (hV : V ≤ 0) :
    coordV n (vCurve c Λ (uCurve c Λ (-|V| ^ (2 * n)))) = V := by
  rw [vCurve_uCurve hc hΛ (by have := pow_nonneg (abs_nonneg V) (2 * n); linarith),
    coordV_negPow hn hV]

theorem coordV_neg {n : ℕ} {v : ℝ} (hv : v < 0) : coordV n v < 0 := by
  unfold coordV
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)

/-- Characterization of `ℛ^II` in the `(u,V)` chart: `{u_in ≤ u < 0, V_𝒞(u) ≤ V < 0}`. -/
theorem regionIIV_iff {n : ℕ} (hn : 1 ≤ n) (c Λ uIn : ℝ) (q : ℝ × ℝ) :
    q ∈ regionIIV n c Λ uIn ↔
      uIn ≤ q.1 ∧ q.1 < 0 ∧ coordV n (vCurve c Λ q.1) ≤ q.2 ∧ q.2 < 0 := by
  constructor
  · rintro ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    have h3' : vCurve c Λ p.1 ≤ p.2 := h3
    refine ⟨h1, h2, ?_, coordV_neg h4⟩
    show coordV n (vCurve c Λ p.1) ≤ coordV n p.2
    rw [coordV_le_iff hn (vCurve_nonpos _ _ _) (coordV_neg h4), negPow_coordV hn h4.le]
    exact h3'
  · rintro ⟨h1, h2, h3, h4⟩
    have hneg : -|q.2| ^ (2 * n) < 0 := neg_neg_of_pos (pow_pos (abs_pos.mpr h4.ne) _)
    refine ⟨(q.1, -|q.2| ^ (2 * n)), ⟨h1, h2, ?_, hneg⟩, ?_⟩
    · exact (coordV_le_iff hn (vCurve_nonpos _ _ _) h4).mp h3
    · exact Prod.ext rfl (coordV_negPow hn h4.le)

theorem regionIIRect_eq {n : ℕ} (hn : 1 ≤ n) {c Λ uIn u V : ℝ} (hΛ : Λ ≠ 0)
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) :
    regionIIRect n c Λ uIn u V =
      curviTriangle (fun x => coordV n (vCurve c Λ x)) u (uCurve c Λ (-|V| ^ (2 * n))) V := by
  obtain ⟨hu0, hu1, -, hV⟩ := (regionIIV_iff hn c Λ uIn (u, V)).1 hp
  have hVne : -|V| ^ (2 * n) ≠ 0 := (neg_neg_of_pos (pow_pos (abs_pos.mpr hV.ne) _)).ne
  have hb := uCurve_neg (c := c) hΛ hVne
  ext q
  constructor
  · rintro ⟨-, a, b, c', d⟩
    exact ⟨a, b, c', d⟩
  · rintro ⟨a, b, c', d⟩
    refine ⟨(regionIIV_iff hn c Λ uIn q).2 ⟨hu0.trans a, lt_of_le_of_lt b hb, c',
      lt_of_le_of_lt d hV⟩, a, b, c', d⟩

end CriticalCollapse.SmallB151
