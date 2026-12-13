module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4, UC1/UC2): the exact source
curve relation controls the inverse-square-root factor in the matching trace
and transport integral, with a coefficient fixed before the point. -/
theorem curve_sqrt_power_control {Y m K N q : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hq : 0 ≤ q)
    (hcurve : Y ^ (2 * N) = K * m ^ (q + 2)) :
    Y ^ N * m ^ (-1 : ℝ) ≤ Real.sqrt K ∧
      Y ^ N * m ^ (-(1 / 2) : ℝ) ≤ Real.sqrt K := by
  have he : Y ^ N = Real.sqrt K * m ^ ((q + 2) / 2) := by
    calc
      Y ^ N = Real.sqrt (Y ^ (2 * N)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
        congr 1
        ring
      _ = Real.sqrt (K * m ^ (q + 2)) := congrArg Real.sqrt hcurve
      _ = Real.sqrt K * m ^ ((q + 2) / 2) := by
        rw [Real.sqrt_mul hK.le]
        simp only [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul hm.le]
        congr 2
        ring
  have H (s : ℝ) (hs : 0 ≤ (q + 2) / 2 + s) :
      Y ^ N * m ^ s ≤ Real.sqrt K := by
    rw [he, mul_assoc, ← Real.rpow_add hm]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hm.le hm1 hs) (Real.sqrt_nonneg K)).trans_eq (mul_one _)
  exact ⟨H (-1) (by linarith), H (-(1 / 2)) (by linarith)⟩

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the raw matching-curve
identity in the source chart, including both canonical signs. -/
theorem matching_curve_power {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {u V : ℝ} (hp : (u, V) ∈ regionIIV n c Λ uIn) :
    let a := uCurve c Λ (-|V| ^ (2 * n))
    |V| ^ (2 * (n : ℝ)) = Riid288.curveK c Λ * |a| ^ (c ^ 2 + 2) := by
  intro a
  have hc0 : 0 < c ^ 2 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc]
    exact div_pos (by linarith) (by positivity)
  have hV := ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (u, V)).1 hp).2.2.2
  have hraw : -|V| ^ (2 * n) < 0 := neg_neg_of_pos (pow_pos (abs_pos.mpr hV.ne) _)
  have H := Riid288.vCurve_uCurve hc0 hΛ hraw
  rw [Riid288.vCurve_eq hc0] at H
  rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  exact neg_injective H.symm

end CriticalCollapse.RiiOwnerB
