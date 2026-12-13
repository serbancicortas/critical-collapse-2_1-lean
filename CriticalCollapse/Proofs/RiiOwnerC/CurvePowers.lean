module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Curve comparison used in RII-R3 (RII-MAIN-GAPS 7.3): the leftover
Y^(2n-1) term is controlled by X Y^(n-1) m^(-1/2), on the actual frozen
domain with |u_in| at most one. The coefficient is chosen before the point. -/
theorem riiR3_curve_power {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) :
    ∃ K > 0, ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ p ∈ regionIIV n c Λ uIn,
      |p.2| ^ (2 * (n : ℝ) - 1) ≤
        K * |p.1| * (|p.2| ^ (n - 1) *
          |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ)) := by
  obtain ⟨K0, hK0, hVC⟩ := SmallB151.VC_eq_neg n (by omega) c hc Λ hΛ
  refine ⟨K0 ^ n, pow_pos hK0 _, ?_⟩
  intro uIn huIn p hp
  have hp' := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  let a := uCurve c Λ (-|p.2| ^ (2 * n))
  have ha : a < 0 := SmallB151.uCurve_neg hΛ.ne
    (neg_neg_of_pos (pow_pos (abs_pos.2 hp'.2.2.2.ne) _)).ne
  have hpa : p.1 ≤ a := (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1
  have hm : 0 < |a| := abs_pos.2 ha.ne
  have hX : 0 < |p.1| := abs_pos.2 hp'.2.1.ne
  have hmX : |a| ≤ |p.1| := by rw [abs_of_neg ha, abs_of_neg hp'.2.1]; linarith
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hp'.2.1]; linarith [hp'.1, huIn.1]
  have hq : c ^ 2 ≠ 0 := by
    rw [hc]
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_pos (by linarith) (by positivity)).ne'
  have hca : coordV n (vCurve c Λ a) = p.2 :=
    SmallB151.VC_uC n (by omega) hq hΛ.ne hp'.2.2.2.le
  have hY : |p.2| = K0 * |a| ^ (2 - alphaC c) := by
    rw [← hca, hVC, abs_neg, abs_of_pos (mul_pos hK0 (Real.rpow_pos_of_pos hm _))]
  have hβn : (1 / 2 : ℝ) ≤ (2 - alphaC c) * n := by
    rw [show 2 - alphaC c = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) from
      Energy2.two_sub_alpha_eq n (by omega) c hc]
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have he : (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) * n =
        (6 * (n : ℝ) - 1) / (4 * n) := by field_simp
    rw [he, le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))]
    linarith
  have hYn : |p.2| ^ n ≤ K0 ^ n * |a| ^ (1 / 2 : ℝ) := by
    rw [hY, mul_pow, ← Real.rpow_natCast (|a| ^ (2 - alphaC c)) n,
      ← Real.rpow_mul hm.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hm (hmX.trans hX1) hβn) (pow_nonneg hK0.le _)
  have hmprod : |a| ^ (1 / 2 : ℝ) = |a| * |a| ^ (-1 / 2 : ℝ) := by
    calc |a| ^ (1 / 2 : ℝ) = |a| ^ ((1 : ℝ) + (-1 / 2)) := by norm_num
      _ = |a| ^ (1 : ℝ) * |a| ^ (-1 / 2 : ℝ) := Real.rpow_add hm _ _
      _ = |a| * |a| ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
  have hYn' : |p.2| ^ n ≤ K0 ^ n * |p.1| * |a| ^ (-1 / 2 : ℝ) := by
    rw [hmprod] at hYn
    apply hYn.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmX (pow_nonneg hK0.le _)) (Real.rpow_nonneg hm.le _)
  have hpow : |p.2| ^ (2 * (n : ℝ) - 1) = |p.2| ^ (n - 1) * |p.2| ^ n := by
    rw [← pow_add, ← Real.rpow_natCast]
    congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  rw [hpow]
  calc |p.2| ^ (n - 1) * |p.2| ^ n ≤
      |p.2| ^ (n - 1) * (K0 ^ n * |p.1| * |a| ^ (-1 / 2 : ℝ)) := by gcongr
    _ = K0 ^ n * |p.1| * (|p.2| ^ (n - 1) * |a| ^ (-1 / 2 : ℝ)) := by ring

/-- Uniform version of the RII-R3 curve comparison: the coefficient is
chosen before either canonical sign, the initial time, and the point. -/
theorem riiR3_curve_power_uniform (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ K > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ p ∈ regionIIV n c Λ uIn,
        |p.2| ^ (2 * (n : ℝ) - 1) ≤
          K * |p.1| * (|p.2| ^ (n - 1) *
            |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hq : 0 ≤ q := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [q]
    exact (div_pos (by linarith) (by positivity)).le
  have hc0 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
  obtain ⟨K, hK, h⟩ := riiR3_curve_power hn hc0 hΛ
  refine ⟨K, hK, ?_⟩
  intro c hc uIn huIn p hp
  have he : c ^ 2 = (Real.sqrt q) ^ 2 := hc.trans hc0.symm
  have hR : regionIIV n c Λ uIn = regionIIV n (Real.sqrt q) Λ uIn := by
    unfold regionIIV regionII zC alphaC
    rw [he]
  have hC : uCurve c Λ = uCurve (Real.sqrt q) Λ := by
    unfold uCurve zC alphaC
    rw [he]
  simpa only [hC] using h uIn huIn p (hR ▸ hp)

end CriticalCollapse.RiiOwnerC
