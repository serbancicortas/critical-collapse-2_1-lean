module

public import CriticalCollapse.Proofs.RiiOwnerC.CurvePowers

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Auxiliary comparison for the pointwise estimates at arXiv v1 L.1833--1817
and RII-MAIN-GAPS 7.1: a curve power can pay for a negative X exponent.
The two exponent inequalities are exactly the m and X endpoint tests on
0 < m <= X <= 1. The coefficient is independent of both coordinates. -/
theorem monomial_le_of_curve {X Y m K β a b d A B D : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hm : 0 < m)
    (hmX : m ≤ X) (hK : 0 < K) (hcurve : Y ≤ K * m ^ β)
    (hB : B ≤ b) (he : 0 ≤ β * (b - B) + d - D)
    (ha : A ≤ a + (β * (b - B) + d - D)) :
    X ^ a * Y ^ b * m ^ d ≤ K ^ (b - B) * (X ^ A * Y ^ B * m ^ D) := by
  let e := β * (b - B) + d - D
  have hYpow := Real.rpow_le_rpow hY.le hcurve (sub_nonneg.2 hB)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul hm.le] at hYpow
  have hXm : X ^ a * m ^ e ≤ X ^ A := by
    calc
      X ^ a * m ^ e ≤ X ^ a * X ^ e := by gcongr
      _ = X ^ (a + e) := (Real.rpow_add hX _ _).symm
      _ ≤ X ^ A := Real.rpow_le_rpow_of_exponent_ge hX hX1 ha
  have hnorm : X ^ a * Y ^ b * m ^ d =
      (Y ^ B * m ^ D) * (X ^ a * (Y ^ (b - B) * m ^ (d - D))) := by
    conv_lhs => rw [show b = B + (b - B) by ring, Real.rpow_add hY,
      show d = D + (d - D) by ring, Real.rpow_add hm]
    ring
  rw [hnorm]
  calc
    _ ≤ (Y ^ B * m ^ D) *
        (X ^ a * ((K ^ (b - B) * m ^ (β * (b - B))) * m ^ (d - D))) := by
      gcongr
    _ = K ^ (b - B) * (Y ^ B * m ^ D) * (X ^ a * m ^ e) := by
      rw [show e = β * (b - B) + (d - D) by dsimp [e]; ring,
        Real.rpow_add hm]
      ring
    _ ≤ K ^ (b - B) * (Y ^ B * m ^ D) * X ^ A := by gcongr
    _ = _ := by ring

/-- Uniform-coefficient version of the preceding Region II monomial
comparison: one exponent cap L controls a finite collection of source terms. -/
theorem monomial_le_common {X Y m K β a b d A B D L : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hm : 0 < m)
    (hmX : m ≤ X) (hK : 0 < K) (hcurve : Y ≤ K * m ^ β)
    (hB : B ≤ b) (he : 0 ≤ β * (b - B) + d - D)
    (ha : A ≤ a + (β * (b - B) + d - D)) (hL : b - B ≤ L) :
    X ^ a * Y ^ b * m ^ d ≤ (1 + K) ^ L * (X ^ A * Y ^ B * m ^ D) := by
  apply (monomial_le_of_curve hX hX1 hY hm hmX hK hcurve hB he ha).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow hK.le (by linarith : K ≤ 1 + K) (sub_nonneg.2 hB)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + K) hL)

/-- Auxiliary source geometry for the higher Region II derivative bounds
(RII-MAIN-GAPS 7.1): the matching radius m lies between zero and X, and
Y is bounded by a parameter-only multiple of m to the canonical beta.
The coefficient precedes either canonical sign of c and the initial time. -/
theorem regionII_monomial_geometry (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ K > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ p ∈ regionIIV n c Λ uIn,
        let m := |uCurve c Λ (-|p.2| ^ (2 * n))|
        0 < |p.1| ∧ |p.1| ≤ 1 ∧ 0 < |p.2| ∧ 0 < m ∧ m ≤ |p.1| ∧
          |p.2| ≤ K * m ^ ((6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  have hc0 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq.le
  obtain ⟨K, hK, hVC⟩ := SmallB151.VC_eq_neg n (by omega) (Real.sqrt q) hc0 Λ hΛ
  refine ⟨K, hK, ?_⟩
  intro c hc uIn huIn p hp m
  have he : c ^ 2 = (Real.sqrt q) ^ 2 := hc.trans hc0.symm
  have hcurve : vCurve c Λ = vCurve (Real.sqrt q) Λ := by
    unfold vCurve zC alphaC
    rw [he]
  have hVCc : ∀ u < 0, coordV n (vCurve c Λ u) = -K * |u| ^ (2 - alphaC c) := by
    intro u hu
    have hh := hVC u
    simpa only [hcurve, alphaC, he, neg_mul] using hh
  have hp' := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  let a := uCurve c Λ (-|p.2| ^ (2 * n))
  have ha : a < 0 := SmallB151.uCurve_neg hΛ.ne
    (neg_neg_of_pos (pow_pos (abs_pos.2 hp'.2.2.2.ne) _)).ne
  have hpa : p.1 ≤ a := (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1
  have hX : 0 < |p.1| := abs_pos.2 hp'.2.1.ne
  have hm : 0 < m := abs_pos.2 ha.ne
  refine ⟨hX, ?_, abs_pos.2 hp'.2.2.2.ne, hm, ?_, ?_⟩
  · rw [abs_of_neg hp'.2.1]
    linarith only [hp'.1, huIn.1]
  · change |a| ≤ |p.1|
    rw [abs_of_neg ha, abs_of_neg hp'.2.1]
    linarith only [hpa]
  · have hca : coordV n (vCurve c Λ a) = p.2 :=
      SmallB151.VC_uC n (by omega) (hc.trans_ne hq.ne') hΛ.ne hp'.2.2.2.le
    have hY : |p.2| = K * m ^ (2 - alphaC c) := by
      rw [← hca, hVCc a ha, abs_mul, abs_neg, abs_of_pos hK,
        abs_of_pos (Real.rpow_pos_of_pos hm _)]
    rw [hY]
    change K * m ^ (2 - c ^ 2 * (c ^ 2 + 1)) ≤ _
    rw [Energy2.two_sub_alpha_eq n (by omega) c hc]

end CriticalCollapse.RiiOwnerC
