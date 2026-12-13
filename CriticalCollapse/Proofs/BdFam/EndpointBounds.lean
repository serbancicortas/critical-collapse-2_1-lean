module

public import CriticalCollapse.Proofs.BdFam.Powers

@[expose] public section

namespace CriticalCollapse.BdFam

/-- Graph node BD-AT0, weighted product bookkeeping (P65-BONDI-DIFFS
L.125–130): multiply two source endpoint estimates with real exponents. -/
theorem weighted_mul {U x y A B p q : ℝ} (hU : 0 < U)
    (hx : |x| ≤ A * U ^ p) (hy : |y| ≤ B * U ^ q) :
    |x * y| ≤ (A * B) * U ^ (p + q) := by
  rw [abs_mul]
  calc
    _ ≤ (A * U ^ p) * (B * U ^ q) :=
      mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    _ = _ := by rw [Real.rpow_add hU]; ring

/-- Graph node BD-AT0, weighted powers (P65-BONDI-DIFFS L.125–130). -/
theorem weighted_pow {U x A p : ℝ} (hU : 0 < U) (hx : |x| ≤ A * U ^ p) (m : ℕ) :
    |x ^ m| ≤ A ^ m * U ^ (p * m) := by
  rw [abs_pow]
  have h := pow_le_pow_left₀ (abs_nonneg x) hx m
  rwa [mul_pow, ← Real.rpow_mul_natCast hU.le] at h

/-- Graph node BD-AT0, common-weight addition (P65-BONDI-DIFFS L.125–130). -/
theorem weighted_add {U x y A B p : ℝ}
    (hx : |x| ≤ A * U ^ p) (hy : |y| ≤ B * U ^ p) :
    |x + y| ≤ (A + B) * U ^ p := by
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- Graph node BD-AT0, common-weight subtraction (P65-BONDI-DIFFS L.125–130). -/
theorem weighted_sub {U x y A B p : ℝ}
    (hx : |x| ≤ A * U ^ p) (hy : |y| ≤ B * U ^ p) :
    |x - y| ≤ (A + B) * U ^ p := by
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- Graph node BD-AT0, removal of the source square-root radius weight
(arXiv v1 L.1801, P65-BONDI-DIFFS L.125): radius comparability converts
the printed weighted second-scalar bound to its endpoint power. -/
theorem remove_sqrt_radius_weight {U R X M p : ℝ} (hU : 0 < U) (hM : 1 ≤ M)
    (hR : M⁻¹ * U ≤ R)
    (hweighted : |Real.sqrt R * X| ≤ M * U ^ (p + 1 / 2)) :
    |X| ≤ M ^ 2 * U ^ p := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := (by positivity : 0 < M⁻¹ * U).trans_le hR
  have hMU : U ≤ M * R := by
    have h := mul_le_mul_of_nonneg_left hR hM0.le
    field_simp at h
    nlinarith
  have hsq : (U ^ (1 / 2 : ℝ)) ^ 2 = U := by
    rw [← Real.rpow_mul_natCast hU.le]
    norm_num
  have hroot : U ^ (1 / 2 : ℝ) ≤ M * Real.sqrt R := by
    have hs : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR0.le
    have hnon : 0 ≤ U ^ (1 / 2 : ℝ) := by positivity
    have hnon2 : 0 ≤ M * Real.sqrt R := by positivity
    have hMR : M * R ≤ M ^ 2 * R := by nlinarith
    nlinarith
  have hweighted' : Real.sqrt R * |X| ≤ M * U ^ (p + 1 / 2) := by
    simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg R)] using hweighted
  have h1 := mul_le_mul_of_nonneg_right hroot (abs_nonneg X)
  have h2 := mul_le_mul_of_nonneg_left hweighted' hM0.le
  have hhalf : 0 < U ^ (1 / 2 : ℝ) := by positivity
  have he : M ^ 2 * U ^ (p + 1 / 2) = (M ^ 2 * U ^ p) * U ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add hU]
    ring
  apply (mul_le_mul_iff_left₀ hhalf).mp
  nlinarith [he]

/-- Graph node BD-AT0, complete background endpoint arithmetic
(P65-BONDI-DIFFS L.125–130). The primitive endpoint estimates and the
proved conversion identities imply all eight k-family weights. The
coefficients depend only on the input bound M and Lambda. -/
theorem endpoint_scalar_bounds {U a M Lambda R G iv p1 p2 r2 pu
    pr1 pr2 gr1 gr2 br1 br2 nr1 : ℝ} (hU : 0 < U)
    (hR : |R| ≤ M * U ^ (1 : ℝ)) (hG : |G| ≤ M * U ^ (-2 : ℝ))
    (hiv : |iv| ≤ M * U ^ (-a - 2))
    (hp1 : |p1| ≤ M * U ^ (a + 1))
    (hp2 : |p2| ≤ M * U ^ (2 * a + 2))
    (hr2 : |r2| ≤ M * U ^ (2 * a + 3)) (hpu : |pu| ≤ M * U ^ a)
    (epr1 : pr1 = p1 * iv) (epr2 : pr2 = p2 * iv ^ 2 - r2 * p1 * iv ^ 3)
    (egr1 : gr1 = G * R * pr1 ^ 2)
    (egr2 : gr2 = gr1 * R * pr1 ^ 2 + G * pr1 ^ 2 + 2 * G * R * pr1 * pr2)
    (ebr1 : br1 = -Lambda * G * R) (ebr2 : br2 = -Lambda * (G + R * gr1))
    (enr1 : nr1 = pu * iv) :
    |pr1| ≤ M ^ 2 * U ^ (-1 : ℝ) ∧
    |pr2| ≤ (M ^ 3 + M ^ 5) * U ^ (-2 : ℝ) ∧
    |gr1| ≤ M ^ 6 * U ^ (-3 : ℝ) ∧
    |gr2| ≤ (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) * U ^ (-4 : ℝ) ∧
    |br1| ≤ (|Lambda| * M ^ 2) * U ^ (-1 : ℝ) ∧
    |br2| ≤ (|Lambda| * (M + M ^ 7)) * U ^ (-2 : ℝ) ∧
    |nr1| ≤ M ^ 2 * U ^ (-2 : ℝ) := by
  have hpr1 : |pr1| ≤ M ^ 2 * U ^ (-1 : ℝ) := by
    rw [epr1]
    convert weighted_mul hU hp1 hiv using 1 <;> ring_nf
  have hiv2 := weighted_pow hU hiv 2
  have hiv3 := weighted_pow hU hiv 3
  have hpr2 : |pr2| ≤ (M ^ 3 + M ^ 5) * U ^ (-2 : ℝ) := by
    have ht1 : |p2 * iv ^ 2| ≤ M ^ 3 * U ^ (-2 : ℝ) := by
      convert weighted_mul hU hp2 hiv2 using 1 <;> ring_nf
    have ht2 : |r2 * p1 * iv ^ 3| ≤ M ^ 5 * U ^ (-2 : ℝ) := by
      convert weighted_mul hU (weighted_mul hU hr2 hp1) hiv3 using 1 <;> ring_nf
    rw [epr2]
    exact weighted_sub ht1 ht2
  have hpr1sq := weighted_pow hU hpr1 2
  have hgr1 : |gr1| ≤ M ^ 6 * U ^ (-3 : ℝ) := by
    rw [egr1]
    convert weighted_mul hU (weighted_mul hU hG hR) hpr1sq using 1 <;> ring_nf
  have hgr2 : |gr2| ≤ (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) * U ^ (-4 : ℝ) := by
    have ht1 : |gr1 * R * pr1 ^ 2| ≤ M ^ 11 * U ^ (-4 : ℝ) := by
      convert weighted_mul hU (weighted_mul hU hgr1 hR) hpr1sq using 1 <;> ring_nf
    have ht2 : |G * pr1 ^ 2| ≤ M ^ 5 * U ^ (-4 : ℝ) := by
      convert weighted_mul hU hG hpr1sq using 1 <;> ring_nf
    have ht3 : |2 * G * R * pr1 * pr2| ≤ (2 * M ^ 4 * (M ^ 3 + M ^ 5)) * U ^ (-4 : ℝ) := by
      have h := weighted_mul hU (weighted_mul hU (weighted_mul hU hG hR) hpr1) hpr2
      have htwo : |(2 : ℝ)| ≤ 2 * U ^ (0 : ℝ) := by norm_num
      convert weighted_mul hU htwo h using 1 <;> ring_nf
    rw [egr2]
    exact weighted_add (weighted_add ht1 ht2) ht3
  have hLambda : |-Lambda| ≤ |Lambda| * U ^ (0 : ℝ) := by simp
  have hbr1 : |br1| ≤ (|Lambda| * M ^ 2) * U ^ (-1 : ℝ) := by
    rw [ebr1]
    convert weighted_mul hU (weighted_mul hU hLambda hG) hR using 1 <;> ring_nf
  have hbr2 : |br2| ≤ (|Lambda| * (M + M ^ 7)) * U ^ (-2 : ℝ) := by
    have ht : |R * gr1| ≤ M ^ 7 * U ^ (-2 : ℝ) := by
      convert weighted_mul hU hR hgr1 using 1 <;> ring_nf
    rw [ebr2]
    convert weighted_mul hU hLambda (weighted_add hG ht) using 1 <;> ring_nf
  have hnr : |nr1| ≤ M ^ 2 * U ^ (-2 : ℝ) := by
    rw [enr1]
    convert weighted_mul hU hpu hiv using 1 <;> ring_nf
  exact ⟨hpr1, hpr2, hgr1, hgr2, hbr1, hbr2, hnr⟩

end CriticalCollapse.BdFam
