module

public import CriticalCollapse.Proofs.MiscBGB.SourceNumerators
public import CriticalCollapse.Proofs.MiscBGB.EndpointLibrary
public import CriticalCollapse.Proofs.Energy2.UCVC

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 matching-curve conversion (BDFAM-CLOSE L152–155): the
exact landed matching-curve power identity converts its inverse square
root into the outgoing-coordinate weight, also at zero. -/
theorem matching_inverse_sqrt {x v K t : ℝ} (hK : 0 < K) (ht : 0 < t)
    (he : |x| ^ t = K * |v|) :
    |x| ^ (-1 / 2 : ℝ) = K ^ (-1 / (2 * t)) * |v| ^ (-1 / (2 * t)) := by
  calc
    _ = (|x| ^ t) ^ (-1 / (2 * t)) := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    _ = _ := by rw [he, Real.mul_rpow hK.le (abs_nonneg _)]

/-- S2-K20 square-root conversion (arXiv v1 L.1801,L1787): a radius
lower bound removes the printed square-root weight from any sum. -/
theorem remove_sqrt_weight_sum {U R X M A z : ℝ}
    (hU : 0 < U) (hM : 1 ≤ M) (hR : M⁻¹ * U ≤ R)
    (hweighted : |Real.sqrt R * X| ≤ A * z) :
    |X| ≤ (M * A) * (U ^ (-1 / 2 : ℝ) * z) := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := (by positivity : 0 < M⁻¹ * U).trans_le hR
  have hMU : U ≤ M * R := by
    have h := mul_le_mul_of_nonneg_left hR hM0.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul] using h
  have hroot : U ^ (1 / 2 : ℝ) ≤ M * Real.sqrt R := by
    have hsq : (U ^ (1 / 2 : ℝ)) ^ 2 = U := by
      rw [← Real.rpow_mul_natCast hU.le]; norm_num
    have hs := Real.sq_sqrt hR0.le
    have hMR : M * R ≤ M ^ 2 * R := by nlinarith
    have hhalf : 0 ≤ U ^ (1 / 2 : ℝ) := by positivity
    have hright : 0 ≤ M * Real.sqrt R := by positivity
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hroot (abs_nonneg X)
  have h2 := mul_le_mul_of_nonneg_left hweighted hM0.le
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg R)] at h2
  have hh : U ^ (1 / 2 : ℝ) * |X| ≤ M * A * z := by nlinarith only [h1, h2]
  have hpow : U ^ (-1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hU]; norm_num
  have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ U ^ (-1 / 2 : ℝ))
  rw [← mul_assoc, hpow, one_mul] at h
  convert h using 1 <;> ring

/-- S2-K20 background numerators (arXiv v1 L.1786,L1742,L1771,L1787):
the literal source square-root scalar rows and matching-curve radius
weights yield the six sharp jet bounds. No Bondi slope is a premise. -/
theorem background_numerator_bounds {n : ℕ} (hn : 4 ≤ n) {A B L : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hL : 1 ≤ L) :
    let a : ℝ := 1 - 1 / (2 * (n : ℝ))
    let theta := (a + 2) / (2 * (n : ℝ))
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U v R uc r1 r2 r3 p1 p2 p3 : ℝ,
      0 < U → U ≤ 1 → |v| ≤ B * U ^ theta → A⁻¹ * U ≤ R →
      |uc| ^ (-1 / 2 : ℝ) ≤ L * |v| ^ (-(n : ℝ) / (a + 2)) →
      |r1| ≤ A * (U ^ (a + 2) + |v| ^ (2 * (n : ℝ) - 1)) →
      |r2| ≤ A * (U ^ (2 * a + 3) + U ^ (a + 2) *
        |v| ^ ((n : ℝ) - 1) * |uc| ^ (-1 / 2 : ℝ) + |v| ^ (2 * (n : ℝ) - 2)) →
      |r3| ≤ A * (U ^ (3 * a + 4) + U ^ (a + 2) *
        |v| ^ ((n : ℝ) - 2) * |uc| ^ (-1 / 2 : ℝ) + |v| ^ (2 * (n : ℝ) - 3)) →
      |p1| ≤ A * (U ^ (a + 1) + |v| ^ ((n : ℝ) - 1) * U ^ (-1 / 2 : ℝ)) →
      |Real.sqrt R * p2| ≤ A * (|v| ^ ((n : ℝ) - 2) + U ^ (2 * a + 5 / 2)) →
      |Real.sqrt R * p3| ≤ A * (U ^ (3 * a + 7 / 2) + |v| ^ ((n : ℝ) - 3) +
        |v| ^ ((n : ℝ) - 2) * |uc| ^ (-1 / 2 : ℝ) * U ^ (a + 3 / 2)) →
      |r1| ≤ C * U ^ (161 / 64 : ℝ) ∧
      |r2| ≤ C * U ^ (69 / 32 : ℝ) ∧
      |r3| ≤ C * U ^ (115 / 64 : ℝ) ∧
      |p1| ≤ C * U ^ (37 / 64 : ℝ) ∧
      |p2| ≤ C * U ^ (7 / 32 : ℝ) ∧
      |p3| ≤ C * U ^ (-9 / 64 : ℝ) := by
  intro a theta
  let M := A ^ 2 * L
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hL
  have hAM : A ≤ M := by
    have h1 : A ≤ A ^ 2 := by nlinarith only [hA]
    exact h1.trans (le_mul_of_one_le_right (by positivity) hL)
  have hALM : A * L ≤ M := by
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hA] : A ≤ A ^ 2) (by linarith)
  have hA0 : 0 ≤ A := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨C, hC, _, hNumerators⟩ := source_numerator_bounds hn hM hB
  refine ⟨C, hC, ?_⟩
  intro U v R uc r1 r2 r3 p1 p2 p3 hU hU1 hv hR huc hr1 hr2 hr3 hp1 hp2 hp3
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmarg := strip_exponent_margins hn
  have htheta : 0 < theta := hmarg.2.2.1
  have hlast : 0 < (n : ℝ) - 2 - (n : ℝ) / (a + 2) := by
    have hh := hmarg.2.2.2.2.2.2.2.2.2.2.2
    change (7 / 32 : ℝ) ≤ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * theta at hh
    nlinarith
  have hmul (b : ℝ) (hb : 0 < b) (hbe : 0 < b - (n : ℝ) / (a + 2)) : |v| ^ b * |uc| ^ (-1 / 2 : ℝ) ≤
      L * |v| ^ (b - (n : ℝ) / (a + 2)) := by
    calc
      _ ≤ |v| ^ b * (L * |v| ^ (-(n : ℝ) / (a + 2))) := by gcongr
      _ = _ := by
        by_cases hv0 : v = 0
        · subst v
          simp only [abs_zero, Real.zero_rpow hb.ne', Real.zero_rpow hbe.ne',
            zero_mul, mul_zero]
        · rw [← mul_assoc, mul_comm (|v| ^ b) L, mul_assoc,
            ← Real.rpow_add (abs_pos.mpr hv0)]
          congr 2
          ring
  have hr1' := hr1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  have hr2' : |r2| ≤ M * (U ^ (2 * a + 3) + U ^ (a + 2) *
      |v| ^ ((n : ℝ) - 1 - (n : ℝ) / (a + 2)) + |v| ^ (2 * (n : ℝ) - 2)) := by
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hmul ((n : ℝ) - 1) (by linarith) (by linarith))
        (by positivity : 0 ≤ U ^ (a + 2))) hA0
    have h0 := mul_le_mul_of_nonneg_right hAM (by positivity : 0 ≤ U ^ (2 * a + 3))
    have h1 := mul_le_mul_of_nonneg_right hALM (by positivity : 0 ≤ U ^ (a + 2) * |v| ^ ((n : ℝ) - 1 - (n : ℝ) / (a + 2)))
    have h2 := mul_le_mul_of_nonneg_right hAM (by positivity : 0 ≤ |v| ^ (2 * (n : ℝ) - 2))
    nlinarith only [hr2, hh, h0, h1, h2]
  have hr3' : |r3| ≤ M * (U ^ (3 * a + 4) + U ^ (a + 2) *
      |v| ^ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) + |v| ^ (2 * (n : ℝ) - 3)) := by
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hmul ((n : ℝ) - 2) (by linarith) hlast)
        (by positivity : 0 ≤ U ^ (a + 2))) hA0
    have h0 := mul_le_mul_of_nonneg_right hAM (by positivity : 0 ≤ U ^ (3 * a + 4))
    have h1 := mul_le_mul_of_nonneg_right hALM (by positivity : 0 ≤ U ^ (a + 2) * |v| ^ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)))
    have h2 := mul_le_mul_of_nonneg_right hAM (by positivity : 0 ≤ |v| ^ (2 * (n : ℝ) - 3))
    nlinarith only [hr3, hh, h0, h1, h2]
  have hp1' := hp1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  have hp2' : |p2| ≤ M * (U ^ (2 * a + 2) + |v| ^ ((n : ℝ) - 2) * U ^ (-1 / 2 : ℝ)) := by
    have hh := remove_sqrt_weight_sum hU hA hR hp2
    have he : U ^ (-1 / 2 : ℝ) * U ^ (2 * a + 5 / 2) = U ^ (2 * a + 2) := by
      rw [← Real.rpow_add hU]; congr 1 <;> ring
    have hA2M : A * A ≤ M := by simpa [M, pow_two] using le_mul_of_one_le_right (sq_nonneg A) hL
    calc
      _ ≤ (A * A) * (U ^ (-1 / 2 : ℝ) * (|v| ^ ((n : ℝ) - 2) + U ^ (2 * a + 5 / 2))) := hh
      _ = (A * A) * (U ^ (2 * a + 2) + |v| ^ ((n : ℝ) - 2) * U ^ (-1 / 2 : ℝ)) := by rw [mul_add, he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA2M (by positivity)
  have hp3' : |p3| ≤ M * (U ^ (3 * a + 3) + |v| ^ ((n : ℝ) - 3) * U ^ (-1 / 2 : ℝ) +
      |v| ^ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * U ^ (a + 1)) := by
    have hh := remove_sqrt_weight_sum hU hA hR hp3
    have he0 : U ^ (-1 / 2 : ℝ) * U ^ (3 * a + 7 / 2) = U ^ (3 * a + 3) := by
      rw [← Real.rpow_add hU]; congr 1 <;> ring
    have he1 : U ^ (-1 / 2 : ℝ) * U ^ (a + 3 / 2) = U ^ (a + 1) := by
      rw [← Real.rpow_add hU]; congr 1 <;> ring
    have hA2M : A * A ≤ M := by simpa [M, pow_two] using le_mul_of_one_le_right (sq_nonneg A) hL
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hmul ((n : ℝ) - 2) (by linarith) hlast)
        (by positivity : 0 ≤ U ^ (a + 1))) (by positivity : 0 ≤ A * A)
    have h0 := mul_le_mul_of_nonneg_right hA2M (by positivity : 0 ≤ U ^ (3 * a + 3))
    have h1 := mul_le_mul_of_nonneg_right hA2M (by positivity : 0 ≤ |v| ^ ((n : ℝ) - 3) * U ^ (-1 / 2 : ℝ))
    have h2 : A * A * L ≤ M := by dsimp [M]; rw [pow_two]
    have h2' := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ |v| ^ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * U ^ (a + 1))
    have he : U ^ (-1 / 2 : ℝ) * (U ^ (3 * a + 7 / 2) + |v| ^ ((n : ℝ) - 3) +
        |v| ^ ((n : ℝ) - 2) * |uc| ^ (-1 / 2 : ℝ) * U ^ (a + 3 / 2)) =
        U ^ (3 * a + 3) + |v| ^ ((n : ℝ) - 3) * U ^ (-1 / 2 : ℝ) +
        |v| ^ ((n : ℝ) - 2) * |uc| ^ (-1 / 2 : ℝ) * U ^ (a + 1) := by
      rw [mul_add, mul_add, he0]
      have ht : U ^ (-1 / 2 : ℝ) * (|v| ^ ((n : ℝ) - 2) * |uc| ^ (-1 / 2 : ℝ) * U ^ (a + 3 / 2)) =
          |v| ^ ((n : ℝ) - 2) * |uc| ^ (-1 / 2 : ℝ) * (U ^ (-1 / 2 : ℝ) * U ^ (a + 3 / 2)) := by ring
      rw [ht, he1]
      ring
    rw [he] at hh
    nlinarith only [hh, hc, h0, h1, h2']
  exact hNumerators U v v r1 r2 r3 p1 p2 p3 hU hU1 hv hv hr1' hr2' hr3' hp1' hp2' hp3'

end CriticalCollapse.MiscBGB
