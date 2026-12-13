module

public import CriticalCollapse.Proofs.MiscBGB.BackgroundNumerators
public import CriticalCollapse.Proofs.MiscBGB.SharpFamilies
public import CriticalCollapse.Proofs.MiscBGB.GeometryPoint

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36

/-- S2-K20 background base comparison (arXiv v1 L.1745): the two
printed forms of the gamma majorant agree exactly. -/
theorem background_gamma_weight {U a s : ℝ} (hU : 0 < U) (hs : 0 ≤ s) :
    (U ^ (2 : ℝ) + s * U ^ (-a))⁻¹ = U ^ a / (U ^ (a + 2) + s) := by
  have h0 : 0 < U ^ (2 : ℝ) + s * U ^ (-a) := by positivity
  have h1 : 0 < U ^ (a + 2) + s := by positivity
  have he : (U ^ (2 : ℝ) + s * U ^ (-a)) * U ^ a = U ^ (a + 2) + s := by
    rw [add_mul]
    have he0 : U ^ (2 : ℝ) * U ^ a = U ^ (a + 2) := by
      rw [← Real.rpow_add hU]; congr 1 <;> ring
    have he1 : U ^ (-a) * U ^ a = 1 := by rw [← Real.rpow_add hU]; simp
    rw [he0, mul_assoc, he1, mul_one]
  apply (eq_div_iff h1.ne').2
  rw [← he]
  rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

/-- S2-K20 background scalar-u comparison (arXiv v1 L.1751): the
full leading asymptotic implies the required U^-1 majorant. -/
theorem background_scalar_u {U a c A X : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hA : 0 ≤ A)
    (hX : |X - c / U| ≤ A * U ^ (1 - a * (a + 1))) :
    |X| ≤ (A + |c|) * U ^ (-1 : ℝ) := by
  have he : (-1 : ℝ) ≤ 1 - a * (a + 1) := by nlinarith
  have hb := Real.rpow_le_rpow_of_exponent_ge hU hU1 he
  have hc : |c / U| = |c| * U ^ (-1 : ℝ) := by
    rw [abs_div, abs_of_pos hU, Real.rpow_neg_one, div_eq_mul_inv]
  have hh := abs_add_le (X - c / U) (c / U)
  rw [sub_add_cancel, hc] at hh
  have h := mul_le_mul_of_nonneg_left hb hA
  nlinarith only [hh, hX, h]

/-- S2-K20 background analytic assembly (BDFAM-CLOSE section 2.6):
the actual printed background C0, asymptotic and square-root-weighted
jet bounds imply every background k-family slope with U^-12 and the
radial-null row with U^-8. This helper's primitive source rows must be
supplied by the full predecessor packages in a node-level application. -/
theorem background_slope_core {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {D S : J → Set (ℝ × ℝ)} {O r phi : J → ℝ × ℝ → ℝ}
    {uC : J → ℝ → ℝ} {Lambda c A B L : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (D j) (O j) (r j) (phi j))
    (hi : ∀ j, D j ⊆ closure (interior (D j))) (hSD : ∀ j, S j ⊆ D j)
    (hU : ∀ j p, p ∈ S j → 0 < |p.1| ∧ |p.1| ≤ 1)
    (hWidth : ∀ j p, p ∈ S j → |p.2| ≤
      B * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))))
    (hCurve : ∀ j p, p ∈ S j → |uC j p.2| ^ (-1 / 2 : ℝ) ≤
      L * |p.2| ^ (-(n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)))
    (hRadius : ∀ j p, p ∈ S j → A⁻¹ * |p.1| ≤ r j p ∧ r j p ≤ A * |p.1|)
    (hRU : ∀ j p, p ∈ S j → |partialU (D j) (r j) p + 1 / 2| ≤ A * |p.1| ^ (2 : ℝ))
    (hG0 : ∀ j p, p ∈ S j →
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (D j) (r j) p ∧
      partialV (D j) (r j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      bondiGamma (D j) (O j) (r j) p ≤ A *
        (|p.1| ^ (2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(1 - 1 / (2 * (n : ℝ)))))⁻¹ ∧
      O j p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))))
    (hPU : ∀ j p, p ∈ S j → |partialU (D j) (phi j) p - c / (|p.1|)| ≤
      A * |p.1| ^ (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1)))
    (hP1 : ∀ j p, p ∈ S j → |partialV (D j) (phi j) p| ≤ A *
      (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hR2 : ∀ j p, p ∈ S j → |partialV (D j) (partialV (D j) (r j)) p| ≤ A *
      (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) *
        |p.2| ^ ((n : ℝ) - 1) * |uC j p.2| ^ (-1 / 2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 2)))
    (hR3 : ∀ j p, p ∈ S j → |partialV (D j) (partialV (D j) (partialV (D j) (r j))) p| ≤ A *
      (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) *
        |p.2| ^ ((n : ℝ) - 2) * |uC j p.2| ^ (-1 / 2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 3)))
    (hP2 : ∀ j p, p ∈ S j → |Real.sqrt (r j p) * partialV (D j) (partialV (D j) (phi j)) p| ≤ A *
      (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 5 / 2)))
    (hP3 : ∀ j p, p ∈ S j → |Real.sqrt (r j p) * partialV (D j) (partialV (D j) (partialV (D j) (phi j))) p| ≤ A *
      (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
        |p.2| ^ ((n : ℝ) - 2) * |uC j p.2| ^ (-1 / 2 : ℝ) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 3 / 2))) :
    ∃ C > 0, ∀ j p, p ∈ S j →
      (∀ q : KFamily, |partialV (D j) (q.value (D j) (O j) (r j) (phi j)) p| ≤ C * |p.1| ^ (-12 : ℝ)) ∧
      |partialV (D j) (KFamily.value .radialNull (D j) (O j) (r j) (phi j)) p| ≤ C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨Cs, hCs, hNumerators⟩ := background_numerator_bounds hn hA hB hL
  let M := 2 + A + |c| + Cs + |Lambda| * A ^ 2
  have hA0 : 0 ≤ A := by linarith
  have hC0 := abs_nonneg c
  have hLM : 0 ≤ |Lambda| * A ^ 2 := by positivity
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hA, hCs, hC0, hLM]
  have hAM : A ≤ M := by dsimp [M]; linarith only [hA, hCs, hC0, hLM]
  have hCsM : Cs ≤ M := by dsimp [M]; linarith only [hA, hCs, hC0, hLM]
  have hPUM : A + |c| ≤ M := by dsimp [M]; linarith only [hA, hCs, hC0, hLM]
  have hRUM : A + 1 / 2 ≤ M := by dsimp [M]; linarith only [hA, hCs, hC0, hLM]
  have hLM' : |Lambda| * A ^ 2 ≤ M := by dsimp [M]; linarith only [hA, hCs, hC0, hLM]
  have hM0 : 0 < M := by linarith only [hM]
  have hAp : 0 < A := by linarith only [hA]
  obtain ⟨C, hC, hSlopes⟩ := sharp_family_slopes (Lambda := Lambda) hM
  refine ⟨C, hC, ?_⟩
  intro j p hp
  have hD := hSD j hp
  have hUp := hU j p hp
  have hUpos := hUp.1
  have hR := hRadius j p hp
  have hG := hG0 j p hp
  have hRc := (hsol j).2.2.2.1
  have hRp : 0 < r j p := (by positivity : 0 < A⁻¹ * |p.1|).trans_le hR.1
  obtain ⟨ha, ha1, _⟩ := strip_exponent_margins hn
  have ha0 : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by linarith only [ha]
  have hgeom := geometry_denominator_bounds hUp.1 hUp.2 (by positivity : 0 ≤ |p.2| ^ (2 * (n : ℝ) - 1))
    hA ha1 hG.1 (div_nonneg ((hsol j).2.2.2.2.2.1 p hD).le
      ((by positivity : 0 ≤ A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans hG.1))
    (by rw [← background_gamma_weight hUp.1 (by positivity : 0 ≤ |p.2| ^ (2 * (n : ℝ) - 1))]; exact hG.2.2.1)
  have hnums := hNumerators |p.1| p.2 (r j p) (uC j p.2)
    (partialV (D j) (r j) p) (partialV (D j) (partialV (D j) (r j)) p)
    (partialV (D j) (partialV (D j) (partialV (D j) (r j))) p)
    (partialV (D j) (phi j) p) (partialV (D j) (partialV (D j) (phi j)) p)
    (partialV (D j) (partialV (D j) (partialV (D j) (phi j))) p)
    hUp.1 hUp.2 (hWidth j p hp) hR.1 (hCurve j p hp)
    (by simpa only [abs_of_pos hgeom.1] using hG.2.1) (hR2 j p hp) (hR3 j p hp)
    (hP1 j p hp) (hP2 j p hp) (hP3 j p hp)
  obtain ⟨hr1, hr2, hr3, hp1, hp2, hp3⟩ := hnums
  have hru : |partialU (D j) (r j) p| ≤ M := by
    have hpow := Real.rpow_le_one hUp.1.le hUp.2 (by norm_num : (0 : ℝ) ≤ 2)
    have hh := abs_add_le (partialU (D j) (r j) p + 1 / 2) (-(1 / 2) : ℝ)
    have he : partialU (D j) (r j) p + 1 / 2 + (-(1 / 2) : ℝ) = partialU (D j) (r j) p := by ring
    rw [he] at hh
    norm_num at hh
    have hm := mul_le_mul_of_nonneg_left hpow hA0
    have hb := hRU j p hp
    linarith only [hh, hm, hb, hRUM]
  have hpu := (background_scalar_u hUp.1 hUp.2 ha0 ha1 hA0 (hPU j p hp)).trans
    (mul_le_mul_of_nonneg_right hPUM (by positivity))
  have hruv : |partialV (D j) (partialU (D j) (r j)) p| ≤ M := by
    have he := DoubleNull.partialU_partialV_comm (hRc.of_le (by norm_num)) (hsol j).2.1 hD (hi j hD)
    have hwave := ((hsol j).2.2.2.2.2.2 p hD).2.1
    have hO := (hsol j).2.2.2.2.2.1 p hD
    have hpow := Real.rpow_le_one hUp.1.le hUp.2 ha0
    have hbound : |Lambda| * O j p * r j p ≤ |Lambda| * A ^ 2 := by
      calc
        _ ≤ |Lambda| * (A * |p.1| ^ (1 - 1 / (2 * (n : ℝ)))) * (A * |p.1|) := by gcongr; exact hG.2.2.2; exact hR.2
        _ ≤ |Lambda| * (A * 1) * (A * 1) := by gcongr <;> first | exact hpow | exact hUp.2
        _ = _ := by ring
    have heq : partialV (D j) (partialU (D j) (r j)) p = Lambda / 2 * O j p * r j p := by rw [← he]; linarith only [hwave]
    rw [heq, abs_mul, abs_mul, abs_div, abs_of_pos hO, abs_of_pos hRp]
    norm_num
    have hz : 0 ≤ |Lambda| * O j p * r j p := by positivity
    nlinarith only [hbound, hLM', hz]
  apply hSlopes (D j) (O j) (r j) (phi j) p |p.1| (hsol j) (hi j) hD hUp.1 hUp.2
  · exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hM0 hAp).2 hAM) (abs_nonneg _)).trans hR.1
  · exact hR.2.trans (mul_le_mul_of_nonneg_right hAM (abs_nonneg _))
  · exact hru
  · exact hruv
  · exact hpu
  · exact hgeom.2.2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hr1.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hr2.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hr3.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hp1.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hp2.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hp3.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hgeom.2.1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hgeom.1.ne'

end CriticalCollapse.MiscBGB
