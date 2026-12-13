module

public import CriticalCollapse.Proofs.MiscBGB.SharpScalar

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 gamma arithmetic (BDFAM-CLOSE section 2.6): the actual
first/second gamma and gamma-bar slope polynomials have a common U^-12
majorant. The coefficient is chosen before all evaluated source jets. -/
theorem sharp_gamma_polynomial {M Lambda : ℝ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ U R G P Q r1 PV QV F GV FV GGV BV BBV : ℝ,
      0 < U → U ≤ 1 →
      |R| ≤ M * U ^ (1 : ℝ) →
      |G| ≤ M * U ^ (-2 : ℝ) →
      |P| ≤ M ^ 2 * U ^ (-155 / 64 : ℝ) →
      |Q| ≤ (M ^ 3 + M ^ 5) * U ^ (-401 / 64 : ℝ) →
      |r1| ≤ M * U ^ (161 / 64 : ℝ) →
      |PV| ≤ (M ^ 4 + M ^ 6) * U ^ (-240 / 64 : ℝ) →
      |QV| ≤ (M ^ 3 + 4 * M ^ 5 + 3 * M ^ 7) * U ^ (-486 / 64 : ℝ) →
      F = G * R * P ^ 2 → GV = F * r1 →
      FV = GV * R * P ^ 2 + G * r1 * P ^ 2 + 2 * G * R * P * PV →
      GGV = FV * R * P ^ 2 + F * r1 * P ^ 2 + 2 * F * R * P * PV +
        GV * P ^ 2 + 2 * G * P * PV + 2 * GV * R * P * Q +
        2 * G * r1 * P * Q + 2 * G * R * PV * Q + 2 * G * R * P * QV →
      BV = -Lambda * (GV * R + G * r1) →
      BBV = -Lambda * (GV + r1 * F + R * FV) →
      |GV| ≤ C * U ^ (-12 : ℝ) ∧ |FV| ≤ C * U ^ (-12 : ℝ) ∧
      |GGV| ≤ C * U ^ (-12 : ℝ) ∧ |BV| ≤ C * U ^ (-12 : ℝ) ∧
      |BBV| ≤ C * U ^ (-12 : ℝ) := by
  let CP := M ^ 4 + M ^ 6
  let CQ := M ^ 3 + M ^ 5
  let CQV := M ^ 3 + 4 * M ^ 5 + 3 * M ^ 7
  let AF := M ^ 12 + M ^ 6 + 2 * M ^ 4 * CP
  let AG := AF * M ^ 5 + M ^ 11 + 2 * M ^ 9 * CP + M ^ 11 +
    2 * M ^ 3 * CP + 2 * M ^ 10 * CQ + 2 * M ^ 4 * CQ +
    2 * M ^ 2 * CP * CQ + 2 * M ^ 4 * CQV
  let AB := |Lambda| * (M ^ 8 + M ^ 2)
  let ABB := |Lambda| * (M ^ 7 + M ^ 7 + M * AF)
  let C := 1 + M ^ 7 + AF + AG + AB + ABB
  have hM0 : 0 ≤ M := by linarith
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCQ : 0 ≤ CQ := by dsimp [CQ]; positivity
  have hCQV : 0 ≤ CQV := by dsimp [CQV]; positivity
  have hAF : 0 ≤ AF := by dsimp [AF]; positivity
  have hAG : 0 ≤ AG := by dsimp [AG]; positivity
  have hAB : 0 ≤ AB := by dsimp [AB]; positivity
  have hABB : 0 ≤ ABB := by dsimp [ABB]; positivity
  have hM7 : 0 ≤ M ^ 7 := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC7 : M ^ 7 ≤ C := by dsimp [C]; linarith
  have hCF : AF ≤ C := by dsimp [C]; linarith
  have hCG : AG ≤ C := by dsimp [C]; linarith
  have hCB : AB ≤ C := by dsimp [C]; linarith
  have hCBB : ABB ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro U R G P Q r1 PV QV F GV FV GGV BV BBV hU hU1 hR hG hP hQ hr1 hPV hQV eF eGV eFV eGGV eBV eBBV
  change |Q| ≤ CQ * U ^ (-401 / 64 : ℝ) at hQ
  change |PV| ≤ CP * U ^ (-240 / 64 : ℝ) at hPV
  change |QV| ≤ CQV * U ^ (-486 / 64 : ℝ) at hQV
  have htwo : |(2 : ℝ)| ≤ 2 * U ^ (0 : ℝ) := by norm_num
  have hF : |F| ≤ M ^ 6 * U ^ (-374 / 64 : ℝ) := by
    rw [eF]
    convert weighted_mul hU (weighted_mul hU hG hR) (weighted_pow hU hP 2) using 1 <;> ring_nf
  have hGV : |GV| ≤ M ^ 7 * U ^ (-213 / 64 : ℝ) := by
    rw [eGV]
    convert weighted_mul hU hF hr1 using 1 <;> ring_nf
  have FV0 : |GV * R * P ^ 2| ≤ ((M ^ 7) * (M) * (M ^ 2) ^ 2) * U ^ (-459 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU hGV hR) (weighted_pow hU hP 2)) using 1 <;> ring_nf
  have FV1 : |G * r1 * P ^ 2| ≤ ((M) * (M) * (M ^ 2) ^ 2) * U ^ (-277 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU hG hr1) (weighted_pow hU hP 2)) using 1 <;> ring_nf
  have FV2 : |2 * G * R * P * PV| ≤ ((2) * (M) * (M) * (M ^ 2) * (CP)) * U ^ (-459 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hG) hR) hP) hPV) using 1 <;> ring_nf
  have hFV : |FV| ≤ AF * U ^ (-459 / 64 : ℝ) := by
    rw [eFV]
    convert (weighted_add (weighted_add (weighted_weaken (b := (-459 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) FV0) (weighted_weaken (b := (-459 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) FV1)) (weighted_weaken (b := (-459 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) FV2)) using 1 <;> dsimp [AF] <;> ring_nf
  have GGV0 : |FV * R * P ^ 2| ≤ ((AF) * (M) * (M ^ 2) ^ 2) * U ^ (-705 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU hFV hR) (weighted_pow hU hP 2)) using 1 <;> ring_nf
  have GGV1 : |F * r1 * P ^ 2| ≤ ((M ^ 6) * (M) * (M ^ 2) ^ 2) * U ^ (-523 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU hF hr1) (weighted_pow hU hP 2)) using 1 <;> ring_nf
  have GGV2 : |2 * F * R * P * PV| ≤ ((2) * (M ^ 6) * (M) * (M ^ 2) * (CP)) * U ^ (-705 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hF) hR) hP) hPV) using 1 <;> ring_nf
  have GGV3 : |GV * P ^ 2| ≤ ((M ^ 7) * (M ^ 2) ^ 2) * U ^ (-523 / 64 : ℝ) := by
    convert (weighted_mul hU hGV (weighted_pow hU hP 2)) using 1 <;> ring_nf
  have GGV4 : |2 * G * P * PV| ≤ ((2) * (M) * (M ^ 2) * (CP)) * U ^ (-523 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hG) hP) hPV) using 1 <;> ring_nf
  have GGV5 : |2 * GV * R * P * Q| ≤ ((2) * (M ^ 7) * (M) * (M ^ 2) * (CQ)) * U ^ (-705 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hGV) hR) hP) hQ) using 1 <;> ring_nf
  have GGV6 : |2 * G * r1 * P * Q| ≤ ((2) * (M) * (M) * (M ^ 2) * (CQ)) * U ^ (-523 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hG) hr1) hP) hQ) using 1 <;> ring_nf
  have GGV7 : |2 * G * R * PV * Q| ≤ ((2) * (M) * (M) * (CP) * (CQ)) * U ^ (-705 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hG) hR) hPV) hQ) using 1 <;> ring_nf
  have GGV8 : |2 * G * R * P * QV| ≤ ((2) * (M) * (M) * (M ^ 2) * (CQV)) * U ^ (-705 / 64 : ℝ) := by
    convert (weighted_mul hU (weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hG) hR) hP) hQV) using 1 <;> ring_nf
  have hGGV : |GGV| ≤ AG * U ^ (-705 / 64 : ℝ) := by
    rw [eGGV]
    convert (weighted_add (weighted_add (weighted_add (weighted_add (weighted_add (weighted_add (weighted_add (weighted_add (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV0) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV1)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV2)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV3)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV4)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV5)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV6)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV7)) (weighted_weaken (b := (-705 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) GGV8)) using 1 <;> dsimp [AG] <;> ring_nf
  have hLambda : |-Lambda| ≤ |Lambda| * U ^ (0 : ℝ) := by simp
  have hb1 : |GV * R| ≤ M ^ 8 * U ^ (-149 / 64 : ℝ) := by
    convert weighted_mul hU hGV hR using 1 <;> ring_nf
  have hb2 : |G * r1| ≤ M ^ 2 * U ^ (33 / 64 : ℝ) := by
    convert weighted_mul hU hG hr1 using 1 <;> ring_nf
  have hBV : |BV| ≤ AB * U ^ (-149 / 64 : ℝ) := by
    rw [eBV]
    convert weighted_mul hU hLambda (weighted_add hb1
      (weighted_weaken (b := (-149 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) hb2)) using 1 <;> dsimp [AB] <;> ring_nf
  have hb3 : |r1 * F| ≤ M ^ 7 * U ^ (-213 / 64 : ℝ) := by
    convert weighted_mul hU hr1 hF using 1 <;> ring_nf
  have hb4 : |R * FV| ≤ (M * AF) * U ^ (-395 / 64 : ℝ) := by
    convert weighted_mul hU hR hFV using 1 <;> ring_nf
  have hBBV : |BBV| ≤ ABB * U ^ (-395 / 64 : ℝ) := by
    rw [eBBV]
    convert weighted_mul hU hLambda (weighted_add (weighted_add
      (weighted_weaken (b := (-395 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) hGV)
      (weighted_weaken (b := (-395 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) hb3)) hb4) using 1 <;> dsimp [ABB] <;> ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (weighted_weaken hU hU1 (by positivity) (by norm_num) hGV).trans
      (mul_le_mul_of_nonneg_right hC7 (by positivity))
  · exact (weighted_weaken hU hU1 hAF (by norm_num) hFV).trans
      (mul_le_mul_of_nonneg_right hCF (by positivity))
  · exact (weighted_weaken hU hU1 hAG (by norm_num) hGGV).trans
      (mul_le_mul_of_nonneg_right hCG (by positivity))
  · exact (weighted_weaken hU hU1 hAB (by norm_num) hBV).trans
      (mul_le_mul_of_nonneg_right hCB (by positivity))
  · exact (weighted_weaken hU hU1 hABB (by norm_num) hBBV).trans
      (mul_le_mul_of_nonneg_right hCBB (by positivity))

end CriticalCollapse.MiscBGB
