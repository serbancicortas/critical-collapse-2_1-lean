module

public import CriticalCollapse.Proofs.MiscBGB.SlopeGamma
public import CriticalCollapse.Proofs.MiscBGB.SlopeNull
public import CriticalCollapse.Proofs.MiscBGB.SharpGamma

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- S2-K20 analytic assembly (BDFAM-CLOSE sections 2.2 and 2.6):
primitive sharp double-null jets imply every actual k-family slope with
U^-12, and the direct radial-null row with U^-8. The common constant is
chosen before the solution, domain, point and U. This helper does not
assume any Bondi family slope as a premise. -/
theorem sharp_family_slopes {M Lambda : ℝ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ (D : Set (ℝ × ℝ)) (O r phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (U : ℝ),
      IsDoubleNullSolution 3 Lambda D O r phi →
      D ⊆ closure (interior D) → p ∈ D → 0 < U → U ≤ 1 →
      M⁻¹ * U ≤ r p → r p ≤ M * U →
      |partialU D r p| ≤ M → |partialV D (partialU D r) p| ≤ M →
      |partialU D phi p| ≤ M * U ^ (-1 : ℝ) →
      |bondiGamma D O r p| ≤ M * U ^ (-2 : ℝ) →
      |partialV D r p| ≤ M * U ^ (161 / 64 : ℝ) →
      |partialV D (partialV D r) p| ≤ M * U ^ (69 / 32 : ℝ) →
      |partialV D (partialV D (partialV D r)) p| ≤ M * U ^ (115 / 64 : ℝ) →
      |partialV D phi p| ≤ M * U ^ (37 / 64 : ℝ) →
      |partialV D (partialV D phi) p| ≤ M * U ^ (7 / 32 : ℝ) →
      |partialV D (partialV D (partialV D phi)) p| ≤ M * U ^ (-9 / 64 : ℝ) →
      |(partialV D r p)⁻¹| ≤ M * U ^ (-3 : ℝ) →
      partialV D r p ≠ 0 →
      (∀ q : KFamily, |partialV D (q.value D O r phi) p| ≤ C * U ^ (-12 : ℝ)) ∧
      |partialV D (KFamily.value .radialNull D O r phi) p| ≤ C * U ^ (-8 : ℝ) := by
  obtain ⟨Cg, hCg, hGamma⟩ := sharp_gamma_polynomial (Lambda := Lambda) hM
  let CP := M ^ 4 + M ^ 6
  let CQV := M ^ 3 + 4 * M ^ 5 + 3 * M ^ 7
  let CN := 3 * M ^ 6 + M ^ 6
  let C := Cg + CP + CQV + CN
  have hM0 : 0 ≤ M := by linarith
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCQV : 0 ≤ CQV := by dsimp [CQV]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  have hCG : Cg ≤ C := by dsimp [C]; linarith
  have hC1 : CP ≤ C := by dsimp [C]; linarith
  have hC2 : CQV ≤ C := by dsimp [C]; linarith
  have hCN' : CN ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro D O r phi p U hs hi hp hU hU1 hr hrU hru hruv hpu hG hr1 hr2 hr3 hp1 hp2 hp3 hiv hv
  have hr0 : 0 < r p := (by positivity : 0 < M⁻¹ * U).trans_le hr
  have hR : |r p| ≤ M * U ^ (1 : ℝ) := by simpa [abs_of_pos hr0] using hrU
  have hrC3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrC2 : ContDiffOn ℝ 2 r D := hrC3.of_le (by norm_num)
  have hpC3 := hs.2.2.2.2.1
  have hpC2 : ContDiffOn ℝ 2 phi D := hpC3.of_le (by norm_num)
  have ePV : partialV D (radial D r phi) p =
      radial D r (radial D r phi) p * partialV D r p := by
    exact (div_mul_cancel₀ _ hv).symm
  obtain ⟨hP, hQ, hPV, hQV⟩ := sharp_scalar_jets hU hU1 hM hp1 hp2 hp3 hr1 hr2 hr3 hiv
    (show radial D r phi p = _ by simp only [radial, div_eq_mul_inv])
    (endpoint_radial_two hs.2.1 hrC2 hpC2 hp hv) ePV
    (outgoing_radial_two hs.2.1 hrC3 hpC3 hp hv)
  have eGV : partialV D (bondiGamma D O r) p =
      radial D r (bondiGamma D O r) p * partialV D r p :=
    (div_mul_cancel₀ _ hv).symm
  have hGs := hGamma U (r p) (bondiGamma D O r p)
    (radial D r phi p) (radial D r (radial D r phi) p) (partialV D r p)
    (partialV D (radial D r phi) p) (partialV D (radial D r (radial D r phi)) p)
    (radial D r (bondiGamma D O r) p) (partialV D (bondiGamma D O r) p)
    (partialV D (radial D r (bondiGamma D O r)) p)
    (partialV D (radial D r (radial D r (bondiGamma D O r))) p)
    (partialV D (radial D r (bondiGammabar D r)) p)
    (partialV D (radial D r (radial D r (bondiGammabar D r))) p)
    hU hU1 hR hG hP hQ hr1 hPV hQV (endpoint_gamma_one hs hp hv) eGV
    (outgoing_gamma_one hs hp hv) (outgoing_gamma_two hs hp hv)
    (outgoing_gammabar hs hi hp hv).1 (outgoing_gammabar hs hi hp hv).2
  obtain ⟨hG0, hG1, hG2, hB1, hB2⟩ := hGs
  have hN : |partialV D (radial D r (partialU D phi)) p| ≤ CN * U ^ (-8 : ℝ) := by
    apply radial_null_slope_of_jets hs hi hp hU hU1 hM hr hru _ hruv _ hpu _ _ hiv hv
    · exact (weighted_weaken (b := (0 : ℝ)) hU hU1 hM0 (by norm_num) hr1).trans_eq (by rw [Real.rpow_zero, mul_one])
    · exact (weighted_weaken (b := (0 : ℝ)) hU hU1 hM0 (by norm_num) hr2).trans_eq (by rw [Real.rpow_zero, mul_one])
    · exact weighted_weaken hU hU1 hM0 (by norm_num) hp1
    · exact weighted_weaken hU hU1 hM0 (by norm_num) hp2
  have hN' : |partialV D (radial D r (partialU D phi)) p| ≤ C * U ^ (-8 : ℝ) :=
    hN.trans (mul_le_mul_of_nonneg_right hCN' (by positivity))
  have hN12 := weighted_weaken hU hU1 hC.le (show (-12 : ℝ) ≤ -8 by norm_num) hN'
  have hP12 := (weighted_weaken hU hU1 hCP (show (-12 : ℝ) ≤ -240 / 64 by norm_num) hPV).trans
    (mul_le_mul_of_nonneg_right hC1 (by positivity))
  have hQ12 := (weighted_weaken hU hU1 hCQV (show (-12 : ℝ) ≤ -486 / 64 by norm_num) hQV).trans
    (mul_le_mul_of_nonneg_right hC2 (by positivity))
  have hG0' := hG0.trans (mul_le_mul_of_nonneg_right hCG (by positivity : 0 ≤ U ^ (-12 : ℝ)))
  have hG1' := hG1.trans (mul_le_mul_of_nonneg_right hCG (by positivity : 0 ≤ U ^ (-12 : ℝ)))
  have hG2' := hG2.trans (mul_le_mul_of_nonneg_right hCG (by positivity : 0 ≤ U ^ (-12 : ℝ)))
  have hB1' := hB1.trans (mul_le_mul_of_nonneg_right hCG (by positivity : 0 ≤ U ^ (-12 : ℝ)))
  have hB2' := hB2.trans (mul_le_mul_of_nonneg_right hCG (by positivity : 0 ≤ U ^ (-12 : ℝ)))
  refine ⟨?_, hN'⟩
  intro q
  cases q with
  | gamma i =>
    fin_cases i
    · simpa [KFamily.value] using hG0'
    · simpa [KFamily.value] using hG1'
    · simpa [KFamily.value, Function.iterate_succ_apply'] using hG2'
  | gammabar i =>
    fin_cases i
    · simpa [KFamily.value] using hB1'
    · simpa [KFamily.value, Function.iterate_succ_apply'] using hB2'
  | scalar i =>
    fin_cases i
    · simpa [KFamily.value] using hP12
    · simpa [KFamily.value, Function.iterate_succ_apply'] using hQ12
  | radialNull => exact hN12

end CriticalCollapse.MiscBGB
