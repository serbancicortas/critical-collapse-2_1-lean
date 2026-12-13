module

public import CriticalCollapse.Proofs.RrChainA.CompleteComparison

@[expose] public section
namespace CriticalCollapse.RrChainA

/-- Graph node RR-65-1 (P63-65-RERUNS L410–415): on the Region I
side of the matching curve the outgoing power controls the missing radial
power. This is comparison calculus, with no solution premise. -/
theorem rr651_overlapPower {U Y K a : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (_hY : 0 ≤ Y) (hK : 0 < K) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hcurve : K*U^(a+2) ≤ Y) :
    U^(a+2) ≤ K^(-a)*Y^a := by
  have he : a*(a+2) ≤ a+2 := by nlinarith
  have hp := Real.rpow_le_rpow_of_exponent_ge hU hU1 he
  have hm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity : 0 ≤ K*U^(a+2)) hcurve ha)
    (Real.rpow_nonneg hK.le (-a))
  have hid : K^(-a)*(K*U^(a+2))^a = U^(a*(a+2)) := by
    rw [Real.mul_rpow hK.le (by positivity),← mul_assoc,← Real.rpow_add hK,
      neg_add_cancel,Real.rpow_zero,one_mul,← Real.rpow_mul hU.le]
    congr 1
    ring
  exact hp.trans (hid ▸ hm)

/-- Graph node RR-65-1 (P63-65-RERUNS L410–415): normalize the
Region I quotient-lapse comparison before the change of outgoing chart. -/
theorem rr651_overlapNormalized {U Y a C g : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hC : 0 < C) (hg : 0 < g)
    (hlo : C⁻¹*(U/Y)^a ≤ g) (hhi : g ≤ C*(U/Y)^a) :
    C⁻¹*Y^a ≤ U^a/g ∧ U^a/g ≤ C*Y^a := by
  have hpow : (U/Y)^a = U^a/Y^a := Real.div_rpow hU.le hY.le a
  rw [hpow] at hlo hhi
  have hu : 0 < U^a := Real.rpow_pos_of_pos hU _
  have hy : 0 < Y^a := Real.rpow_pos_of_pos hY _
  constructor
  · apply (le_div_iff₀ hg).mpr
    have hh := (le_div_iff₀ hy).mp (show g ≤ C*U^a/Y^a by
      simpa only [mul_div_assoc] using hhi)
    have hi : C⁻¹*C = 1 := inv_mul_cancel₀ hC.ne'
    have H := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hC.le)
    simp only [← mul_assoc] at H
    rw [hi,one_mul] at H
    simpa only [mul_comm,mul_left_comm,mul_assoc] using H
  · apply (div_le_iff₀ hg).mpr
    have hh := (div_le_iff₀ hy).mp (show C⁻¹*U^a/Y^a ≤ g by
      simpa only [mul_div_assoc] using hlo)
    have hi : C*C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
    have H := mul_le_mul_of_nonneg_left hh hC.le
    simp only [← mul_assoc] at H
    rw [hi,one_mul] at H
    simpa only [mul_comm,mul_left_comm,mul_assoc] using H

/-- Graph node RR-65-1 (P63-65-RERUNS L410–415): convert both
overlap comparisons to the full sum with one coefficient. -/
theorem rr651_overlapComparisons {C F N Y T R d : ℝ}
    (hC : 1 ≤ C) (hF : 1 ≤ F) (hd : 1 ≤ d)
    (hY : 0 ≤ Y) (hT : 0 ≤ T) (hTY : T ≤ (F-1)*Y)
    (hNlo : C⁻¹*Y ≤ N) (hNhi : N ≤ C*Y)
    (hRlo : Y/4 ≤ R) (hRhi : R ≤ d*Y) :
    let A := 4*(1+C)*(1+F)*(1+d)
    1 ≤ A ∧
      (A⁻¹*(T+Y) ≤ 2*N ∧ 2*N ≤ 2*A*(T+Y)) ∧
      (A⁻¹*(T+Y) ≤ R ∧ R ≤ A*(T+Y)) := by
  intro A
  have hCp : 0 < C := by linarith
  have hFp : 0 < F := by linarith
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ F)]
  have hA0 : 0 < A := by linarith
  have hAC : C ≤ A := by dsimp [A]; nlinarith [mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ F)]
  have hAd : d ≤ A := by dsimp [A]; nlinarith [mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ F)]
  have hCF : C*F ≤ A := by
    have hh : C*F ≤ (1+C)*(1+F) := by nlinarith
    have hp : 0 ≤ (1+C)*(1+F) := by positivity
    dsimp [A]
    nlinarith
  have h4F : 4*F ≤ A := by
    have hh : F ≤ (1+C)*(1+F) := by nlinarith
    have hp : 0 ≤ (1+C)*(1+F) := by positivity
    dsimp [A]
    nlinarith
  have hN : 0 ≤ N := (by positivity : 0 ≤ C⁻¹*Y).trans hNlo
  have hR : 0 ≤ R := (by positivity : 0 ≤ Y/4).trans hRlo
  have hsum : T+Y ≤ F*Y := by linarith
  have hYN : Y ≤ C*N := by
    have hh := mul_le_mul_of_nonneg_left hNlo hCp.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hCp.ne',one_mul] using hh
  have hSN : T+Y ≤ A*N := hsum.trans ((mul_le_mul_of_nonneg_left hYN hFp.le).trans (by
    simpa only [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_right hCF hN))
  have hSR : T+Y ≤ A*R := by nlinarith [mul_le_mul_of_nonneg_left hRlo hFp.le,
    mul_le_mul_of_nonneg_right h4F hR]
  refine ⟨hA,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have hh := mul_le_mul_of_nonneg_left hSN (inv_pos.mpr hA0).le
    rw [← mul_assoc,inv_mul_cancel₀ hA0.ne',one_mul] at hh
    linarith
  · have hh : C*Y ≤ A*(T+Y) := by nlinarith [mul_le_mul_of_nonneg_right hAC hY]
    linarith
  · have hh := mul_le_mul_of_nonneg_left hSR (inv_pos.mpr hA0).le
    simpa only [← mul_assoc,inv_mul_cancel₀ hA0.ne',one_mul] using hh
  · exact hRhi.trans (by nlinarith [mul_le_mul_of_nonneg_right hAd hY])

end CriticalCollapse.RrChainA
