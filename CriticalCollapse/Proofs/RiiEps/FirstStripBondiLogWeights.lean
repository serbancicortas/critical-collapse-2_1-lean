module

public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RiiEps.RetainedWeights
public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Rrx294 Elem

private theorem exp_sub_one_le_of_abs_le {x M : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - 1| ≤ (Real.exp M + 1) * |x| := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  by_cases hsmall : |x| ≤ 1
  · exact (Real.abs_exp_sub_one_le hsmall).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.one_le_exp_iff.mpr hM]) (abs_nonneg x))
  · have hexp : Real.exp x ≤ Real.exp M :=
      Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
    calc
      _ ≤ |Real.exp x| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ Real.exp M + 1 := by rw [abs_of_pos (Real.exp_pos x),abs_one]; gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_of_not_ge hsmall)

/-- RIIE1-BD (RIIE1-CLOSE §6.2 and RR-O2 B3–B4): the
literal strip cutoff bounds the radius logarithm uniformly. The same
logarithmic rows give the weighted radius logarithm and the perturbed
lapse-ratio difference used in the Bondi telescoping. -/
theorem first_strip_bondi_weights_of_bootstrap_logs (n : ℕ) (L eta B : ℝ)
    (heta : 0 < eta) (hB : 1 ≤ B) :
    ∃ M > 0, ∃ C ≥ 1, ∀ eps uIn : ℝ, 0 < eps → eps ≤ 1 → -1 ≤ uIn →
    ∀ p ∈ firstStripSourceDomain n L uIn eps, ∀ gE g rVE rV : ℝ,
      let U := |p.1|
      let ell := 1+|Real.log U|
      0 < gE → 0 < g → |g| ≤ B*U^(-(2 : ℝ)) →
      |Real.log (gE/g)| ≤ B*eps*ell →
      |Real.log (rVE/rV)| ≤ B*eps*ell →
      |gE-g| ≤ C*eps*U^(-2-eta) ∧ |gE| ≤ C*U^(-(2 : ℝ)) ∧
      |Real.log (rVE/rV)| ≤ M ∧ |Real.log (rVE/rV)| ≤ C*eps*U^(-eta) := by
  let M := B*(1+Real.log 2)
  have hM : 0 < M := mul_pos (zero_lt_one.trans_le hB)
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  let K := 1+1/eta
  let C := (Real.exp M + 1)*B^2*K
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hExp : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr hM.le
  have hB2 : B ≤ B^2 := by nlinarith only [mul_nonneg hB0 (sub_nonneg.mpr hB)]
  have hEB : Real.exp M*B ≤ C := by
    calc
      _ ≤ (Real.exp M+1)*B^2 :=
        mul_le_mul (by linarith) hB2 hB0 (by positivity)
      _ ≤ C := le_mul_of_one_le_right (by positivity) hK
  have hCB : B*K ≤ C := by
    dsimp only [C]
    apply mul_le_mul_of_nonneg_right _ hK0
    simpa only [one_mul] using
      (mul_le_mul (by linarith : (1 : ℝ) ≤ Real.exp M+1) hB2 hB0 (by positivity))
  have hBK : 1 ≤ B*K := by
    simpa only [one_mul] using mul_le_mul hB hK zero_le_one hB0
  have hC : 1 ≤ C := hBK.trans hCB
  refine ⟨M,hM,C,hC,?_⟩
  intro eps uIn he he1 huIn p hp gE g rVE rV U ell hgE hg hgSize hGamma hRadius
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he)
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hU1 : U ≤ 1 := by rw [show U = -p.1 from abs_of_neg hu]; linarith [hp.1]
  have hT : |uEps eps| ≤ U := by
    change |uEps eps| ≤ |p.1|
    rw [abs_of_neg (uEps_neg he),abs_of_neg hu]
    exact neg_le_neg hp.2.1
  have hscale : B*eps*ell ≤ M := by
    have hh := rrP_logWidth he hT hU1
    have hwidth : eps*ell ≤ 1+Real.log 2 := by
      dsimp only [ell]
      linarith only [hh,he1]
    simpa only [M, mul_assoc] using mul_le_mul_of_nonneg_left hwidth hB0
  have hpower : ell ≤ K*U^(-eta) := by
    simpa only [pow_one,Nat.cast_one,mul_one] using logarithmic_power_loss 1 hU hU1 heta
  have hscaled : B*eps*ell ≤ (B*K)*eps*U^(-eta) :=
    (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq (by ring)
  let x := Real.log (gE/g)
  have hx : |x| ≤ M := hGamma.trans hscale
  have hex : Real.exp x = gE/g := Real.exp_log (div_pos hgE hg)
  have hval : gE = Real.exp x*g := by rw [hex,div_mul_cancel₀ _ hg.ne']
  have hgDiff : |gE-g| = |Real.exp x-1| * |g| := by
    conv_lhs => rw [hval, ← sub_one_mul, abs_mul]
  have hGammaPower : |x| ≤ (B*K)*eps*U^(-eta) := hGamma.trans hscaled
  have hdiff : |gE-g| ≤ C*eps*U^(-2-eta) := by
    rw [hgDiff]
    calc
      _ ≤ ((Real.exp M+1)*((B*K)*eps*U^(-eta)))*(B*U^(-(2 : ℝ))) := by
        exact mul_le_mul
          ((exp_sub_one_le_of_abs_le hx).trans
            (mul_le_mul_of_nonneg_left hGammaPower (by positivity)))
          hgSize (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [show (-2 : ℝ)-eta = -eta+(-2) by ring,Real.rpow_add hU]
        dsimp only [C]
        ring
  have hsize : |gE| ≤ C*U^(-(2 : ℝ)) := by
    rw [hval,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact ((mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self x).trans hx)) hgSize
      (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hEB (by positivity))
  exact ⟨hdiff,hsize,hRadius.trans hscale,hRadius.trans (hscaled.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB he.le) (by positivity)))⟩

end CriticalCollapse.RiiEps
