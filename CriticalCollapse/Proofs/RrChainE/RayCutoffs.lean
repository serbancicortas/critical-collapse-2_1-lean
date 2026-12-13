module

public import CriticalCollapse.Proofs.RrChainE.RayQuotients

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Corner value): choose
positive source cone and epsilon thresholds before eta, the point and
fields. The background incoming-radius asymptotic and BD incoming error
then give both positive denominator lower bounds. No positivity or
logarithmic ratio estimate is assumed as a separate proof step. -/
theorem rm61omega_incomingCutoffs {A B power : ℝ}
    (hA : 4 ≤ A) (hB : 0 ≤ B) (hpower : 0 < power) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ eps0 > 0, eps0 ≤ 1 ∧
      ∀ U eps eta d dE : ℝ, 0 < U → U ≤ U0 → 0 ≤ eps → eps ≤ eps0 → eta ≤ 1 →
      |d-1/2| ≤ A*U^power → |dE-d| ≤ B*eps*U^(2-eta) →
      A⁻¹ ≤ d ∧ A⁻¹ ≤ dE ∧ d ≤ 3/4 ∧ dE ≤ 3/4 := by
  let t := 1/(8*(A+1))
  let U0 := min 1 (t^(power⁻¹))
  let eps0 := min 1 (1/(8*(B+1)))
  have hA0 : 0 < A := by linarith only [hA]
  have ht : 0 < t := by dsimp only [t]; positivity
  have hU0 : 0 < U0 := lt_min (by norm_num) (Real.rpow_pos_of_pos ht _)
  have heps0 : 0 < eps0 := lt_min (by norm_num) (by positivity)
  refine ⟨U0,hU0,min_le_left _ _,eps0,heps0,min_le_left _ _,?_⟩
  intro U eps eta d dE hU hUcut he0 hecut heta hbase hdiff
  have hU1 : U ≤ 1 := hUcut.trans (min_le_left _ _)
  have hpow : U^power ≤ t :=
    (Real.rpow_le_rpow hU.le (hUcut.trans (min_le_right _ _)) hpower.le).trans_eq
      (Real.rpow_inv_rpow ht.le hpower.ne')
  have hsmall : A*U^power ≤ (1/8 : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hpow hA0.le
    have htA : A*t ≤ (1/8 : ℝ) := by
      dsimp only [t]
      rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 8*(A+1))]
      linarith
    exact H.trans htA
  have heB : B*eps ≤ (1/8 : ℝ) := by
    have H := mul_le_mul_of_nonneg_left (hecut.trans (min_le_right _ _)) hB
    have hBB : B*(1/(8*(B+1))) ≤ (1/8 : ℝ) := by
      rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 8*(B+1))]
      linarith
    exact H.trans hBB
  have hpw : U^(2-eta) ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith only [heta])
  have hdiffSmall : |dE-d| ≤ (1/8 : ℝ) := hdiff.trans
    ((mul_le_mul_of_nonneg_left hpw (mul_nonneg hB he0)).trans (by simpa using heB))
  have hbaseSmall := abs_le.mp (hbase.trans hsmall)
  have hdeltaSmall := abs_le.mp hdiffSmall
  have hi : A⁻¹ ≤ (1/4 : ℝ) := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hA
  exact ⟨by linarith only [hi,hbaseSmall.1],
    by linarith only [hi,hbaseSmall.1,hdeltaSmall.1],
    by linarith only [hbaseSmall.2],by linarith only [hbaseSmall.2,hdeltaSmall.2]⟩

end CriticalCollapse.RrChainE
