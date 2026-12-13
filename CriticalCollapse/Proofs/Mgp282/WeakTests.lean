module

public import CriticalCollapse.Proofs.Mgp282.StepCD

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Distributions

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L630): the nonconservative
transport distribution has exactly the source formal-adjoint test identity.
Here `gbR` is the classical radial derivative of gamma-bar. -/
lemma transport_distribution_test {U : Set (ℝ × ℝ)} {g h gb gbR : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hgb : ContinuousOn gb U) (hgbR : ContinuousOn gbR U)
    (he : Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1,0) (regularDist U g) -
      (1 / 2 : ℝ) • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0,1)
        (regularDist U (fun q => gb q * g q)) +
      (1 / 2 : ℝ) • regularDist U (fun q => gbR q * g q) = regularDist U h)
    (τ : TestFunction (⟨interior U, isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    (∫ q, g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
      gbR q / 2 * τ q)) = ∫ q, h q * τ q := by
  have hgi := (hg.mono interior_subset).locallyIntegrableOn (μ := volume)
    isOpen_interior.measurableSet
  have hhi := (hh.mono interior_subset).locallyIntegrableOn (μ := volume)
    isOpen_interior.measurableSet
  have hbgi := ((hgb.mul hg).mono interior_subset).locallyIntegrableOn (μ := volume)
    isOpen_interior.measurableSet
  have hbgri := ((hgbR.mul hg).mono interior_subset).locallyIntegrableOn (μ := volume)
    isOpen_interior.measurableSet
  let τu : TestFunction (⟨interior U, isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ := TestFunction.lineDerivCLM ℝ (1,0) τ
  let τr : TestFunction (⟨interior U, isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ := TestFunction.lineDerivCLM ℝ (0,1) τ
  have hiu : Integrable (fun q => g q * fderiv ℝ τ q (1,0)) := by
    simpa only [smul_eq_mul, τu, test_direction_apply, mul_comm] using τu.integrable_smul hgi
  have hir : Integrable (fun q => gb q * g q * fderiv ℝ τ q (0,1)) := by
    simpa only [smul_eq_mul, Pi.mul_apply, τr, test_direction_apply, mul_comm] using τr.integrable_smul hbgi
  have hi0 : Integrable (fun q => gbR q * g q * τ q) := by
    simpa only [smul_eq_mul, Pi.mul_apply, mul_comm] using τ.integrable_smul hbgri
  have hv := congrArg (fun T => T τ) he
  simp only [add_apply, sub_apply, smul_apply,
    smul_eq_mul, Distribution.lineDerivCLM_apply] at hv
  unfold regularDist at hv
  rw [Distribution.ofFun_apply hgi, Distribution.ofFun_apply hbgi,
    Distribution.ofFun_apply hbgri, Distribution.ofFun_apply hhi] at hv
  simp only [smul_eq_mul, test_direction_apply] at hv
  have heL : (fun q => g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
      gbR q / 2 * τ q)) =
      fun q => -(g q * fderiv ℝ τ q (1,0)) +
        (1 / 2 : ℝ) * (gb q * g q * fderiv ℝ τ q (0,1)) +
        (1 / 2 : ℝ) * (gbR q * g q * τ q) := by
    funext q
    ring
  have hs1 := integral_add (hiu.neg.add (hir.const_mul (1 / 2 : ℝ)))
    (hi0.const_mul (1 / 2 : ℝ))
  have hs2 := integral_add hiu.neg (hir.const_mul (1 / 2 : ℝ))
  simp only [Pi.add_apply, Pi.neg_apply] at hs1 hs2
  rw [heL, hs1, hs2, integral_neg, integral_const_mul, integral_const_mul]
  simp_rw [mul_comm (g _) (fderiv ℝ τ _ (1,0)),
    mul_comm (gb _ * g _) (fderiv ℝ τ _ (0,1)), mul_comm (gbR _ * g _) (τ _),
    mul_comm (h _) (τ _)]
  linarith only [hv]

end CriticalCollapse.Mgp282
