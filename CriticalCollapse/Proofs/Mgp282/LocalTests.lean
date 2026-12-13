module

public import CriticalCollapse.Proofs.Mgp282.DistributionCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Filter
open scoped Distributions Topology

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609–625): multiplication of
a compactly supported test by a coefficient smooth on its open domain
remains a test. No global regularity of the coefficient is assumed. -/
lemma test_mul_contDiff {V : TopologicalSpace.Opens (ℝ × ℝ)} {n : ℕ∞}
    (τ : TestFunction V ℝ n) {a : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ n a V) :
    ContDiff ℝ n (fun p => τ p * a p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport τ
  · exact τ.contDiff.contDiffAt.mul (ha.contDiffAt (V.isOpen.mem_nhds (τ.tsupport_subset hp)))
  · have he : (fun q => τ q * a q) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport τ).isOpen_compl.mem_nhds hp] with q hq
      have hz : τ q = 0 := image_eq_zero_of_notMem_tsupport hq
      rw [hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- MASS-GAP L609–625: a smooth test multiplied by a coefficient smooth
within its open test domain, with the same compact support bound. -/
noncomputable def testMul {V : TopologicalSpace.Opens (ℝ × ℝ)} {n : ℕ∞}
    (τ : TestFunction V ℝ n) {a : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ n a V) :
    TestFunction V ℝ n where
  toFun p := τ p * a p
  contDiff' := test_mul_contDiff τ ha
  hasCompactSupport' := τ.hasCompactSupport.mul_right
  tsupport_subset' := (tsupport_mul_subset_left).trans τ.tsupport_subset

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Distributions

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): moving a smooth
coefficient from a test function to a regular distribution is legitimate
with regularity only on the open domain. -/
lemma ofFun_testMul {V : TopologicalSpace.Opens (ℝ × ℝ)} {f a : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (τ : TestFunction V ℝ ⊤) :
    Distribution.ofFun V f volume ⊤ (testMul τ ha) =
      Distribution.ofFun V (fun p => a p * f p) volume ⊤ τ := by
  have hpI : LocallyIntegrableOn (fun p => a p * f p) V volume :=
    (ha.continuousOn.mul hf).locallyIntegrableOn V.isOpen.measurableSet
  rw [Distribution.ofFun_apply (hf.locallyIntegrableOn (μ := volume) V.isOpen.measurableSet),
    Distribution.ofFun_apply hpI]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by change (τ p * a p) * f p = τ p * (a p * f p); ring)

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): product rule on a
locally smooth weighted test, valid globally since its support lies in the domain. -/
lemma testMul_direction {V : TopologicalSpace.Opens (ℝ × ℝ)} {a : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V) (τ : TestFunction V ℝ ⊤) (v p : ℝ × ℝ) :
    (TestFunction.lineDerivCLM ℝ v (testMul τ ha) : TestFunction V ℝ ⊤) p =
      a p * (TestFunction.lineDerivCLM ℝ v τ : TestFunction V ℝ ⊤) p +
        fderiv ℝ a p v * τ p := by
  by_cases hp : p ∈ V
  · rw [test_direction_apply, test_direction_apply]
    change fderiv ℝ (fun q => τ q * a q) p v = _
    have hd : HasFDerivAt (fun q => τ q * a q)
        (τ p • fderiv ℝ a p + a p • fderiv ℝ τ p) p :=
      ((τ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).mul
        ((ha.contDiffAt (V.isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · rw [(TestFunction.lineDerivCLM ℝ v (testMul τ ha) : TestFunction V ℝ ⊤).zero_on_compl hp,
      (TestFunction.lineDerivCLM ℝ v τ : TestFunction V ℝ ⊤).zero_on_compl hp,
      τ.zero_on_compl hp]
    simp

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609–625): the weak
Leibniz rule tested against a coefficient smooth only on the domain.
The field f itself needs continuity, with no derivative premise. -/
lemma ofFun_weighted_derivative {V : TopologicalSpace.Opens (ℝ × ℝ)}
    {f a : ℝ × ℝ → ℝ} (v : ℝ × ℝ) (hf : ContinuousOn f V)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hda : ContinuousOn (fun p => fderiv ℝ a p v) V) (τ : TestFunction V ℝ ⊤) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v (Distribution.ofFun V f volume ⊤)
        (testMul τ ha) =
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v
        (Distribution.ofFun V (fun p => a p * f p) volume ⊤) τ -
      Distribution.ofFun V (fun p => fderiv ℝ a p v * f p) volume ⊤ τ := by
  have hfI := hf.locallyIntegrableOn (μ := volume) V.isOpen.measurableSet
  have haI : LocallyIntegrableOn (fun p => a p * f p) V volume :=
    (ha.continuousOn.mul hf).locallyIntegrableOn V.isOpen.measurableSet
  have hdI : LocallyIntegrableOn (fun p => fderiv ℝ a p v * f p) V volume :=
    (hda.mul hf).locallyIntegrableOn V.isOpen.measurableSet
  let Dτ : TestFunction V ℝ ⊤ := TestFunction.lineDerivCLM ℝ v τ
  have hi1 : Integrable (fun p => Dτ p * (a p * f p)) := by
    simpa only [smul_eq_mul] using Dτ.integrable_smul haI
  have hi2 : Integrable (fun p => τ p * (fderiv ℝ a p v * f p)) := by
    simpa only [smul_eq_mul] using τ.integrable_smul hdI
  rw [Distribution.lineDerivCLM_apply, Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply hfI, Distribution.ofFun_apply haI, Distribution.ofFun_apply hdI]
  simp only [smul_eq_mul]
  change -(∫ p, (TestFunction.lineDerivCLM ℝ v (testMul τ ha) : TestFunction V ℝ ⊤) p * f p) =
    -(∫ p, Dτ p * (a p * f p)) - ∫ p, τ p * (fderiv ℝ a p v * f p)
  have he : (fun p =>
      (TestFunction.lineDerivCLM ℝ v (testMul τ ha) : TestFunction V ℝ ⊤) p * f p) =
      fun p => Dτ p * (a p * f p) + τ p * (fderiv ℝ a p v * f p) := by
    funext p
    rw [testMul_direction ha τ v p]
    change (a p * Dτ p + fderiv ℝ a p v * τ p) * f p = _
    ring
  rw [he, integral_add hi1 hi2]
  ring

end CriticalCollapse.Mgp282
