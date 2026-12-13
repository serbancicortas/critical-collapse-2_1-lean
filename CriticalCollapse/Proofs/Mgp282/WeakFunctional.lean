module

public import CriticalCollapse.Proofs.Mgp282.C1Density

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): a continuous coefficient
on the source domain is integrable against each continuous compact test. -/
lemma compact_test_mul_integrable {U : Set (ℝ × ℝ)} {A τ : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A U) (hτ : Continuous τ) (hs : HasCompactSupport τ)
    (ht : tsupport τ ⊆ U) : Integrable (fun q => A q * τ q) := by
  have hsup : Function.support (fun q => A q * τ q) ⊆ tsupport τ := by
    intro q hq
    apply subset_tsupport τ
    intro hz
    exact hq (by simp [hz])
  apply (integrableOn_iff_integrable_of_support_subset hsup).mp
  exact ((hA.mono ht).mul hτ.continuousOn).integrableOn_compact hs.isCompact

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L630–631): writing the adjoint
functional as three integrals makes its first-order continuity explicit. -/
lemma transport_functional_expand {U : Set (ℝ × ℝ)} {g h gb gbR τ : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g U) (hh : ContinuousOn h U) (hb : ContinuousOn gb U)
    (hbr : ContinuousOn gbR U) (hτ : ContDiff ℝ 1 τ) (hs : HasCompactSupport τ)
    (ht : tsupport τ ⊆ U) :
    (∫ q, g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) + gbR q / 2 * τ q)) -
      (∫ q, h q * τ q) =
    (∫ q, (g q * gbR q / 2 - h q) * τ q) +
      (∫ q, (-g q) * fderiv ℝ τ q (1,0)) +
      (∫ q, (g q * gb q / 2) * fderiv ℝ τ q (0,1)) := by
  have hc : ∀ v : ℝ × ℝ, Continuous (fun q => fderiv ℝ τ q v) := fun v =>
    (hτ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsc : ∀ v : ℝ × ℝ, HasCompactSupport (fun q => fderiv ℝ τ q v) := fun v =>
    hs.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ v)
  have htc : ∀ v : ℝ × ℝ, tsupport (fun q => fderiv ℝ τ q v) ⊆ U :=
    fun v => (tsupport_fderiv_apply_subset ℝ v).trans ht
  have hiu := compact_test_mul_integrable hg.neg (hc (1,0)) (hsc (1,0)) (htc (1,0))
  have hir := compact_test_mul_integrable ((hg.mul hb).div_const 2) (hc (0,1)) (hsc (0,1)) (htc (0,1))
  have hi0 := compact_test_mul_integrable ((hg.mul hbr).div_const 2) hτ.continuous hs ht
  have hih := compact_test_mul_integrable hh hτ.continuous hs ht
  have he : (fun q => g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
      gbR q / 2 * τ q)) = fun q => (-g q) * fderiv ℝ τ q (1,0) +
        (g q * gb q / 2) * fderiv ℝ τ q (0,1) + (g q * gbR q / 2) * τ q := by
    funext q
    ring
  have hs1 := integral_add (hiu.add hir) hi0
  have hs2 := integral_add hiu hir
  have hs3 := integral_sub hi0 hih
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply] at hs1 hs2 hs3
  have he0 : (fun q => (g q * gbR q / 2 - h q) * τ q) =
      fun q => (g q * gbR q / 2) * τ q - h q * τ q := by funext q; ring
  rw [he, hs1, hs2, he0, hs3]
  ring

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): the precise source
formal-adjoint identity extends to every C¹ compactly supported test. -/
lemma transport_weak_c1 {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g h gb gbR : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hb : ContinuousOn gb U) (hbr : ContinuousOn gbR U)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U →
      (∫ q, g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) + gbR q / 2 * τ q)) =
        ∫ q, h q * τ q)
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ) (ht : tsupport θ ⊆ U) :
    (∫ q, g q * (-fderiv ℝ θ q (1,0) + gb q / 2 * fderiv ℝ θ q (0,1) + gbR q / 2 * θ q)) =
      ∫ q, h q * θ q := by
  have he := c1_test_extension hU (((hg.mul hbr).div_const 2).sub hh) hg.neg
    ((hg.mul hb).div_const 2) (fun τ hτ hs ht => by
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
      rw [← transport_functional_expand hg hh hb hbr (hτ.of_le (by simp)) hs ht]
      exact sub_eq_zero.mpr (hw τ hτ hs ht)) hθ hs ht
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] at he
  rw [← transport_functional_expand hg hh hb hbr hθ hs ht] at he
  exact sub_eq_zero.mp he

end CriticalCollapse.Mgp282
