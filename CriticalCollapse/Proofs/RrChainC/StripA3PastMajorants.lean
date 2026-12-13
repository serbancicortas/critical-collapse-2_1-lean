module

public import CriticalCollapse.Proofs.RrChainC.StripScalarForcingRows
public import CriticalCollapse.Proofs.RrChainC.StripA3ScalarAssembly

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): a local integrand
is controlled using a nonnegative explicit majorant on the full strip.
Only the majorant is evaluated above the available upper endpoint. -/
theorem strip2B_pastRectangleMajorant {u uEnd W V : ℝ} {F H : ℝ × ℝ → ℝ}
    (hu : u ≤ uEnd) (hV : V ∈ Icc (-W) 0)
    (hF : ContinuousOn F (Icc u uEnd ×ˢ Icc (-W) V))
    (hH : ContinuousOn H (Icc u uEnd ×ˢ Icc (-W) 0))
    (hH0 : ∀ p ∈ Icc u uEnd ×ˢ Icc (-W) 0, 0 ≤ H p)
    (hbound : ∀ p ∈ Icc u uEnd ×ˢ Icc (-W) V, F p ≤ H p) :
    (∫ s in u..uEnd, ∫ t in -W..V, F (s,t)) ≤
      ∫ s in u..uEnd, ∫ t in -W..0, H (s,t) := by
  have hsub : Icc u uEnd ×ˢ Icc (-W) V ⊆ Icc u uEnd ×ˢ Icc (-W) 0 :=
    prod_mono Subset.rfl (Icc_subset_Icc_right hV.2)
  refine (strip2B_integralRectangle_le hu hV.1 hF (hH.mono hsub) hbound).trans ?_
  apply intervalIntegral.integral_mono_on (μ := volume) hu
    (strip2B_outerIntervalIntegrable hu hV.1 (hH.mono hsub)).1
    (strip2B_outerIntervalIntegrable hu (hV.1.trans hV.2) hH).1
  intro s hs
  have hmap : MapsTo (fun t => (s,t)) (Icc (-W) 0) (Icc u uEnd ×ˢ Icc (-W) 0) :=
    fun t ht => ⟨hs,ht⟩
  apply intervalIntegral.integral_mono_interval (μ := volume) le_rfl hV.1 hV.2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hH0 _ (hmap (Ioc_subset_Icc_self ht))
  · exact (hH.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
      |>.intervalIntegrable_of_Icc (hV.1.trans hV.2)

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e3)): the error-error
product bound stops at the current upper endpoint; both energy inputs
and all unknown fields are confined to that same closed rectangle. -/
theorem strip2B_errorPastProductUniform {T U W V a rho K M1 M2 d1 d2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hV : V ∈ Icc (-W) 0)
    (ha : a ≤ 1) (hrho : 0 ≤ rho) (hK : 0 ≤ K)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hA : ∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1) :
    (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+1-a)/2) := by
  have hU : 0 < U := hT.trans_le hTU
  have hh := strip2B_errorProduct (neg_le_neg hTU) (neg_neg_of_pos hT) hV.1 ha hf hg hA hD
  simp only [abs_neg,abs_of_pos hU] at hh
  have hlen : 0 ≤ V-(-W) := sub_nonneg.mpr hV.1
  have hlenW : V-(-W) ≤ W := by linarith only [hV.2]
  have hwidthU : V-(-W) ≤ K*U^rho := hlenW.trans (hwidth.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hrho) hK))
  have hb := strip2B_mixedWidthPowers (T := U) (s := 1-a) (d1 := d1) (d2 := d2)
    hU le_rfl hlen hK hM1 hM2 (by linarith only [hrho,ha]) hwidthU
  have he : (d1+d2+rho+(1-a))/2 = (d1+d2+rho+1-a)/2 := by ring
  rw [he] at hb
  exact hh.trans hb

end CriticalCollapse.RrChainC
