module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory

/-- Graph node RR-64-B1 (B1-A1), RR-64-B §3.5. The energy of a
closed outgoing slice in the corrected chart pulls back exactly
with the inverse Jacobian and hence changes by at most a factor two.
Both derivative domains are the full closed chart intervals. -/
theorem rr64B1_outgoingEnergyChart {H f g : ℝ → ℝ} {a b s t : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hSmall : ∀ V ∈ Icc a b, |H V| ≤ Real.log 2) :
    let χ := renormalizedV H b
    let J := Icc a b
    let K := Icc (χ a) b
    ContDiffOn ℝ 1 f J → ContDiffOn ℝ 1 g K →
    (∀ V ∈ J, g (χ V) = f V) →
    (∫ y in χ s..χ t, (derivWithin g K y)^2) =
      (∫ V in s..t, Real.exp (-H V)*(derivWithin f J V)^2) ∧
    (1/2:ℝ)*(∫ V in s..t, (derivWithin f J V)^2) ≤
      (∫ y in χ s..χ t, (derivWithin g K y)^2) ∧
    (∫ y in χ s..χ t, (derivWithin g K y)^2) ≤ 2*(∫ V in s..t, (derivWithin f J V)^2) := by
  intro χ J K hf hg hMatch
  have hχ := rrF1ChDef_diffeomorphism hab 1 hH
  have hSub : Icc s t ⊆ J := Icc_subset_Icc hs.1 ht.2
  have hJ := uniqueDiffOn_Icc hab
  have hKDiff : UniqueDiffOn ℝ K := by
    have hχab := hχ.strictMonoOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
    rw [rrF1ChDef_normalization] at hχab
    exact uniqueDiffOn_Icc hχab
  have hf' : ContinuousOn (derivWithin f J) J :=
    hf.continuousOn_derivWithin hJ (by norm_num)
  have hg' : ContinuousOn (fun y => (derivWithin g K y)^2) (χ '' uIcc s t) :=
    ((hg.continuousOn_derivWithin hKDiff (by norm_num)).pow 2).mono (by
      rintro _ ⟨V,hV,rfl⟩
      rw [uIcc_of_le hst] at hV
      exact hχ.mapsTo (hSub hV))
  have hCV := intervalIntegral.integral_comp_mul_deriv''
    (f := χ) (f' := fun V => Real.exp (H V)) (g := fun y => (derivWithin g K y)^2)
    (by rw [uIcc_of_le hst]; exact hχ.contDiffOn.continuousOn.mono hSub)
    (by
      rw [min_eq_left hst,max_eq_right hst]
      intro V hV
      have hI : V ∈ Ioo a b := ⟨hs.1.trans_lt hV.1,hV.2.trans_le ht.2⟩
      exact ((rrF1ChDef_hasDerivWithinAt hH.continuousOn ⟨hI.1.le,hI.2.le⟩).hasDerivAt
        (Icc_mem_nhds hI.1 hI.2)).hasDerivWithinAt)
    (by rw [uIcc_of_le hst]; exact hH.continuousOn.rexp.mono hSub) hg'
  have hEq : (∫ y in χ s..χ t, (derivWithin g K y)^2) =
      ∫ V in s..t, Real.exp (-H V)*(derivWithin f J V)^2 := by
    rw [← hCV]
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hst] at hV
    have hVJ := hSub hV
    have hD := rrF1ChDef_pullbackFirst hab hH.continuousOn hVJ hχ.mapsTo
      (hg.differentiableOn (by norm_num) _ (hχ.mapsTo hVJ)) hMatch
    change (derivWithin g K (χ V))^2*Real.exp (H V) = _
    rw [hD,hatDerivative,mul_pow]
    rw [show (Real.exp (-H V))^2 * (derivWithin f J V)^2 * Real.exp (H V) =
      (Real.exp (-H V)*Real.exp (H V))*Real.exp (-H V)*(derivWithin f J V)^2 by ring]
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hWeight : ContinuousOn (fun V => Real.exp (-H V)*(derivWithin f J V)^2) (Icc s t) :=
    (hH.continuousOn.neg.rexp.mul (hf'.pow 2)).mono hSub
  have hScale (k : ℝ) : IntervalIntegrable (fun V => k*(derivWithin f J V)^2) volume s t :=
    ((hf'.pow 2).const_mul k).mono hSub |>.intervalIntegrable_of_Icc hst
  rw [hEq]
  refine ⟨rfl,?_,?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hst (hScale _) (hWeight.intervalIntegrable_of_Icc hst)
    intro V hV
    exact mul_le_mul_of_nonneg_right
      (rrF1ChDef_jacobianBounds (by simpa only [abs_neg] using hSmall V (hSub hV))).1 (sq_nonneg _)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hst (hWeight.intervalIntegrable_of_Icc hst) (hScale _)
    intro V hV
    exact mul_le_mul_of_nonneg_right
      (rrF1ChDef_jacobianBounds (by simpa only [abs_neg] using hSmall V (hSub hV))).2 (sq_nonneg _)

/-- Graph node RR-64-B1 (B1-A1), RR-64-B §3.5. The outgoing-energy
Jacobian estimate also applies to the weighted spacetime energy on
the same closed test past, in its iterated-integral form. -/
theorem rr64B1_bulkEnergyChart {H base w : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {a b l r t : ℝ} (hab : a < b) (hlr : l ≤ r) (ht : t ∈ Icc a b)
    (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hSmall : ∀ V ∈ Icc a b, |H V| ≤ Real.log 2)
    (hw : ∀ u ∈ Icc l r, 0 ≤ w u) :
    let χ := renormalizedV H b
    let J := Icc a b
    let K := Icc (χ a) b
    let E := fun u => ∫ V in base u..t, (derivWithin (f u) J V)^2
    let Ehat := fun u => ∫ V in χ (base u)..χ t, (derivWithin (g u) K V)^2
    (∀ u ∈ Icc l r, base u ∈ J ∧ base u ≤ t ∧
      ContDiffOn ℝ 1 (f u) J ∧ ContDiffOn ℝ 1 (g u) K ∧
      ∀ V ∈ J, g u (χ V) = f u V) →
    IntervalIntegrable (fun u => w u*E u) volume l r →
    IntervalIntegrable (fun u => w u*Ehat u) volume l r →
    (1/2:ℝ)*(∫ u in l..r, w u*E u) ≤ (∫ u in l..r, w u*Ehat u) ∧
    (∫ u in l..r, w u*Ehat u) ≤ 2*(∫ u in l..r, w u*E u) := by
  intro χ J K E Ehat hF hI hIhat
  have hPoint u (hu : u ∈ Icc l r) : (1/2:ℝ)*E u ≤ Ehat u ∧ Ehat u ≤ 2*E u := by
    obtain ⟨hb,hle,hf,hg,hData⟩ := hF u hu
    exact (rr64B1_outgoingEnergyChart hab hb ht hle hH hSmall hf hg hData).2
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr (hI.const_mul _) hIhat
    intro u hu
    have H := mul_le_mul_of_nonneg_left (hPoint u hu).1 (hw u hu)
    simpa only [mul_left_comm] using H
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr hIhat (hI.const_mul _)
    intro u hu
    have H := mul_le_mul_of_nonneg_left (hPoint u hu).2 (hw u hu)
    simpa only [mul_left_comm] using H

end CriticalCollapse.RrChainB
