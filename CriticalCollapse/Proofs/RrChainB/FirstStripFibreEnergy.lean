module

public import CriticalCollapse.Proofs.RrChainB.FirstStripEnergyChart

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory

/-- Graph node RR-64-B1 (B1-A1), RR-64-B §3.5. Each outgoing energy
slice uses only its own closed fibre inside the strip. The derivatives
are the restrictions of the two spacetime derivatives. -/
theorem rr64B1_fibreEnergy {H g ĝ : ℝ → ℝ} {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hH : ContinuousOn H (Icc a b)) (hSmall : ∀ V ∈ Icc a b, |H V| ≤ Real.log 2) :
    let χ := renormalizedV H b
    ContinuousOn g (Icc s t) → ContinuousOn ĝ (χ '' Icc s t) →
    (∀ V ∈ Icc s t, ĝ (χ V) = Real.exp (-H V)*g V) →
    (∫ y in χ s..χ t, (ĝ y)^2) = (∫ V in s..t, Real.exp (-H V)*(g V)^2) ∧
    (∫ y in χ s..χ t, (ĝ y)^2) ≤ 2*(∫ V in s..t, (g V)^2) := by
  intro χ hg hĝ hMatch
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hχ : ContinuousOn χ (Icc a b) :=
    fun V hV => (rrF1ChDef_hasDerivWithinAt hH hV).continuousWithinAt
  have hCV := intervalIntegral.integral_comp_mul_deriv''
    (f := χ) (f' := fun V => Real.exp (H V)) (g := fun y => (ĝ y)^2)
    (by rw [uIcc_of_le hst]; exact hχ.mono hSub)
    (by
      rw [min_eq_left hst,max_eq_right hst]
      intro V hV
      have hI : V ∈ Ioo a b := ⟨hs.1.trans_lt hV.1,hV.2.trans_le ht.2⟩
      exact ((rrF1ChDef_hasDerivWithinAt hH ⟨hI.1.le,hI.2.le⟩).hasDerivAt
        (Icc_mem_nhds hI.1 hI.2)).hasDerivWithinAt)
    (by rw [uIcc_of_le hst]; exact hH.rexp.mono hSub)
    (by rw [uIcc_of_le hst]; exact hĝ.pow 2)
  have hEq : (∫ y in χ s..χ t, (ĝ y)^2) =
      ∫ V in s..t, Real.exp (-H V)*(g V)^2 := by
    rw [← hCV]
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hst] at hV
    change (ĝ (χ V))^2*Real.exp (H V) = Real.exp (-H V)*(g V)^2
    rw [hMatch V hV]
    calc
      (Real.exp (-H V)*g V)^2*Real.exp (H V) =
          Real.exp (-H V)*(Real.exp (-H V)*Real.exp (H V))*(g V)^2 := by ring
      _ = _ := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  refine ⟨hEq,?_⟩
  rw [hEq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hst
    (((hH.neg.rexp.mono hSub).mul (hg.pow 2)).intervalIntegrable_of_Icc hst)
    (((hg.pow 2).const_mul (2:ℝ)).intervalIntegrable_of_Icc hst)
  intro V hV
  change Real.exp (-H V)*(g V)^2 ≤ 2*(g V)^2
  exact mul_le_mul_of_nonneg_right
    (rrF1ChDef_jacobianBounds (show |-H V| ≤ Real.log 2 by simpa only [abs_neg] using hSmall V (hSub hV))).2 (sq_nonneg _)

/-- Graph node RR-64-B1 (B1-A1), RR-64-B §3.5. Fubini on the
closed test past relates its product-measure energy to the outgoing
fibre energies. The endpoints stay on the matching curve. -/
theorem rr64B1_testPastIntegral {base : ℝ → ℝ} {l r t : ℝ} (hlr : l ≤ r)
    (hb : Measurable base) (hbt : ∀ u ∈ Icc l r, base u ≤ t)
    (f : ℝ × ℝ → ℝ) :
    let Q := {p : ℝ × ℝ | p.1 ∈ Icc l r ∧ p.2 ∈ Icc (base p.1) t}
    IntegrableOn f Q (volume.prod volume) →
    IntervalIntegrable (fun u => ∫ V in base u..t, f (u,V)) volume l r ∧
    (∫ p in Q, f p ∂(volume.prod volume)) = ∫ u in l..r, ∫ V in base u..t, f (u,V) := by
  intro Q hf
  have hQ : MeasurableSet Q :=
    (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le (hb.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hInd := (integrable_indicator_iff hQ).2 hf
  have hOuter := hInd.integral_prod_left
  have hEq (u : ℝ) :
      (∫ V, Q.indicator f (u,V)) =
      (Icc l r).indicator (fun u => ∫ V in Icc (base u) t, f (u,V)) u := by
    by_cases hu : u ∈ Icc l r
    · rw [indicator_of_mem hu]
      change l ≤ u ∧ u ≤ r at hu
      have hi : (fun V => Q.indicator f (u,V)) =
          (Icc (base u) t).indicator (fun V => f (u,V)) := by
        funext V
        simp [Q,Set.indicator,hu]
      rw [hi,integral_indicator measurableSet_Icc]
    · rw [indicator_of_notMem hu]
      change ¬ (l ≤ u ∧ u ≤ r) at hu
      simp [Q,Set.indicator,hu]
  have hIndEq : (fun u => ∫ V, Q.indicator f (u,V)) =
      (Icc l r).indicator (fun u => ∫ V in Icc (base u) t, f (u,V)) := funext hEq
  rw [hIndEq] at hOuter
  have hOuterI := (integrable_indicator_iff measurableSet_Icc).1 hOuter
  have hSlice (u : ℝ) (hu : u ∈ Icc l r) :
      (∫ V in base u..t, f (u,V)) = ∫ V in Icc (base u) t, f (u,V) := by
    rw [intervalIntegral.integral_of_le (hbt u hu),integral_Icc_eq_integral_Ioc]
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).2
    apply IntegrableOn.congr_fun _ (fun u hu => (hSlice u hu).symm) measurableSet_Icc
    exact hOuterI
  · rw [← integral_indicator hQ,integral_prod _ hInd,hIndEq,
      integral_indicator measurableSet_Icc,intervalIntegral.integral_of_le hlr,
      integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc (fun u hu => (hSlice u (Ioc_subset_Icc_self hu)).symm)

/-- Graph node RR-64-B1 (B1-A1), RR-64-B §3.5. The corrected
product-measure energy on the closed test past is bounded by twice
the original product-measure energy, using only actual fibres. -/
theorem rr64B1_fibreBulkTransfer {H base w : ℝ → ℝ} {g ĝ : ℝ × ℝ → ℝ}
    {a b l r t : ℝ} (hlr : l ≤ r) (ht : t ∈ Icc a b)
    (hab : a < b) (hb : Measurable base) (hH : ContinuousOn H (Icc a b))
    (hSmall : ∀ V ∈ Icc a b, |H V| ≤ Real.log 2) :
    let χ := renormalizedV H b
    let Q := {p : ℝ × ℝ | p.1 ∈ Icc l r ∧ p.2 ∈ Icc (base p.1) t}
    let Qhat := {p : ℝ × ℝ | p.1 ∈ Icc l r ∧ p.2 ∈ Icc (χ (base p.1)) (χ t)}
    Measurable (χ ∘ base) →
    (∀ u ∈ Icc l r, base u ∈ Icc a b ∧ base u ≤ t ∧ 0 ≤ w u) →
    (∀ u ∈ Icc l r,
      ContinuousOn (fun V => g (u,V)) (Icc (base u) t) ∧
      ContinuousOn (fun V => ĝ (u,V)) (χ '' Icc (base u) t) ∧
      ∀ V ∈ Icc (base u) t, ĝ (u,χ V) = Real.exp (-H V)*g (u,V)) →
    IntegrableOn (fun p => w p.1*(g p)^2) Q (volume.prod volume) →
    IntegrableOn (fun p => w p.1*(ĝ p)^2) Qhat (volume.prod volume) →
    (∫ p in Qhat, w p.1*(ĝ p)^2 ∂(volume.prod volume)) ≤
      2*(∫ p in Q, w p.1*(g p)^2 ∂(volume.prod volume)) := by
  intro χ Q Qhat hχbase hbt hF hi hiHat
  have hχmono : MonotoneOn χ (Icc a b) :=
    (rrF1ChDef_diffeomorphism hab 0 (contDiffOn_zero.2 hH)).strictMonoOn.monotoneOn
  obtain ⟨hI,hEq⟩ := rr64B1_testPastIntegral hlr hb
    (fun u hu => (hbt u hu).2.1) (fun p => w p.1*(g p)^2) hi
  obtain ⟨hIhat,hEqhat⟩ := rr64B1_testPastIntegral hlr hχbase
    (fun u hu => hχmono (hbt u hu).1 ht (hbt u hu).2.1)
    (fun p => w p.1*(ĝ p)^2) hiHat
  change (∫ p in Qhat, w p.1*(ĝ p)^2 ∂(volume.prod volume)) =
    ∫ u in l..r, ∫ V in χ (base u)..χ t, w u*(ĝ (u,V))^2 at hEqhat
  change (∫ p in Q, w p.1*(g p)^2 ∂(volume.prod volume)) =
    ∫ u in l..r, ∫ V in base u..t, w u*(g (u,V))^2 at hEq
  rw [hEqhat,hEq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hlr hIhat (hI.const_mul _)
  intro u hu
  obtain ⟨hbu,hut,hw⟩ := hbt u hu
  obtain ⟨hg,hĝ,hMatch⟩ := hF u hu
  have hE := (rr64B1_fibreEnergy hbu ht hut hH hSmall hg hĝ hMatch).2
  simp only [intervalIntegral.integral_const_mul]
  calc
    _ ≤ w u*(2*(∫ V in base u..t, (g (u,V))^2)) := mul_le_mul_of_nonneg_left hE hw
    _ = _ := by ring

end CriticalCollapse.RrChainB
