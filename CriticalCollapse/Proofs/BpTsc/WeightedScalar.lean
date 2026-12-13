module

public import CriticalCollapse.Proofs.BpTsc.StepC

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter Model2
open scoped Topology

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.5
(BRANCH-POSITIVE L.436-440): the integral of ∂ᵥr/r² is the reciprocal-radius difference. -/
theorem bpTsc_inverseRadius_integral {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {u v₁ v₂ : ℝ} (h12 : v₁ < v₂)
    (hmem : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D)
    (hr : ∀ v ∈ Icc v₁ v₂, 0 < r (u,v)) :
    ∫ v in v₁..v₂, partialV D r (u,v) / r (u,v)^2 = 1/r (u,v₁)-1/r (u,v₂) := by
  have hs := solution_two hdev
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hc : ContinuousOn (fun v : ℝ => (u,v)) (Icc v₁ v₂) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hrc := hr1.continuousOn.comp hc hmem
  have hprim : ContinuousOn (fun v : ℝ => -(r (u,v))⁻¹) (Icc v₁ v₂) :=
    (hrc.inv₀ (fun v hv => (hr v hv).ne')).neg
  have hdc : ContinuousOn (fun v : ℝ => partialV D r (u,v) / r (u,v)^2) (Icc v₁ v₂) :=
    ((dvRadius_regular hdev).continuousOn.comp hc hmem).div (hrc.pow 2)
    (fun v hv => pow_ne_zero 2 (hr v hv).ne')
  have hi : ∫ v in v₁..v₂, partialV D r (u,v) / r (u,v)^2 =
      -(r (u,v₂))⁻¹-(-(r (u,v₁))⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun v : ℝ => -(r (u,v))⁻¹)
      (by rw [uIcc_of_le h12.le]; exact hprim) (fun v hv => ?_)
      (by simpa [uIcc_of_le h12.le] using hdc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h12.le)
    have hv' : v ∈ Ioo v₁ v₂ := by simpa [min_eq_left h12.le,max_eq_right h12.le] using hv
    have hd := traceV_derivative (hr1.differentiableOn one_ne_zero _ (hmem v ⟨hv'.1.le,hv'.2.le⟩)) hmem
    have hinv := (hd.inv (hr v ⟨hv'.1.le,hv'.2.le⟩).ne').neg
    convert (hinv.hasDerivAt (Icc_mem_nhds hv'.1 hv'.2)).hasDerivWithinAt using 1
    ring
  simp only [one_div]
  linarith only [hi]

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.5
(BRANCH-POSITIVE L.437-440): the scalar-amplitude difference satisfies the
weighted Cauchy–Schwarz bound with the exact factor 1/16. -/
theorem bpTsc_stepC_zetaBound {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {u v₁ v₂ : ℝ} (hu1 : u < v₁) (h12 : v₁ < v₂)
    (hseg : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D ∧ 0 < partialV D r (u,v)) :
    zeta D r φ u v₁ v₂ ^ 2 ≤
      massDifference Λ D Ω2 r v₁ v₂ u * renormLapse D Ω2 r (u,v₂) *
        |partialU D r (u,v₂)| * (1/r (u,v₁)-1/r (u,v₂)) / 16 := by
  have hs := solution_two hdev
  have hmem : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D := fun v hv => (hseg v hv).1
  have hmem' : ∀ v ∈ uIcc v₁ v₂, (u,v) ∈ D := by simpa [uIcc_of_le h12.le] using hmem
  have hr : ∀ v ∈ Icc v₁ v₂, 0 < r (u,v) := by
    intro v hv
    have hz := hdev.2.2.2.2.2.2.1 _ (hmem v hv)
    apply lt_of_le_of_ne hz.1
    intro heq
    have he := hz.2.mp heq.symm
    change u = v at he
    linarith [hv.1]
  have hdu : ∀ v ∈ Icc v₁ v₂, partialU D r (u,v) < 0 :=
    fun v hv => BpMon4.gt08_duRadiusNegative hdev hΛ (hmem v hv)
  have hΩ : ∀ v ∈ Icc v₁ v₂, 0 < Ω2 (u,v) := fun v hv => hs.2.2.2.2.2.1 _ (hmem v hv)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hru1 : ContDiffOn ℝ 1 (partialU D r) D := DoubleNull.contDiffOn_partialU hr2 hs.2.1
  have hφu1 : ContDiffOn ℝ 1 (partialU D φ) D :=
    DoubleNull.contDiffOn_partialU hs.2.2.2.2.1 hs.2.1
  have hφv0 : ContDiffOn ℝ 0 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (by simpa using hφ1) hs.2.1
  have hc : ContinuousOn (fun v : ℝ => (u,v)) (Icc v₁ v₂) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hrc := hr1.continuousOn.comp hc hmem
  have hduc := hru1.continuousOn.comp hc hmem
  have hΩc := hs.2.2.1.continuousOn.comp hc hmem
  have hφvc := hφv0.continuousOn.comp hc hmem
  let f : ℝ → ℝ := fun v => -(partialU D r (u,v)*partialV D φ (u,v)) / (2*Real.sqrt (r (u,v)))
  let w : ℝ → ℝ := fun v => -16*r (u,v)^2 / (Ω2 (u,v)*partialU D r (u,v))
  have hfc : ContinuousOn f (Icc v₁ v₂) :=
    (hduc.mul hφvc).neg.div (continuousOn_const.mul hrc.sqrt)
      (fun v hv => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hr v hv)).ne')
  have hwc : ContinuousOn w (Icc v₁ v₂) :=
    (continuousOn_const.mul (hrc.pow 2)).div (hΩc.mul hduc)
      (fun v hv => mul_ne_zero (hΩ v hv).ne' (hdu v hv).ne)
  have hwpos : ∀ v ∈ Icc v₁ v₂, 0 < w v := by
    intro v hv
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (hr v hv)))
      (mul_neg_of_pos_of_neg (hΩ v hv) (hdu v hv))
  have hamc : ContinuousOn (fun v => amplitude D r φ (u,v)) (Icc v₁ v₂) :=
    hrc.sqrt.mul (hφu1.continuousOn.comp hc hmem)
  have hamp : ∀ v ∈ Icc v₁ v₂, partialV D (amplitude D r φ) (u,v) = f v := by
    intro v hv
    exact (BPIds2.bpIds_dvSqrtDuPhi_offCentre hs (hmem v hv)
      (DoubleNull.mem_closure_interior_of_isDevelopment hdev (hmem v hv)) (hr v hv) (hseg v hv).2.ne').1
  have hamdiff : ∀ v ∈ Icc v₁ v₂, DifferentiableWithinAt ℝ (amplitude D r φ) D (u,v) := by
    intro v hv
    exact ((hr1.differentiableOn one_ne_zero _ (hmem v hv)).sqrt (hr v hv).ne').mul
      (hφu1.differentiableOn one_ne_zero _ (hmem v hv))
  have hamdc : ContinuousOn (fun v => partialV D (amplitude D r φ) (u,v)) (Icc v₁ v₂) :=
    hfc.congr (fun v hv => hamp v hv)
  have hfint : ∫ v in v₁..v₂, f v = zeta D r φ u v₁ v₂ := by
    calc
      _ = ∫ v in v₁..v₂, partialV D (amplitude D r φ) (u,v) := by
        apply intervalIntegral.integral_congr
        intro v hv
        exact (hamp v (by simpa [uIcc_of_le h12.le] using hv)).symm
      _ = _ := outgoing_ftc h12 hmem hamdiff hamc hamdc
  have hfactor : ∀ v ∈ Icc v₁ v₂, w v * f v^2 = partialV D (hawkingMass Λ D Ω2 r) (u,v) := by
    intro v hv
    rw [(Ident.w2_massPropagation hs (hmem v hv)
      (DoubleNull.mem_closure_interior_of_isDevelopment hdev (hmem v hv))).1]
    dsimp [w,f]
    have hsq := Real.sq_sqrt (hr v hv).le
    have hsn := (Real.sqrt_pos.mpr (hr v hv)).ne'
    field_simp
    rw [hsq]
    ring
  have hwfint : ∫ v in v₁..v₂, w v*f v^2 = massDifference Λ D Ω2 r v₁ v₂ u := by
    calc
      _ = ∫ v in v₁..v₂, partialV D (hawkingMass Λ D Ω2 r) (u,v) := by
        apply intervalIntegral.integral_congr
        intro v hv
        exact hfactor v (by simpa [uIcc_of_le h12.le] using hv)
      _ = _ := Energy2.integral_partialV_segment hs.2.1 (mass_regular hdev) hmem'
  let C := renormLapse D Ω2 r (u,v₂) * (-partialU D r (u,v₂)) / 16
  have hwinv : ∀ v ∈ Icc v₁ v₂, (w v)⁻¹ =
      renormLapse D Ω2 r (u,v) * (-partialU D r (u,v))*partialV D r (u,v)/(16*r (u,v)^2) := by
    intro v hv
    dsimp [w,renormLapse]
    field_simp [(hseg v hv).2.ne']
  have hprod : ∀ v ∈ Icc v₁ v₂,
      renormLapse D Ω2 r (u,v)*(-partialU D r (u,v)) ≤
      renormLapse D Ω2 r (u,v₂)*(-partialU D r (u,v₂)) := by
    intro v hv
    have hgam : renormLapse D Ω2 r (u,v) ≤ renormLapse D Ω2 r (u,v₂) := by
      by_cases hlt : v < v₂
      · exact BpMon4.bpMon_gammaMonotoneOnSegment hdev hlt (fun t ht => hseg t ⟨hv.1.trans ht.1,ht.2⟩)
      · have he : v = v₂ := le_antisymm hv.2 (not_lt.mp hlt)
        rw [he]
    have hru : partialU D r (u,v₂) ≤ partialU D r (u,v) := by
      apply outgoing_le hs.2.1 hru1 hv.2 (fun t ht => hmem t ⟨hv.1.trans ht.1,ht.2⟩)
      intro t ht
      have hp := hmem t ⟨hv.1.trans ht.1,ht.2⟩
      rw [← DoubleNull.partialU_partialV_comm hr2 hs.2.1 hp
        (DoubleNull.mem_closure_interior_of_isDevelopment hdev hp)]
      exact (BpMon4.gt08_radiusMixedEquation hdev hΛ hp).2.1
    exact mul_le_mul hgam (neg_le_neg hru) (neg_nonneg.mpr (hdu v hv).le)
      (gamma_pos hdev (hmem v₂ ⟨h12.le,le_rfl⟩) (hseg v₂ ⟨h12.le,le_rfl⟩).2).le
  have hpoint : ∀ v ∈ Icc v₁ v₂, (w v)⁻¹ ≤ C * (partialV D r (u,v)/r (u,v)^2) := by
    intro v hv
    rw [hwinv v hv]
    calc
      _ = (renormLapse D Ω2 r (u,v)*(-partialU D r (u,v))) *
          (partialV D r (u,v)/(16*r (u,v)^2)) := by ring
      _ ≤ (renormLapse D Ω2 r (u,v₂)*(-partialU D r (u,v₂))) *
          (partialV D r (u,v)/(16*r (u,v)^2)) :=
        mul_le_mul_of_nonneg_right (hprod v hv) (div_nonneg (hseg v hv).2.le (by positivity))
      _ = _ := by dsimp [C]; ring
  have hrvrc := ((dvRadius_regular hdev).continuousOn.comp hc hmem).div (hrc.pow 2)
    (fun v hv => pow_ne_zero 2 (hr v hv).ne')
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h12.le
    ((hwc.inv₀ (fun v hv => (hwpos v hv).ne')).intervalIntegrable_of_Icc h12.le)
    ((continuousOn_const.mul hrvrc).intervalIntegrable_of_Icc h12.le) hpoint
  change (∫ v in v₁..v₂, (w v)⁻¹) ≤
    ∫ v in v₁..v₂, C * (partialV D r (u,v)/r (u,v)^2) at hi
  rw [intervalIntegral.integral_const_mul,bpTsc_inverseRadius_integral hdev h12 hmem hr] at hi
  have hCS := Gt18p.interval_weighted_integral_sq_le h12.le hwc hfc hwpos
  rw [hfint,hwfint] at hCS
  have hdm : 0 ≤ massDifference Λ D Ω2 r v₁ v₂ u := by
    exact sub_nonneg.mpr (BpMon4.bpMon_massMonotoneOnSegment hdev hΛ h12.le hmem')
  have hfinal := hCS.trans (mul_le_mul_of_nonneg_right hi hdm)
  rw [abs_of_neg (hdu v₂ ⟨h12.le,le_rfl⟩)]
  convert hfinal using 1
  dsimp [C]
  ring

end CriticalCollapse.BpTsc
