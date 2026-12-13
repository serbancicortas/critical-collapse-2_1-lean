module

public import CriticalCollapse.Proofs.RrChainC.StripDMChartDensityCounterexample

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set EpsChainB DoubleNull MeasureTheory
open scoped ContDiff Topology

/-- Graph node GT-CONT-DM6. The literal
nonnegative-density conditions allow noninjectivity on the interpolation
interval, for every negative cutoff and every positive chart power. -/
theorem gtContDm6_nonnegativeDensityObstruction {p vc : ℝ} (hp : 0 < p) (hvc : vc < 0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio 0) ∧
      (∀ v < 0, 0 ≤ g v) ∧ (∀ v ≤ vc, g v = 1) ∧
      (∀ v, vc/2 ≤ v → v < 0 → g v = p*(-v)^(p-1)) ∧
      ¬ InjOn (fun v => vc + ∫ t in vc..v, g t) (Icc vc (vc/2)) :=
  RrChainC.strip2B_nonnegativeChartDensityCounterexample hp hvc

/-- Graph node GT-CONT-DM6. For every admissible
strictly positive density, the literal integral and its affine extension
give one smooth increasing chart, with the stated outgoing Jacobians. -/
theorem gtContDm6_positiveChart {p vc : ℝ} (hp : 0 < p) (hvc : vc < 0)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Iio 0))
    (hgp : ∀ v < 0, 0 < g v) (hglo : ∀ v ≤ vc, g v = 1)
    (hghi : ∀ v, vc/2 ≤ v → v < 0 → g v = p*(-v)^(p-1)) :
    let h := fun v => vc + ∫ t in vc..v, g t
    let κ := h (vc/2)-negativePowerChart p (vc/2)
    let χ := fun V => if V < 0 then h (negativePowerChart p⁻¹ V) else V+κ
    (∀ v ≤ vc, h v = v) ∧
    (∀ V, negativePowerChart p (vc/2) ≤ V → χ V = V+κ) ∧
    (∀ v < 0, χ (negativePowerChart p v) = h v) ∧
    ContDiff ℝ ∞ χ ∧ StrictMono χ ∧ (∀ V, 0 < deriv χ V) ∧
    (∀ V ≥ negativePowerChart p (vc/2), deriv χ V = 1) ∧
    ∃ jMin > 0, ∃ jMax > 0, ∀ v ∈ Icc vc (vc/2), jMin ≤ deriv h v ∧ deriv h v ≤ jMax := by
  dsimp only
  let h := fun v => vc + ∫ t in vc..v, g t
  let κ := h (vc/2)-negativePowerChart p (vc/2)
  let χ := fun V => if V < 0 then h (negativePowerChart p⁻¹ V) else V+κ
  have hInt {u v : ℝ} (hu : u < 0) (hv : v < 0) : IntervalIntegrable g volume u v := by
    apply ContinuousOn.intervalIntegrable
    exact hg.continuousOn.mono (fun _ hx => hx.2.trans_lt (max_lt hu hv))
  have hd (v : ℝ) (hv : v < 0) : HasDerivAt h (g v) v := by
    apply HasDerivAt.const_add
    have hc := hg.continuousOn.continuousAt (Iio_mem_nhds hv)
    have hm : StronglyMeasurableAtFilter g (𝓝 v) := by
      exact hg.continuousOn.stronglyMeasurableAtFilter isOpen_Iio v hv
    exact intervalIntegral.integral_hasDerivAt_right (hInt hvc hv) hm hc
  have hReg : ContDiffOn ℝ ∞ h (Iio 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun v hv => (hd v hv).differentiableAt.differentiableWithinAt,
      hg.congr (fun v hv => (hd v hv).deriv)⟩
  have hlo (v : ℝ) (hv : v ≤ vc) : h v = v := by
    have hi : (∫ t in vc..v, g t) = ∫ _ : ℝ in vc..v, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hv] at ht
      exact hglo t ht.2
    simp [h,hi]
  have hMid : vc/2 < 0 := by linarith
  have hhi (v : ℝ) (hv : vc/2 ≤ v) (hv0 : v < 0) :
      h v = negativePowerChart p v + κ := by
    have hi : (∫ t in vc/2..v, g t) = negativePowerChart p v-negativePowerChart p (vc/2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hInt hMid hv0)
      intro t ht
      rw [uIcc_of_le hv] at ht
      rw [hghi t ht.1 (ht.2.trans_lt hv0)]
      exact negativePowerChart_hasDerivAt (ht.2.trans_lt hv0)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hvc hMid) (hInt hMid hv0)
    dsimp only [h,κ]
    linarith only [hi,hadd]
  have hVmid : negativePowerChart p (vc/2) < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hMid) p)
  have hAffine (V : ℝ) (hV : negativePowerChart p (vc/2) ≤ V) : χ V = V+κ := by
    by_cases hVneg : V < 0
    · rw [show χ V = h (negativePowerChart p⁻¹ V) by simp [χ,hVneg]]
      let inv := negativePowerChart p⁻¹
      have hi := negativePowerChart_diffeomorphism (inv_pos.mpr hp) 1
      have hinvMid : inv (negativePowerChart p (vc/2)) = vc/2 :=
        negativePowerChart_inverse hp.ne' hMid
      have hinvV : inv V < 0 := hi.mapsTo hVneg
      have hm := hi.strictMonoOn.monotoneOn hVmid hVneg hV
      change inv (negativePowerChart p (vc/2)) ≤ inv V at hm
      rw [hinvMid] at hm
      rw [hhi _ hm hinvV]
      simpa only [inv_inv] using congrArg (· + κ)
        (negativePowerChart_inverse (inv_ne_zero hp.ne') hVneg)
    · simp [χ,hVneg]
  have hSource (v : ℝ) (hv : v < 0) : χ (negativePowerChart p v) = h v := by
    have hVneg : negativePowerChart p v < 0 :=
      neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hv) _)
    simp [χ,hVneg,negativePowerChart_inverse hp.ne' hv]
  have hLoc (V : ℝ) : ContDiffAt ℝ ∞ χ V ∧ 0 < deriv χ V := by
    by_cases hV : V < 0
    · let inv := negativePowerChart p⁻¹
      have hinv : inv V < 0 := (negativePowerChart_diffeomorphism (inv_pos.mpr hp) 4).mapsTo hV
      have he : (h ∘ inv) =ᶠ[𝓝 V] χ :=
        Filter.mem_of_superset (Iio_mem_nhds hV) (fun w hw => by
          have hw0 : w < 0 := hw
          simp [χ,inv,hw0])
      have hc := hReg.contDiffAt (Iio_mem_nhds hinv)
      have hiOn : ContDiffOn ℝ ∞ inv (Iio 0) :=
        (contDiffOn_id.neg.rpow_const_of_ne
          (fun t ht => (neg_pos.mpr ht).ne')).neg
      have hi := hiOn.contDiffAt (Iio_mem_nhds hV)
      have hcomp := (hd (inv V) hinv).comp V (negativePowerChart_hasDerivAt (p := p⁻¹) hV)
      exact ⟨(hc.comp V hi).congr_of_eventuallyEq he.symm,
        (hcomp.congr_of_eventuallyEq he.symm).deriv ▸
          mul_pos (hgp _ hinv) (mul_pos (inv_pos.mpr hp) (Real.rpow_pos_of_pos (neg_pos.mpr hV) _))⟩
    · have hgt : negativePowerChart p (vc/2) < V := hVmid.trans_le (le_of_not_gt hV)
      have he : (fun x : ℝ => x+κ) =ᶠ[𝓝 V] χ :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) (fun w hw => (hAffine w (mem_Ioi.mp hw).le).symm)
      have hc : ContDiffAt ℝ ∞ (fun x : ℝ => x+κ) V := by fun_prop
      have hder := ((hasDerivAt_id V).add_const κ).congr_of_eventuallyEq he.symm
      exact ⟨hc.congr_of_eventuallyEq he.symm,hder.deriv ▸ zero_lt_one⟩

  have hC : ContDiff ℝ ∞ χ := contDiff_iff_contDiffAt.mpr (fun V => (hLoc V).1)
  have hpos : ∀ V, 0 < deriv χ V := fun V => (hLoc V).2
  have hStrict : StrictMono χ := strictMono_of_deriv_pos hpos
  have hRange : Icc vc (vc/2) ⊆ Iio (0 : ℝ) := fun _ hx => hx.2.trans_lt hMid
  have hNonempty : (Icc vc (vc/2)).Nonempty :=
    nonempty_Icc.mpr (by linarith)
  obtain ⟨lo,hlo',hmin⟩ := isCompact_Icc.exists_isMinOn hNonempty
    (hg.continuousOn.mono hRange)
  obtain ⟨hi,hhi',hmax⟩ := isCompact_Icc.exists_isMaxOn hNonempty
    (hg.continuousOn.mono hRange)
  refine ⟨hlo,hAffine,hSource,hC,hStrict,hpos,?_,g lo,hgp lo (hRange hlo'),
    g hi,hgp hi (hRange hhi'),?_⟩
  · intro V hV
    let S := Ici (negativePowerChart p (vc/2))
    have hU : UniqueDiffWithinAt ℝ S V := uniqueDiffOn_Ici _ V hV
    have he : EqOn χ (fun x : ℝ => x+κ) S := fun x hx => hAffine x hx
    rw [← (hC.differentiable (by simp) V).derivWithin hU,
      derivWithin_congr he (he hV)]
    exact ((hasDerivAt_id V).add_const κ).hasDerivWithinAt.derivWithin hU
  · intro v hv
    rw [(hd v (hRange hv)).deriv]
    exact ⟨hmin hv,hmax hv⟩

end CriticalCollapse.FrontierGT
