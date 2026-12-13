module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set EpsChainB DoubleNull MeasureTheory
open scoped ContDiff Topology

/-- Graph node GT-CONT-DM6, chart construction:
choose the strictly positive density in the proof. It matches the
identity density below the transition and the physical V Jacobian
above it on the negative v half-line. -/
theorem strip2B_existsChartDensity {p vc : ℝ} (hp : 0 < p) (hvc : vc < 0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio 0) ∧
      (∀ v < 0, 0 < g v) ∧ (∀ v ≤ vc, g v = 1) ∧
      ∀ v, vc/2 ≤ v → v < 0 → g v = p*(-v)^(p-1) := by
  let s := fun v : ℝ => Real.smoothTransition ((v-vc)/(vc/2-vc))
  let d := fun v : ℝ => p*(-v)^(p-1)
  let g := fun v : ℝ => (1-s v) + s v*d v
  have hwidth : 0 < vc/2-vc := by linarith
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hd : ContDiffOn ℝ ∞ d (Iio 0) :=
    contDiffOn_const.mul
      (contDiffOn_id.neg.rpow_const_of_ne (fun v hv => (neg_pos.mpr hv).ne'))
  refine ⟨g,(contDiffOn_const.sub hs.contDiffOn).add (hs.contDiffOn.mul hd),?_,?_,?_⟩
  · intro v hv
    have h0 : 0 ≤ s v := Real.smoothTransition.nonneg _
    have h1 : s v ≤ 1 := Real.smoothTransition.le_one _
    have hdp : 0 < d v := mul_pos hp (Real.rpow_pos_of_pos (neg_pos.mpr hv) _)
    dsimp only [g]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1) (mul_pos h hdp)
  · intro v hv
    have hz : s v = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hwidth.le)
    simp [g,hz]
  · intro v hv _
    have ho : s v = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hwidth).mpr (by linarith))
    simp [g,d,ho]

/-- Graph node GT-CONT-DM6, chart construction:
the literal integral gives an increasing negative-v chart, and its
physical-V representative extends through zero by the prescribed
translation. The fixed data interval may include the interpolation
zone, and the inverse is C4 up to both endpoints. -/
theorem strip2B_sourceMixedChart {p vc VEnd V0 : ℝ}
    (hp : 0 < p) (hvc : vc < 0) (hEnd : VEnd < 0) (hV0 : 0 ≤ V0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio 0) ∧
      (∀ v < 0, 0 < g v) ∧ (∀ v ≤ vc, g v = 1) ∧
      (∀ v, vc/2 ≤ v → v < 0 → g v = p*(-v)^(p-1)) ∧
      let h := fun v => vc + ∫ t in vc..v, g t
      let κ := h (vc/2)-negativePowerChart p (vc/2)
      let χ := fun V => if V < 0 then h (negativePowerChart p⁻¹ V) else V+κ
      (∀ v ≤ vc, h v = v) ∧
      (∀ V, negativePowerChart p (vc/2) ≤ V → χ V = V+κ) ∧
      (∀ v < 0, χ (negativePowerChart p v) = h v) ∧
      IsIncrDiffeoOn 4 χ (Function.invFunOn χ (Icc VEnd V0))
        (Icc VEnd V0) (Icc (χ VEnd) (χ V0)) := by
  obtain ⟨g,hg,hgp,hglo,hghi⟩ := strip2B_existsChartDensity hp hvc
  refine ⟨g,hg,hgp,hglo,hghi,?_⟩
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
  have hLoc (V : ℝ) : ContDiffAt ℝ 4 χ V ∧ 0 < deriv χ V := by
    by_cases hV : V < 0
    · let inv := negativePowerChart p⁻¹
      have hinv : inv V < 0 := (negativePowerChart_diffeomorphism (inv_pos.mpr hp) 4).mapsTo hV
      have he : (h ∘ inv) =ᶠ[𝓝 V] χ :=
        Filter.mem_of_superset (Iio_mem_nhds hV) (fun w hw => by
          have hw0 : w < 0 := hw
          simp [χ,inv,hw0])
      have hc := (hReg.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ ∞)).contDiffAt (Iio_mem_nhds hinv)
      have hi := (negativePowerChart_contDiffOn p⁻¹ 4).contDiffAt (Iio_mem_nhds hV)
      have hcomp := (hd (inv V) hinv).comp V (negativePowerChart_hasDerivAt (p := p⁻¹) hV)
      exact ⟨(hc.comp V hi).congr_of_eventuallyEq he.symm,
        (hcomp.congr_of_eventuallyEq he.symm).deriv ▸
          mul_pos (hgp _ hinv) (mul_pos (inv_pos.mpr hp) (Real.rpow_pos_of_pos (neg_pos.mpr hV) _))⟩
    · have hgt : negativePowerChart p (vc/2) < V := hVmid.trans_le (le_of_not_gt hV)
      have he : (fun x : ℝ => x+κ) =ᶠ[𝓝 V] χ :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) (fun w hw => (hAffine w (mem_Ioi.mp hw).le).symm)
      have hc : ContDiffAt ℝ 4 (fun x : ℝ => x+κ) V := by fun_prop
      have hder := ((hasDerivAt_id V).add_const κ).congr_of_eventuallyEq he.symm
      exact ⟨hc.congr_of_eventuallyEq he.symm,hder.deriv ▸ zero_lt_one⟩
  have hC : ContDiff ℝ 4 χ := contDiff_iff_contDiffAt.mpr (fun V => (hLoc V).1)
  have hab := hEnd.trans_le hV0
  have hU := uniqueDiffOn_Icc hab
  have hc : ContDiffOn ℝ 4 χ (Icc VEnd V0) := hC.contDiffOn
  have hDiff := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc VEnd V0).Nontrivial from ⟨VEnd,left_mem_Icc.mpr hab.le,V0,right_mem_Icc.mpr hab.le,hab.ne⟩)
    hc (by decide : 1 ≤ 4) (fun V hV => by
      rw [DifferentiableAt.derivWithin (hC.differentiable (by norm_num) V) (hU V hV)]
      exact (hLoc V).2)
  have hImage := hc.continuousOn.image_Icc_of_monotoneOn hab.le hDiff.strictMonoOn.monotoneOn
  rw [hImage] at hDiff
  exact ⟨hlo,hAffine,hSource,hDiff⟩

end CriticalCollapse.RrChainC
