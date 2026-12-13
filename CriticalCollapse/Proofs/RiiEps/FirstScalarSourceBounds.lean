module

public import CriticalCollapse.Proofs.RiiEps.FirstScalarSourceTransport

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

private theorem scalar_source_coefficient {R v z U B d : ℝ}
    (hU : 0 < U) (hR : U/4 ≤ R) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hv : |v| ≤ B*d) :
    |v*z/(2*Real.sqrt R)| ≤ (2*B)*d*U^(-(1 : ℝ))*|Real.sqrt R*z| := by
  have hr : 0 < R := (by positivity : 0 < U/4).trans_le hR
  have hs := Real.sqrt_pos.mpr hr
  have he : v*z/(2*Real.sqrt R) = (v/(2*R))*(Real.sqrt R*z) := by
    calc
      _ = (v/(2*(Real.sqrt R*Real.sqrt R)))*(Real.sqrt R*z) := by
        field_simp [hs.ne']
      _ = _ := by rw [Real.mul_self_sqrt hr.le]
  rw [he,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*R)]
  have hi : 1/(2*R) ≤ 2/U := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*R) hU).mpr
    linarith
  have hh := mul_le_mul hv hi (by positivity : 0 ≤ 1/(2*R)) (mul_nonneg hB hd)
  have hh' : |v|/(2*R) ≤ (2*B)*d*U^(-(1 : ℝ)) := by
    convert hh using 1 <;> (try rw [Real.rpow_neg_one]) <;> ring
  exact mul_le_mul_of_nonneg_right hh' (abs_nonneg _)

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the actual frozen
solution and first-order geometric coefficient rows imply both coupled
scalar primitive inequalities in U=-u, t=-w. The source boundary terms
are retained. Continuity of the weighted derivatives is derived from the
solution; no scalar estimate or transport inequality is a premise. This
analytic helper leaves the complete graph-source adapters explicit. -/
theorem first_scalar_source_rows
    {T Umax W a n A B L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hTU : T < Umax) (hW : 0 < W)
    (hB : 0 ≤ B)
    (hsol : IsDoubleNullSolution 2 L (strip (-Umax) (-T) (-W)) Omega2 r phi)
    (hgeom : ∀ p ∈ strip (-Umax) (-T) (-W),
      |p.1|/4 ≤ r p ∧
      |partialV (strip (-Umax) (-T) (-W)) r p| ≤
        B*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
      |partialU (strip (-Umax) (-T) (-W)) r p| ≤ B)
    (hDT : ∀ t ∈ Icc 0 W,
      |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
        A*(T^(a+3/2)+t^(n-1)))
    (hN : ∀ U ∈ Icc T Umax,
      |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
        A*U^(-(1/2) : ℝ)) :
    let D := strip (-Umax) (-T) (-W)
    let X := fun p : ℝ × ℝ => Real.sqrt (r (-p.1,-p.2))*partialV D phi (-p.1,-p.2)
    let Y := fun p : ℝ × ℝ => Real.sqrt (r (-p.1,-p.2))*partialU D phi (-p.1,-p.2)
    ContinuousOn X (Icc T Umax ×ˢ Icc 0 W) ∧
    ContinuousOn Y (Icc T Umax ×ˢ Icc 0 W) ∧
    (∀ U ∈ Icc T Umax, ∀ t ∈ Icc 0 W,
      |X (U,t)| ≤ A*(T^(a+3/2)+t^(n-1))+
        (2*B)*(∫ s in T..U, (s^(a+2)+t^(2*n-1))*s^(-(1 : ℝ))*|Y (s,t)|)) ∧
    (∀ U ∈ Icc T Umax, ∀ t ∈ Icc 0 W,
      |Y (U,t)| ≤ A*U^(-(1/2) : ℝ)+
        (2*B)/U*(∫ v in t..W, |X (U,v)|)) := by
  intro D X Y
  let Q := Icc T Umax ×ˢ Icc 0 W
  have hmap : MapsTo (fun p : ℝ × ℝ => (-p.1,-p.2)) Q D := by
    intro p hp
    exact ⟨⟨neg_le_neg hp.1.2,neg_le_neg hp.1.1⟩,
      ⟨neg_le_neg hp.2.2,neg_nonpos.mpr hp.2.1⟩⟩
  have hflip : Continuous (fun p : ℝ × ℝ => (-p.1,-p.2)) :=
    continuous_fst.neg.prodMk continuous_snd.neg
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| := by
    exact abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hT)).ne
  have hr : ∀ p ∈ D, 0 < r p := fun p hp =>
    (div_pos (hU p hp) (by norm_num : (0 : ℝ) < 4)).trans_le (hgeom p hp).1
  have hroot : ContinuousOn (fun p => Real.sqrt (r p)) D := hsol.2.2.2.1.continuousOn.sqrt
  have hpc : ContinuousOn (partialV D phi) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hqc : ContinuousOn (partialU D phi) D :=
    (DoubleNull.contDiffOn_partialU (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hvc : ContinuousOn (partialV D r) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn
  have huc : ContinuousOn (partialU D r) D :=
    (DoubleNull.contDiffOn_partialU (n := 1) (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn
  have hX : ContinuousOn X Q := (hroot.mul hpc).comp hflip.continuousOn hmap
  have hY : ContinuousOn Y Q := (hroot.mul hqc).comp hflip.continuousOn hmap
  have hfx : ContinuousOn
      (fun p => partialV D r p*partialU D phi p/(2*Real.sqrt (r p))) D :=
    (hvc.mul hqc).div (continuousOn_const.mul hroot)
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hfy : ContinuousOn
      (fun p => partialU D r p*partialV D phi p/(2*Real.sqrt (r p))) D :=
    (huc.mul hpc).div (continuousOn_const.mul hroot)
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  refine ⟨hX,hY,?_,?_⟩
  · intro U hUI t ht
    have hU0 := hT.trans_le hUI.1
    have hnegU : -U ∈ Icc (-Umax) (-T) := ⟨neg_le_neg hUI.2,neg_le_neg hUI.1⟩
    have hnegt : -t ∈ Icc (-W) 0 := ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
    have hh := (first_scalar_source_representations (neg_lt_neg hTU)
      (neg_neg_of_pos hW) hsol hr hnegU hnegt).1
    have he : (∫ s in (-U)..(-T),
        partialV D r (s,-t)*partialU D phi (s,-t)/(2*Real.sqrt (r (s,-t)))) =
        ∫ s in T..U, partialV D r (-s,-t)*partialU D phi (-s,-t)/(2*Real.sqrt (r (-s,-t))) := by
      simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
        (fun s => partialV D r (s,-t)*partialU D phi (s,-t)/(2*Real.sqrt (r (s,-t))))
        (a := T) (b := U)).symm
    rw [he] at hh
    have hc := (hfx.comp hflip.continuousOn hmap).comp
      (continuous_id.prodMk continuous_const).continuousOn
        (fun s (hs : s ∈ Icc T U) => ⟨⟨hs.1,hs.2.trans hUI.2⟩,ht⟩)
    have hbound : ∀ s ∈ Icc T U,
        |partialV D r (-s,-t)*partialU D phi (-s,-t)/(2*Real.sqrt (r (-s,-t)))| ≤
          (2*B)*((s^(a+2)+t^(2*n-1))*s^(-(1 : ℝ))*|Y (s,t)|) := by
      intro s hs
      have hs0 := hT.trans_le hs.1
      have hp := hmap (show (s,t) ∈ Q from ⟨⟨hs.1,hs.2.trans hUI.2⟩,ht⟩)
      have hg := hgeom (-s,-t) hp
      simp only [abs_neg,abs_of_pos hs0,abs_of_nonneg ht.1] at hg
      have hb := scalar_source_coefficient (z := partialU D phi (-s,-t)) hs0 hg.1 hB
        (add_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg ht.1 _)) hg.2.1
      convert hb using 1 <;> dsimp [Y] <;> ring
    have hweight : ContinuousOn
        (fun s : ℝ => (2*B)*((s^(a+2)+t^(2*n-1))*s^(-(1 : ℝ))*|Y (s,t)|)) (Icc T U) := by
      have hpow (p : ℝ) : ContinuousOn (fun s : ℝ => s^p) (Icc T U) :=
        continuousOn_id.rpow_const (fun s hs => Or.inl (hT.trans_le hs.1).ne')
      exact continuousOn_const.mul ((((hpow _).add continuousOn_const).mul (hpow _)).mul
        (hY.abs.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨hs.1,hs.2.trans hUI.2⟩,ht⟩)))
    have hi := intervalIntegral.integral_mono_on (μ := volume) hUI.1
      (hc.abs.intervalIntegrable_of_Icc hUI.1) (hweight.intervalIntegrable_of_Icc hUI.1) hbound
    rw [intervalIntegral.integral_const_mul] at hi
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun s =>
      partialV D r (-s,-t)*partialU D phi (-s,-t)/(2*Real.sqrt (r (-s,-t)))) hUI.1
    have hout := abs_add_le
      (Real.sqrt (r (-T,-t))*partialV D phi (-T,-t))
      (∫ s in T..U, partialV D r (-s,-t)*partialU D phi (-s,-t)/(2*Real.sqrt (r (-s,-t))))
    rw [← hh] at hout
    exact hout.trans (add_le_add (hDT t ht) (habs.trans hi))
  · intro U hUI t ht
    have hU0 := hT.trans_le hUI.1
    have hnegU : -U ∈ Icc (-Umax) (-T) := ⟨neg_le_neg hUI.2,neg_le_neg hUI.1⟩
    have hnegt : -t ∈ Icc (-W) 0 := ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
    have hh := (first_scalar_source_representations (neg_lt_neg hTU)
      (neg_neg_of_pos hW) hsol hr hnegU hnegt).2
    have he : (∫ v in (-W)..(-t),
        partialU D r (-U,v)*partialV D phi (-U,v)/(2*Real.sqrt (r (-U,v)))) =
        ∫ v in t..W, partialU D r (-U,-v)*partialV D phi (-U,-v)/(2*Real.sqrt (r (-U,-v))) := by
      simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
        (fun v => partialU D r (-U,v)*partialV D phi (-U,v)/(2*Real.sqrt (r (-U,v))))
        (a := t) (b := W)).symm
    rw [he] at hh
    have hc := (hfy.comp hflip.continuousOn hmap).comp
      (continuous_const.prodMk continuous_id).continuousOn
        (fun v (hv : v ∈ Icc t W) => ⟨hUI,⟨ht.1.trans hv.1,hv.2⟩⟩)
    have hbound : ∀ v ∈ Icc t W,
        |partialU D r (-U,-v)*partialV D phi (-U,-v)/(2*Real.sqrt (r (-U,-v)))| ≤
          ((2*B)/U)*|X (U,v)| := by
      intro v hv
      have hv0 := ht.1.trans hv.1
      have hp := hmap (show (U,v) ∈ Q from ⟨hUI,⟨hv0,hv.2⟩⟩)
      have hg := hgeom (-U,-v) hp
      simp only [abs_neg,abs_of_pos hU0,abs_of_nonneg hv0] at hg
      have hb := scalar_source_coefficient (z := partialV D phi (-U,-v)) hU0 hg.1 hB (by norm_num : (0 : ℝ) ≤ 1)
        (by simpa only [mul_one] using hg.2.2)
      convert hb using 1 <;> dsimp [X] <;> (try rw [Real.rpow_neg_one]) <;> ring
    have hweight : ContinuousOn (fun v => ((2*B)/U)*|X (U,v)|) (Icc t W) :=
      continuousOn_const.mul (hX.abs.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨hUI,⟨ht.1.trans hv.1,hv.2⟩⟩))
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht.2
      (hc.abs.intervalIntegrable_of_Icc ht.2) (hweight.intervalIntegrable_of_Icc ht.2) hbound
    rw [intervalIntegral.integral_const_mul] at hi
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun v =>
      partialU D r (-U,-v)*partialV D phi (-U,-v)/(2*Real.sqrt (r (-U,-v)))) ht.2
    have hout := abs_sub
      (Real.sqrt (r (-U,-W))*partialU D phi (-U,-W))
      (∫ v in t..W, partialU D r (-U,-v)*partialV D phi (-U,-v)/(2*Real.sqrt (r (-U,-v))))
    rw [← hh] at hout
    exact hout.trans (add_le_add (hN U hUI) (habs.trans hi))

end CriticalCollapse.RiiEps
