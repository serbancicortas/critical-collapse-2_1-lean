module

public import CriticalCollapse.Proofs.MiscSmall.StepCIntegration

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set intervalIntegral

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L455):
the weighted forcing kernel is exactly the 5/4-power kernel. -/
theorem bpTsc_forcing_kernel {δ x : ℝ} (hx : 0 < x) (hd : 0 < tscDen δ x) :
    tscWeight δ x*tscForcing δ x/x = (δ/4)*(x/tscDen δ x)^(5/4 : ℝ) := by
  have hp : 0 < x/tscDen δ x := div_pos hx hd
  rw [bpTsc_weight_closed hx hd,
    show (5/4 : ℝ) = 1/4+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
  unfold tscForcing
  field_simp

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L455):
the closed-form integral for F, at every x in the full interval. -/
theorem bpTsc_F_closed {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (tscEndpoint δ) 1) :
    tscF δ x = (δ/4)*∫ t in x..1, (t/tscDen δ t)^(5/4 : ℝ) := by
  unfold tscF
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.2] at ht
  exact bpTsc_forcing_kernel (bpTsc_den_pos hδ (hx.1.trans ht.1)).1
    (bpTsc_den_pos hδ (hx.1.trans ht.1)).2

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L461):
splitting the transformed integral at y=δ proves the exact source constants. -/
theorem bpTsc_transformed_integral_bound {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/10) :
    (∫ y in δ/4..1, (1+δ/y)^(5/4 : ℝ)) ≤
      1+(561/100 : ℝ)*δ+(1487/1000 : ℝ)*δ*Real.log (1/δ) := by
  let g : ℝ → ℝ := fun y => (1+δ/y)^(5/4 : ℝ)
  have hd1 : δ ≤ 1 := by linarith
  have hl : δ/4 ≤ δ := by linarith
  have hc : ContinuousOn g (Icc (δ/4) 1) :=
    (continuousOn_const.add (continuousOn_const.div continuousOn_id (fun y hy => by
      have : 0 < y := by linarith [hy.1]
      exact this.ne'))).rpow_const (fun _ _ => Or.inr (by norm_num))
  have hi1 : IntervalIntegrable g MeasureTheory.volume (δ/4) δ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl]
    exact hc.mono (Icc_subset_Icc le_rfl hd1)
  have hi2 : IntervalIntegrable g MeasureTheory.volume δ 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd1]
    exact hc.mono (Icc_subset_Icc hl le_rfl)
  have hlow := intervalIntegral.integral_mono_on hl hi1
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (748/100 : ℝ))
      MeasureTheory.volume (δ/4) δ) (by
        intro y hy
        apply bpTsc_rpow_far
        have hyp : 0 < y := by linarith [hy.1]
        exact ⟨div_nonneg hδ.le hyp.le,(div_le_iff₀ hyp).mpr (by linarith [hy.1])⟩)
  have henv : ContinuousOn (fun y : ℝ => 1+(1487/1000 : ℝ)*δ/y) (Icc δ 1) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id (fun y hy => (hδ.trans_le hy.1).ne'))
  have hhigh := intervalIntegral.integral_mono_on hd1 hi2
    (by apply ContinuousOn.intervalIntegrable; simpa [uIcc_of_le hd1] using henv) (by
      intro y hy
      have hyp := hδ.trans_le hy.1
      have hh := bpTsc_rpow_near (show δ/y ∈ Icc (0 : ℝ) 1 from
        ⟨div_nonneg hδ.le hyp.le,(div_le_one hyp).mpr hy.1⟩)
      simpa only [mul_div_assoc] using hh)
  have hintinv : IntervalIntegrable (fun y : ℝ => y⁻¹) MeasureTheory.volume δ 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd1]
    exact continuousOn_id.inv₀ (fun y hy => (hδ.trans_le hy.1).ne')
  have henvEq : (∫ y in δ..1, 1+(1487/1000 : ℝ)*δ/y) =
      1-δ+(1487/1000 : ℝ)*δ*Real.log (1/δ) := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hintinv.const_mul _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      integral_inv_of_pos hδ (by norm_num)]
    simp only [smul_eq_mul,mul_one,one_mul,one_div]
  rw [henvEq] at hhigh
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hlow
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  change (∫ y in δ/4..1, g y) ≤ _
  linarith

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L461):
the F endpoint bound, including 5.61 and 1.487, without numerical quadrature. -/
theorem bpTsc_F_endpoint_bound {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/10) :
    tscF δ (tscEndpoint δ) ≤
      (δ/4)*(1+(561/100 : ℝ)*δ+(1487/1000 : ℝ)*δ*Real.log (1/δ)) := by
  let a := tscEndpoint δ
  let g : ℝ → ℝ := fun y => (1+δ/y)^(5/4 : ℝ)
  have ha : a ∈ Icc (tscEndpoint δ) 1 := ⟨le_rfl,(bpTsc_endpoint hδ hsmall).2.1.le⟩
  have hden : tscDen δ a = δ/4 := (bpTsc_endpoint hδ hsmall).2.2
  have hpos : ∀ x ∈ Icc a 1, 0 < x ∧ 0 < tscDen δ x :=
    fun x hx => bpTsc_den_pos hδ hx.1
  have hdc : Continuous (tscDen δ) := by unfold tscDen; fun_prop
  have hrc : ContinuousOn (fun x => (x/tscDen δ x)^(5/4 : ℝ)) (Icc a 1) :=
    (continuousOn_id.div hdc.continuousOn (fun x hx => (hpos x hx).2.ne')).rpow_const
      (fun _ _ => Or.inr (by norm_num))
  have hgc : ContinuousOn (fun x => g (tscDen δ x)) (Icc a 1) :=
    (continuousOn_const.add (continuousOn_const.div hdc.continuousOn
      (fun x hx => (hpos x hx).2.ne'))).rpow_const (fun _ _ => Or.inr (by norm_num))
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun x => (x/tscDen δ x)^(5/4 : ℝ)) (g := fun x => g (tscDen δ x)) ha.2
    (by apply ContinuousOn.intervalIntegrable; simpa [uIcc_of_le ha.2] using hrc)
    (by apply ContinuousOn.intervalIntegrable; simpa [uIcc_of_le ha.2] using hgc)
    (by
      intro x hx
      change (x/tscDen δ x)^(5/4 : ℝ) ≤ (1+δ/tscDen δ x)^(5/4 : ℝ)
      apply Real.rpow_le_rpow (div_nonneg (hpos x hx).1.le (hpos x hx).2.le) _ (by norm_num)
      rw [div_le_iff₀ (hpos x hx).2,add_mul,one_mul,div_mul_cancel₀ _ (hpos x hx).2.ne']
      unfold tscDen
      nlinarith [mul_nonneg hδ.le (hpos x hx).1.le])
  have hp : 0 < 1+δ := by positivity
  have hchange := intervalIntegral.integral_comp_mul_sub (f := g) (a := a) (b := 1) hp.ne' δ
  have hleft : (1+δ)*a-δ = δ/4 := by simpa [tscDen,mul_comm] using hden
  have hright : (1+δ)*1-δ = (1 : ℝ) := by ring
  rw [hleft,hright] at hchange
  have hdenEq : (fun x => g (tscDen δ x)) = (fun x => g ((1+δ)*x-δ)) := by
    funext x
    congr 1
    unfold tscDen
    ring
  rw [hdenEq,hchange] at hmono
  have hJ0 : 0 ≤ ∫ y in δ/4..1, g y :=
    intervalIntegral.integral_nonneg (by linarith) (fun y hy => Real.rpow_nonneg
      (by have hyp : 0 < y := by linarith [hy.1]
          exact add_nonneg (by norm_num) (div_nonneg hδ.le hyp.le)) _)
  have hfactor : (1+δ)⁻¹ ≤ (1 : ℝ) := (inv_le_one₀ hp).mpr (by linarith)
  have hdrop : (1+δ)⁻¹ * (∫ y in δ/4..1, g y) ≤ ∫ y in δ/4..1, g y :=
    mul_le_of_le_one_left hJ0 hfactor
  have hmajor := hmono.trans hdrop
  have hbound := bpTsc_transformed_integral_bound hδ hsmall
  rw [bpTsc_F_closed hδ ha]
  exact mul_le_mul_of_nonneg_left (hmajor.trans hbound) (by positivity)

end CriticalCollapse.MiscSmall
