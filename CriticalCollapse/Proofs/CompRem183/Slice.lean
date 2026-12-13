module

public import Mathlib
public import CriticalCollapse.Proofs.RiiX2.Expanded

@[expose] public section

namespace CriticalCollapse.CompRem183

open Set MeasureTheory RiiX2

section Slice

variable {q α a s : ℝ} {I f C : ℝ → ℝ}

/-- Graph node P:computation-remark (RII-MAIN-GAPS §2.2 L.70): the ODE coefficient
splits as a continuous part `C` (built from `f` only) minus the error term `I`. -/
theorem gf_split (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    {u : ℝ} (hu : u ≠ 0) : gfCoefficient q α I f u = C u - I u := by
  have hn : |u| ≠ 0 := abs_ne_zero.mpr hu
  rw [hC]
  unfold gfCoefficient
  field_simp

/-- The continuous part `C` is continuous on the slice, once `f` is. -/
theorem contCoeff_continuousOn (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hfc : ContinuousOn f (Icc a s)) : ContinuousOn C (Icc a s) := by
  have hn : ∀ u ∈ Icc a s, |u| ≠ 0 := fun u hu =>
    abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hc : ContinuousOn (fun u : ℝ => |u|) (Icc a s) := continuous_abs.continuousOn
  have hp : ContinuousOn (fun u : ℝ => |u| ^ (2 - α)) (Icc a s) :=
    hc.rpow_const (fun u hu => Or.inl (hn u hu))
  have : C = fun u => |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α) := funext hC
  rw [this]
  exact (hc.inv₀ hn).mul ((((hfc.sub continuousOn_const).mul hp).sub continuousOn_const).sub
    continuousOn_const)

/-- Integrability of the ODE coefficient on the slice. -/
theorem gf_integrableOn (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hfc : ContinuousOn f (Icc a s)) (hint : IntegrableOn I (Icc a s)) :
    IntegrableOn (gfCoefficient q α I f) (Icc a s) := by
  have h := (contCoeff_continuousOn hs hC hfc).integrableOn_Icc.sub hint
  refine h.congr_fun (fun u hu => ?_) measurableSet_Icc
  exact (gf_split hC (ne_of_lt (hu.2.trans_lt hs))).symm

/-- FTC for `log f` along the ODE, on any subinterval where `f > 0`. -/
theorem integral_gf (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hint : IntegrableOn I (Icc a s))
    (hGF : ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u)
    {u1 : ℝ} (ha : a ≤ u1) (hu1 : u1 ≤ s) (hpos : ∀ x ∈ Icc u1 s, 0 < f x) :
    ∫ x in u1..s, gfCoefficient q α I f x = Real.log (f s) - Real.log (f u1) := by
  have hfc : ContinuousOn f (Icc a s) := fun u hu => (hGF u hu).continuousWithinAt
  have hb := gf_integrableOn hs hC hfc hint
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu1
    (f := fun x => Real.log (f x)) ?_ ?_ ?_
  · exact (hfc.mono (Icc_subset_Icc ha le_rfl)).log (fun x hx => (hpos x hx).ne')
  · intro x hx
    have hxI : x ∈ Icc a s := ⟨ha.trans hx.1.le, hx.2.le⟩
    have hd : HasDerivAt f (gfCoefficient q α I f x * f x) x :=
      (hGF x hxI).hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt ha hx.1) hx.2)
    have hfx : f x ≠ 0 := (hpos x ⟨hx.1.le, hx.2.le⟩).ne'
    have := (hd.log hfx).hasDerivWithinAt (s := Ioi x)
    convert this using 1
    field_simp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu1).2
      (hb.mono_set (Icc_subset_Icc ha le_rfl))

/-- Graph node P:computation-remark (RII-R42A, RII-MAIN-GAPS §2.1): positivity of `f` from
the ODE and `f|_C = 1`, when the error term is only integrable on the slice. -/
theorem f_pos (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hint : IntegrableOn I (Icc a s))
    (hGF : ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) : ∀ u ∈ Icc a s, 0 < f u := by
  have hfc : ContinuousOn f (Icc a s) := fun u hu => (hGF u hu).continuousWithinAt
  have hb := gf_integrableOn hs hC hfc hint
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hw0⟩ := hcon
  -- the zero set
  set Z : Set ℝ := Icc a s ∩ f ⁻¹' {0} with hZ
  have hZc : IsClosed Z := by
    have := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton : IsClosed ({(0:ℝ)} : Set ℝ))
    exact this
  have hZne : Z.Nonempty := by
    by_cases hz : f w = 0
    · exact ⟨w, hw, hz⟩
    · have hwneg : f w < 0 := lt_of_le_of_ne hw0 hz
      have hivt := intermediate_value_Icc hw.2 (hfc.mono (Icc_subset_Icc hw.1 le_rfl))
      have h0 : (0 : ℝ) ∈ Icc (f w) (f s) := ⟨hwneg.le, by rw [h₁]; norm_num⟩
      obtain ⟨x, hx, hx0⟩ := hivt h0
      exact ⟨x, ⟨hw.1.trans hx.1, hx.2⟩, hx0⟩
  have hZb : BddAbove Z := ⟨s, fun x hx => hx.1.2⟩
  set u0 := sSup Z with hu0
  have hu0Z : u0 ∈ Z := hZc.csSup_mem hZne hZb
  have hu0s : u0 < s := by
    refine lt_of_le_of_ne (hu0Z.1.2) ?_
    intro h
    have := hu0Z.2
    simp only [mem_preimage, mem_singleton_iff] at this
    rw [h, h₁] at this
    norm_num at this
  have hu0a : a ≤ u0 := hu0Z.1.1
  -- f > 0 on (u0, s]
  have hposR : ∀ x ∈ Icc u0 s, x ≠ u0 → 0 < f x := by
    intro x hx hxne
    have hxu : u0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxne)
    have hxI : x ∈ Icc a s := ⟨hu0a.trans hx.1, hx.2⟩
    have hfx : f x ≠ 0 := by
      intro h0
      have : x ∈ Z := ⟨hxI, h0⟩
      exact absurd (le_csSup hZb this) (not_le.mpr hxu)
    by_contra hneg
    push Not at hneg
    have hlt : f x < 0 := lt_of_le_of_ne hneg hfx
    have hivt := intermediate_value_Icc hx.2 (hfc.mono (Icc_subset_Icc hxI.1 le_rfl))
    have h0 : (0 : ℝ) ∈ Icc (f x) (f s) := ⟨hlt.le, by rw [h₁]; norm_num⟩
    obtain ⟨y, hy, hy0⟩ := hivt h0
    have hyZ : y ∈ Z := ⟨⟨hxI.1.trans hy.1, hy.2⟩, hy0⟩
    exact absurd (le_csSup hZb hyZ) (not_le.mpr (hxu.trans_le hy.1))
  -- lower bound
  set M : ℝ := ∫ x in u0..s, |gfCoefficient q α I f x| with hM
  have hbabs : IntervalIntegrable (fun x => |gfCoefficient q α I f x|) volume u0 s :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu0s.le).2
      (hb.mono_set (Icc_subset_Icc hu0a le_rfl))).abs
  have hlow : ∀ x ∈ Ioc u0 s, Real.exp (-M) ≤ f x := by
    intro x hx
    have hxI : x ∈ Icc a s := ⟨hu0a.trans hx.1.le, hx.2⟩
    have hposx : ∀ y ∈ Icc x s, 0 < f y := fun y hy =>
      hposR y ⟨hx.1.le.trans hy.1, hy.2⟩ (ne_of_gt (lt_of_lt_of_le hx.1 hy.1))
    have hI1 := integral_gf (I := I) (C := C) hs hC hint hGF hxI.1 hx.2 hposx
    rw [h₁, Real.log_one, zero_sub] at hI1
    have hle : ∫ y in x..s, gfCoefficient q α I f y ≤ M := by
      calc ∫ y in x..s, gfCoefficient q α I f y ≤ ∫ y in x..s, |gfCoefficient q α I f y| :=
            intervalIntegral.integral_mono_on hx.2
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).2
                (hb.mono_set (Icc_subset_Icc hxI.1 le_rfl)))
              (hbabs.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hu0s.le]
                                  exact Icc_subset_Icc hx.1.le le_rfl))
              (fun y _ => le_abs_self _)
        _ ≤ M := by
            have h1 : ∫ y in u0..s, |gfCoefficient q α I f y| =
                (∫ y in u0..x, |gfCoefficient q α I f y|) +
                  ∫ y in x..s, |gfCoefficient q α I f y| :=
              (intervalIntegral.integral_add_adjacent_intervals
                (hbabs.mono_set (by rw [uIcc_of_le hx.1.le, uIcc_of_le hu0s.le]
                                    exact Icc_subset_Icc le_rfl hx.2))
                (hbabs.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hu0s.le]
                                    exact Icc_subset_Icc hx.1.le le_rfl))).symm
            have h2 : 0 ≤ ∫ y in u0..x, |gfCoefficient q α I f y| :=
              intervalIntegral.integral_nonneg hx.1.le (fun y _ => abs_nonneg _)
            rw [hM, h1]; linarith
    have hlog : -M ≤ Real.log (f x) := by linarith
    have := (Real.le_log_iff_exp_le (hposx x ⟨le_rfl, hx.2⟩)).1 hlog
    exact this
  -- pass to the limit at u0
  have hcl : IsClosed {x : ℝ | x ∈ Icc u0 s ∧ Real.exp (-M) ≤ f x} := by
    have h1 : ContinuousOn f (Icc u0 s) := hfc.mono (Icc_subset_Icc hu0a le_rfl)
    have := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := Real.exp (-M)))
    exact this
  have hsub : Ioc u0 s ⊆ {x : ℝ | x ∈ Icc u0 s ∧ Real.exp (-M) ≤ f x} :=
    fun x hx => ⟨⟨hx.1.le, hx.2⟩, hlow x hx⟩
  have hcls := hcl.closure_subset_iff.2 hsub
  have hu0cl : u0 ∈ closure (Ioc u0 s) := by rw [closure_Ioc hu0s.ne]; exact ⟨le_rfl, hu0s.le⟩
  have := (hcls hu0cl).2
  have hz : f u0 = 0 := hu0Z.2
  rw [hz] at this
  exact absurd this (not_le.mpr (Real.exp_pos _))

end Slice

end CriticalCollapse.CompRem183
