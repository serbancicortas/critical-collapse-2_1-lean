module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicMeasure

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §2, J3, and §4.3): integrating a continuous
source over the moving characteristic segment gives an integrable function
of u. The integral of its absolute value is bounded by the double absolute
source integral. No values outside the characteristic region are used. -/
theorem o2Mj_characteristicPrimitive {c Λ a v : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve c Λ a ≤ v) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (characteristicRegion c Λ a v)) :
    IntervalIntegrable (fun s => ∫ t in (vCurve c Λ s)..v, f (s, t)) volume
      a (uCurve c Λ v) ∧
    (∫ s in a..uCurve c Λ v, |∫ t in (vCurve c Λ s)..v, f (s, t)|) ≤
      ∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v, |f (s, t)| := by
  have hb : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hab := (o2Mj_curveOrder hc hΛ ha hv).mp hstart
  have hvc : Continuous (vCurve c Λ) := by
    have heq : vCurve c Λ = fun s => -(Riid288.curveK c Λ * |s| ^ (c ^ 2 + 2)) :=
      funext (Riid288.vCurve_eq hc)
    rw [heq]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
      continuous_abs)).neg
  let H : Set (ℝ × ℝ) := {p | vCurve c Λ p.1 ≤ p.2}
  have hH : MeasurableSet H :=
    measurableSet_le (hvc.measurable.comp measurable_fst) measurable_snd
  have hi : IntegrableOn (H.indicator f)
      (Icc a (uCurve c Λ v) ×ˢ Icc (vCurve c Λ a) v) (volume.prod volume) := by
    apply (integrableOn_indicator_iff hH).mpr
    rw [← o2Mj_characteristicRegion_eq hc hΛ ha hv]
    exact hf.integrableOn_compact (o2Mj_characteristicCompact hc hΛ ha hv)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  have heq (g : ℝ × ℝ → ℝ) (s : ℝ) (hs : s ∈ Icc a (uCurve c Λ v)) :
      (∫ t in Icc (vCurve c Λ a) v, H.indicator g (s, t)) =
        ∫ t in Icc (vCurve c Λ s) v, g (s, t) := by
    have hlo : vCurve c Λ a ≤ vCurve c Λ s :=
      (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le (hs.2.trans_lt hb).le hs.1
    have hset : Icc (vCurve c Λ a) v ∩ Ici (vCurve c Λ s) =
        Icc (vCurve c Λ s) v := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      constructor
      · rintro ⟨⟨_, ht⟩, hl⟩; exact ⟨hl, ht⟩
      · rintro ⟨hl, ht⟩; exact ⟨⟨hlo.trans hl, ht⟩, hl⟩
    change (∫ t in Icc (vCurve c Λ a) v,
      (Ici (vCurve c Λ s)).indicator (fun t => g (s, t)) t) = _
    rw [setIntegral_indicator measurableSet_Ici, hset]
  have hslice (s : ℝ) (hs : s ∈ Icc a (uCurve c Λ v)) :
      vCurve c Λ s ≤ v :=
    (o2Mj_curveOrder hc hΛ (hs.2.trans_lt hb) hv).mpr hs.2
  have hip : IntegrableOn (fun s => ∫ t in (vCurve c Λ s)..v, f (s, t))
      (Icc a (uCurve c Λ v)) := by
    apply hi.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [heq f s hs, intervalIntegral.integral_of_le (hslice s hs), integral_Icc_eq_integral_Ioc]
  have hin : IntegrableOn (fun s => ∫ t in Icc (vCurve c Λ s) v, |f (s, t)|)
      (Icc a (uCurve c Λ v)) := by
    apply hi.norm.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hn : (fun p => ‖H.indicator f p‖) = H.indicator (fun p => |f p|) := by
      funext p
      by_cases hp : p ∈ H <;> simp [hp, Real.norm_eq_abs]
    change (∫ t in Icc (vCurve c Λ a) v, (fun p => ‖H.indicator f p‖) (s, t)) = _
    rw [hn]
    exact heq (fun p => |f p|) s hs
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hip, ?_⟩
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply integral_mono_ae hip.norm hin
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change |∫ t in (vCurve c Λ s)..v, f (s, t)| ≤ _
  have hh := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t => f (s, t))
    (hslice s hs)
  simpa only [intervalIntegral.integral_of_le (hslice s hs),
    ← integral_Icc_eq_integral_Ioc] using hh

end CriticalCollapse.O2Chain
