module

public import CriticalCollapse.Proofs.Rii283.PreliminaryComparisons
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr

@[expose] public section

namespace CriticalCollapse.Rii283.Universal

open Set MeasureTheory Riixi300

/-- Graph node P:bound-on-j-lemma#bulk-gamma-dvr
(arXiv v1 L.1655–1656; constant-scope fix): the geometric bulk integral
is bounded by the source model integral, which is bounded by C|u|². The cutoff
and C depend only on n,|Λ|, before every domain, field and bootstrap corner.
Only the geometric part of preliminary bounds is used, so no data constant A
enters the constants. Both degenerate and nondegenerate rectangles are included. -/
theorem bulkGammaDvr (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      regionIIBoot c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      (∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        let γ := fun q => Ω2 q / partialV D r q
        (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
          γ (u', v') * partialV D r (u', v')) ≤
          C * (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
            |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ∧
        (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
          |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ≤ C * |p.1| ^ 2 := by
  obtain ⟨UP, hUP, gl, hgl, gh, hgh, dl, hdl, dh, hdh, hP⟩ :=
    preliminaryBoundsII_comparisons n hn Λ hΛ
  let CP := gh * dh
  have hCP : 0 < CP := mul_pos hgh hdh
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let K : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  let C_model : ℝ := K ^ (1 - q) / ((1 - q) * (3 - q ^ 2))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hCm_pos : 0 < C_model := by
    dsimp [C_model]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have h3q : 0 < 3 - q ^ 2 := by nlinarith
    exact div_pos (Real.rpow_pos_of_pos hKpos _) (mul_pos h1q h3q)
  let U := min UP 1
  let C := max CP C_model
  refine ⟨U, lt_min hUP one_pos, C, lt_max_of_lt_left hCP, ?_⟩
  intro c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hSub hSol hBoot p hp
  have huInP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith [huIn.1, min_le_left UP 1], huIn.2⟩
  have hBounds (w : ℝ × ℝ) (hw : w ∈ regionIIBoot c Λ uIn uTilde vTilde) :=
    hP c hc uIn huInP D Ω2 r w hw.1
      (by simpa only [Real.rpow_two] using (hBoot w hw).1) (hBoot w hw).2
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hu_neg : p.1 < 0 := hp.1.2.1
  have hv_neg : p.2 < 0 := hp.1.2.2.2
  have hvT_neg : vTilde < 0 := hTilde.2.2.2
  have hu1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu_neg]
    have hU1 : U ≤ 1 := min_le_right UP 1
    linarith [hp.1.1, huIn.1, hU1]
  have hu_le_uC : p.1 ≤ uCurve c Λ p.2 := by
    have hvc : vCurve c Λ p.1 ≤ p.2 := by
      change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2
      exact hp.1.2.2.1
    exact (vCurve_le_iff_le_uCurve hcn hΛ hu_neg hv_neg).1 hvc
  have huC_neg : uCurve c Λ p.2 < 0 := uCurve_neg_of_neg hcn hΛ hv_neg
  have hΩ_cont : ContinuousOn Ω2 (regionIIBoot c Λ uIn uTilde vTilde) :=
    (hSol.2.2.1.continuousOn).mono hSub
  have hModel_cont : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2) * |q.2| ^ (-c ^ 2))
      (regionIIBoot c Λ uIn uTilde vTilde) := by
    intro w hw
    have hw_neg : w.2 < 0 := hw.1.2.2.2
    have h1 : ContinuousAt (fun x : ℝ × ℝ => |x.1| ^ (c ^ 2)) w :=
      (continuous_abs.comp continuous_fst).continuousAt.rpow_const (Or.inr hc0.le)
    have h2 : ContinuousAt (fun x : ℝ × ℝ => |x.2| ^ (-c ^ 2)) w :=
      (continuous_abs.comp continuous_snd).continuousAt.rpow_const
        (Or.inl (abs_ne_zero.mpr hw_neg.ne))
    exact (h1.mul h2).continuousWithinAt
  have hLHS_outer_int : IntervalIntegrable
      (fun u' => ∫ v' in vCurve c Λ u'..p.2,
        (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
      volume p.1 (uCurve c Λ p.2) := by
    have hcont := continuousOn_vertical_integral_boot hcn hΛ hvT_neg hp hΩ_cont
    have hcongr : EqOn
        (fun u' => ∫ v' in vCurve c Λ u'..p.2,
          (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
        (fun u' => ∫ v' in vCurve c Λ u'..p.2, Ω2 (u', v'))
        (Icc p.1 (uCurve c Λ p.2)) := by
      intro u' hu'
      have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
      have hvc_le : vCurve c Λ u' ≤ p.2 := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
      apply intervalIntegral.integral_congr
      intro v' hv'
      rw [uIcc_of_le hvc_le] at hv'
      have hmem := mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv'
      have hdvr_pos : 0 < partialV D r (u', v') := by
        have h1 := (hBounds (u', v') hmem).2.1.1
        have hpos : 0 < dl * (1 + |u'| ^ (c ^ 2 + 2) * |v'| ^ (-c ^ 2)) := by positivity
        exact hpos.trans_le h1
      change Ω2 (u', v') / partialV D r (u', v') * partialV D r (u', v') = Ω2 (u', v')
      exact div_mul_cancel₀ _ hdvr_pos.ne'
    exact (hcont.congr hcongr).intervalIntegrable_of_Icc hu_le_uC
  have hRHS_outer_int : IntervalIntegrable
      (fun u' => CP * ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2))
      volume p.1 (uCurve c Λ p.2) := by
    have hcont := continuousOn_vertical_integral_boot hcn hΛ hvT_neg hp hModel_cont
    exact (continuousOn_const.mul hcont).intervalIntegrable_of_Icc hu_le_uC
  have hpoint_outer : ∀ u' ∈ Icc p.1 (uCurve c Λ p.2),
      (∫ v' in vCurve c Λ u'..p.2,
        (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v')) ≤
        CP * ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) := by
    intro u' hu'
    have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
    have hvc_le : vCurve c Λ u' ≤ p.2 := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
    rw [← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable
        (fun v' => (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
        volume (vCurve c Λ u') p.2 := by
      have hc1 : ContinuousOn (fun v' => Ω2 (u', v')) (Icc (vCurve c Λ u') p.2) :=
        hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun v' hv' => mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv')
      have hc1' : EqOn
          (fun v' => (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
          (fun v' => Ω2 (u', v'))
          (Icc (vCurve c Λ u') p.2) := by
        intro v' hv'
        have hmem := mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv'
        have hdvr_pos : 0 < partialV D r (u', v') :=
          lt_of_lt_of_le (by positivity) (hBounds (u', v') hmem).2.1.1
        change Ω2 (u', v') / partialV D r (u', v') * partialV D r (u', v') = Ω2 (u', v')
        exact div_mul_cancel₀ _ hdvr_pos.ne'
      exact (hc1.congr hc1').intervalIntegrable_of_Icc hvc_le
    have hint2 : IntervalIntegrable
        (fun v' => CP * (|u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)))
        volume (vCurve c Λ u') p.2 := by
      have hc2 : ContinuousOn (fun v' => CP * (|u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)))
          (Icc (vCurve c Λ u') p.2) :=
        (continuousOn_const.mul (hModel_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun v' hv' => mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv')))
      exact hc2.intervalIntegrable_of_Icc hvc_le
    refine intervalIntegral.integral_mono_on hvc_le hint1 hint2 ?_
    intro v' hv'
    have hmem := mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv'
    have hdvr_pos : 0 < partialV D r (u', v') :=
      lt_of_lt_of_le (by positivity) (hBounds (u', v') hmem).2.1.1
    rw [div_mul_cancel₀ _ hdvr_pos.ne']
    exact (hBounds (u', v') hmem).2.2.2.2
  have h1 := intervalIntegral.integral_mono_on hu_le_uC hLHS_outer_int hRHS_outer_int hpoint_outer
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := bulk_model_integral_le hn hc hΛ hp.1 hu1
  have hModel_nonneg : 0 ≤ ∫ u' in p.1..uCurve c Λ p.2,
      ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) := by
    apply intervalIntegral.integral_nonneg hu_le_uC
    intro u' hu'
    have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
    have hvc_le : vCurve c Λ u' ≤ p.2 := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
    apply intervalIntegral.integral_nonneg hvc_le
    intro v' _
    positivity
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ CP * ∫ u' in p.1..uCurve c Λ p.2,
          ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) := h1
      _ ≤ C * ∫ u' in p.1..uCurve c Λ p.2,
          ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left CP C_model) hModel_nonneg
  · calc
      _ ≤ C_model * |p.1| ^ 2 := h2
      _ ≤ C * |p.1| ^ 2 := mul_le_mul_of_nonneg_right (le_max_right CP C_model) (sq_nonneg _)

end CriticalCollapse.Rii283.Universal
