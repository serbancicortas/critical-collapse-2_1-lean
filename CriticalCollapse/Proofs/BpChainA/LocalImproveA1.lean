module

public import CriticalCollapse.Proofs.BpChainA.GammaTransport
public import CriticalCollapse.Proofs.BpChainA.BsAssembly
public import CriticalCollapse.Proofs.BpChainA.BackgroundAlgebra
public import CriticalCollapse.Proofs.BpChainA.Bootstrap

public import CriticalCollapse.Proofs.BpChainA.LocalRegion

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG#improve-A1, localized intrinsic
PDE proof: integrate the actual r gamma transport equation, apply every
clause of the geometry predecessor, use the source s integral, and close
the exact source constants. No b-increment estimate is an added input. -/
theorem bg_local_improve_a1 {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (U V : ℝ)
    (BP_BG_geometry_improve_A2 :     let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let theta := renormDvPhi D r φ
    let b := stripB (-Λ) u0 D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    let a0 := Ω2 (u0, 0)
    let P := localBackgroundRegion u0 (bgWidth (-Λ) a0 u0 v1 vGamma) (bgEpsilon (-Λ) a0) s U V
    ∀ q ∈ P,
      (|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
      (1 / 2 ≤ |partialU D r q| ∧ |partialU D r q| ≤ 1) ∧
      (Real.log (gamma q / gamma (q.1, 0)) ≤ 20000 * (-Λ) * |u0| * a0 * q.2 ∧
        20000 * (-Λ) * |u0| * a0 * q.2 ≤ 1 / 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D r (q.1, v)) ≤
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    let b := stripB (-Λ) u0 D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    let a0 := Ω2 (u0, 0)
    let P := localBackgroundRegion u0 (bgWidth (-Λ) a0 u0 v1 vGamma) (bgEpsilon (-Λ) a0) s U V
    ∀ q ∈ P,
      (|b q - b (q.1, 0)| ≤ 10000 * (-Λ) * a0 * |u0| * q.2 + 16000000 * (-Λ) * a0 * q.2 * s q.1) ∧
      (10000 * (-Λ) * a0 * |u0| * q.2 + 16000000 * (-Λ) * a0 * q.2 * s q.1 ≤ Real.log 2) ∧
      Real.exp (-b (q.1, 0)) / 4 ≤ partialV D r q ∧ partialV D r q ≤ Real.exp (-b (q.1, 0)) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let theta := renormDvPhi D r φ
  let b := stripB (-Λ) u0 D Ω2 r
  let s := stripS (-Λ) u0 D Ω2 r
  let a0 := Ω2 (u0, 0)
  let P := localBackgroundRegion u0 (bgWidth (-Λ) a0 u0 v1 vGamma) (bgEpsilon (-Λ) a0) s U V
  have ha0 : 0 < a0 := hs.2.2.2.2.2.1 (u0, 0) ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩
  have hL := neg_pos.mpr hΛ
  have hwidth := bgWidth_bounds hL ha0 hu0 hv1 hvGamma
  have hPsub : P ⊆ D := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  have hG := bs_strip_geometry hΛ hu0 hv1 hs hreg hin hm0
  have hBS := bs_normalized_strip hΛ hu0 hv1 hs hreg hin hout hm0
  have hsmono : MonotoneOn s (Ico u0 0) := hBS.2.2.2.2.2.2.1
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hz : s u0 = 0 := by simp [s, stripS]
    rw [← hz]
    exact hsmono ⟨le_rfl, hu0⟩ hu hu.1
  have hhr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdv1 : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hg1 : ContDiffOn ℝ 1 gamma D :=
    (hs.2.2.1.of_le (by norm_num)).div hdv1 (fun p hp => (hreg p hp).ne')
  have hgp : ∀ p ∈ D, 0 < gamma p := fun p hp => div_pos (hs.2.2.2.2.2.1 _ hp) (hreg p hp)
  let F : ℝ × ℝ → ℝ := fun p => r p * gamma p
  have hF1 : ContDiffOn ℝ 1 F D := hhr1.mul hg1
  have hFvc := (DoubleNull.contDiffOn_partialV (n := 0) hF1 hs.2.1).continuousOn
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hφvc := (DoubleNull.contDiffOn_partialV (n := 0) hφ1 hs.2.1).continuousOn
  have hθc : ContinuousOn theta D :=
    ((hhr1.continuousOn.sqrt.mul hφvc).div hdv1.continuousOn (fun p hp => (hreg p hp).ne'))
  have hEc : ContinuousOn (fun p => theta p ^ 2 * partialV D r p) D := hθc.pow 2 |>.mul hdv1.continuousOn
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    have hh := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hh
  have hγcomp : ∀ p ∈ P, gamma p ≤ 2 * gamma (p.1, 0) := by
    intro p hp
    exact (BP_BG_geometry_improve_A2 p hp).2.2.2.1.2.trans
      (mul_le_mul_of_nonneg_right hexp (hgp (p.1, 0) ⟨hp.1, le_rfl, hv1.le⟩).le)
  have hPast : ∀ p ∈ P, ∀ t ∈ Icc u0 p.1, (t, p.2) ∈ P := by
    intro p hp t ht
    exact bg_local_region_past hsmono hs0 hp
      ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, hp.2.1⟩ ⟨ht.2, le_rfl⟩
  have hBrepr : ∀ p : ℝ × ℝ, b p = ((-Λ) / 2) * ∫ t in u0..p.1, F (t, p.2) := by
    intro p
    dsimp only [b, stripB]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [F]
    ring
  have hbmono : ∀ p ∈ P, b (p.1, 0) ≤ b p := by
    intro p hp
    have htrace : ∀ t ∈ Icc u0 p.1, (t, p.2) ∈ D := fun t ht => hPsub (hPast p hp t ht)
    have htrace0 : ∀ t ∈ Icc u0 p.1, (t, (0 : ℝ)) ∈ D :=
      fun t ht => ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, le_rfl, hv1.le⟩
    have hc := (hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace).const_mul ((-Λ) / 2)
    have hc0 := (hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace0).const_mul ((-Λ) / 2)
    rw [hBrepr (p.1, 0), hBrepr p]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hL.le (by norm_num))
    apply intervalIntegral.integral_mono_on hp.1.1
      ((hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace0).intervalIntegrable_of_Icc (μ := volume) hp.1.1)
      ((hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace).intervalIntegrable_of_Icc (μ := volume) hp.1.1)
    intro t ht
    have htP := hPast p hp t ht
    have hrad : r (t, 0) ≤ r (t, p.2) := by
      rw [hin t htP.1, ← abs_of_neg htP.1.2]
      exact (BP_BG_geometry_improve_A2 _ htP).1.1
    have hgam := (BP_BG_geometry_improve_A2 _ htP).2.2.2.1.1
    have hh := mul_le_mul hrad hgam (hgp _ (htrace0 t ht)).le (hG _ (htrace t ht)).2.1.le
    exact hh
  have hdvupper : ∀ p ∈ P, partialV D r p ≤ (1 / 2) * Real.exp (-b (p.1, 0)) := by
    intro p hp
    rw [hBS.2.2.1 p (hPsub hp)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hbmono p hp))) (by norm_num)
  dsimp only
  intro q hq
  have hv0 : 0 ≤ q.2 := hq.2.1.1
  have htrace : ∀ t ∈ Icc u0 q.1, (t, q.2) ∈ D := fun t ht => hPsub (hPast q hq t ht)
  have htrace0 : ∀ t ∈ Icc u0 q.1, (t, (0 : ℝ)) ∈ D :=
    fun t ht => ⟨⟨ht.1, ht.2.trans_lt hq.1.2⟩, le_rfl, hv1.le⟩
  have hFcont := hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace
  have hFcont0 := hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace0
  have hBdiff : b q - b (q.1, 0) = ((-Λ) / 2) * ∫ t in u0..q.1, F (t, q.2) - F (t, 0) := by
    rw [hBrepr q, hBrepr (q.1, 0)]
    dsimp only
    rw [← mul_sub]
    congr 1
    simpa only [Pi.sub_apply, Function.comp_apply, id_eq] using
      (intervalIntegral.integral_sub
        (hFcont.intervalIntegrable_of_Icc (μ := volume) hq.1.1)
        (hFcont0.intervalIntegrable_of_Icc (μ := volume) hq.1.1)).symm
  have hFdiff : ∀ t ∈ Icc u0 q.1,
      F (t, q.2) - F (t, 0) ≤ 2 * a0 * q.2 + 40000 * (-Λ) * a0 * q.2 * t ^ 2 * gamma (t, 0) := by
    intro t ht
    have htP := hPast q hq t ht
    have htD := htrace t ht
    have htvP : ∀ v ∈ Icc 0 q.2, (t, v) ∈ P := fun v hv =>
      bg_local_region_past hsmono hs0 htP ⟨htP.1, hv.1, hv.2.trans hq.2.1.2⟩ ⟨le_rfl, hv.2⟩
    have htv : ∀ v ∈ Icc 0 q.2, (t, v) ∈ D := fun v hv => hPsub (htvP v hv)
    have hg0 := hgp _ (htrace0 t ht)
    have hLap := (hBS.2.2.2.1.2 t htP.1).2
    have hFTC := Energy2.integral_partialV_segment hs.2.1 hF1 (a := 0) (b := q.2) (u := t)
      (by simpa only [uIcc_of_le hv0] using htv)
    have htc : ContinuousOn (fun v => partialV D F (t, v)) (Icc 0 q.2) := hFvc.comp (continuous_const.prodMk continuous_id).continuousOn htv
    have hec : ContinuousOn (fun v => theta (t, v) ^ 2 * partialV D r (t, v)) (Icc 0 q.2) := hEc.comp (continuous_const.prodMk continuous_id).continuousOn htv
    have huc : ContinuousOn (fun v => 2 * a0 + (2 * |t| * gamma (t, 0)) *
        (theta (t, v) ^ 2 * partialV D r (t, v))) (Icc 0 q.2) := by
      apply ((continuousOn_const (c := 2 * a0)).add (hec.const_mul (2 * |t| * gamma (t, 0)))).congr
      intro v hv
      simp only [Pi.add_apply]
    have hi := intervalIntegral.integral_mono_on hv0
      (htc.intervalIntegrable_of_Icc (μ := volume) hv0)
      (huc.intervalIntegrable_of_Icc (μ := volume) hv0)
      (fun v hv => ?_)
    · change (∫ v in 0..q.2, partialV D F (t, v)) ≤
        ∫ v in 0..q.2, 2 * a0 + (2 * |t| * gamma (t, 0)) * (theta (t, v) ^ 2 * partialV D r (t, v)) at hi
      rw [hFTC] at hi
      have hsum := intervalIntegral.integral_add
        (f := fun _ : ℝ => 2 * a0)
        (g := fun v => (2 * |t| * gamma (t, 0)) * (theta (t, v) ^ 2 * partialV D r (t, v)))
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 2 * a0) volume 0 q.2)
        ((hec.const_mul (2 * |t| * gamma (t, 0))).intervalIntegrable_of_Icc (μ := volume) hv0)
      rw [hsum, intervalIntegral.integral_const_mul (2 * |t| * gamma (t, 0))
        (fun v => theta (t, v) ^ 2 * partialV D r (t, v))] at hi
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
      have hEnergy := (BP_BG_geometry_improve_A2 (t, q.2) htP).2.2.2.2
      have hEI : (2 * |t| * gamma (t, 0)) *
          (∫ v in 0..q.2, theta (t, v) ^ 2 * partialV D r (t, v)) ≤
          40000 * (-Λ) * a0 * q.2 * t ^ 2 * gamma (t, 0) := by
        calc
          _ ≤ (2 * |t| * gamma (t, 0)) *
            (10000 * (-Λ) * q.2 * |t| * Real.exp (-b (t, 0)) * gamma (t, 0)) :=
              mul_le_mul_of_nonneg_left hEnergy (by positivity)
          _ = (20000 * (-Λ) * q.2 * t ^ 2 * gamma (t, 0)) *
            (Real.exp (-b (t, 0)) * gamma (t, 0)) := by rw [← sq_abs t]; ring
          _ ≤ (20000 * (-Λ) * q.2 * t ^ 2 * gamma (t, 0)) * (2 * a0) :=
            mul_le_mul_of_nonneg_left hLap (by positivity)
          _ = _ := by ring
      linarith
    · have hp := htv v hv
      have hpP := htvP v hv
      change partialV D (fun p => r p * renormLapse D Ω2 r p) (t, v) ≤
        2 * a0 + (2 * |t| * gamma (t, 0)) * (theta (t, v) ^ 2 * partialV D r (t, v))
      rw [radius_gamma_v_identity hs hreg hp (hG _ hp).2.1.le]
      have hfirst : gamma (t, v) * partialV D r (t, v) ≤ 2 * a0 := by
        calc
          _ ≤ (2 * gamma (t, 0)) * ((1 / 2) * Real.exp (-b (t, 0))) :=
            mul_le_mul (hγcomp _ hpP) (hdvupper _ hpP) (hreg _ hp).le (by positivity)
          _ = Real.exp (-b (t, 0)) * gamma (t, 0) := by ring
          _ ≤ _ := hLap
      have hsecond : r (t, v) * gamma (t, v) ≤ 2 * |t| * gamma (t, 0) := by
        have hh := mul_le_mul (BP_BG_geometry_improve_A2 _ hpP).1.2 (hγcomp _ hpP)
          (hgp _ hp).le (abs_nonneg t)
        nlinarith
      exact add_le_add hfirst (mul_le_mul_of_nonneg_right hsecond
        (mul_nonneg (sq_nonneg _) (hreg _ hp).le))
  have hgc0 : ContinuousOn (fun t => gamma (t, 0)) (Icc u0 q.1) := hg1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace0
  have hJc : ContinuousOn (fun t => t ^ 2 * gamma (t, 0)) (Icc u0 q.1) := continuousOn_id.pow 2 |>.mul hgc0
  have hboundc : ContinuousOn (fun t => 2 * a0 * q.2 + 40000 * (-Λ) * a0 * q.2 * t ^ 2 * gamma (t, 0))
      (Icc u0 q.1) := by
    apply ((continuousOn_const (c := 2 * a0 * q.2)).add (hJc.const_mul (40000 * (-Λ) * a0 * q.2))).congr
    intro t ht
    simp only [Pi.add_apply]
    ring
  have hi := intervalIntegral.integral_mono_on hq.1.1
    ((hFcont.sub hFcont0).intervalIntegrable_of_Icc (μ := volume) hq.1.1)
    (hboundc.intervalIntegrable_of_Icc (μ := volume) hq.1.1) hFdiff
  have hJ : s q.1 = ((-Λ) / 16) * ∫ t in u0..q.1, t ^ 2 * gamma (t, 0) := by
    have hh := (bs_cone_integrals (L := -Λ) (Ω2 := Ω2) (v1 := v1) hin hq.1).2
    dsimp only [s, D, gamma]
    rw [hh]
    unfold coneS
    calc
      _ = ∫ t in u0..q.1, ((-Λ) / 16) * (t ^ 2 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (t, 0)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hStrong : b q - b (q.1, 0) ≤ (-Λ) * a0 * q.2 * (q.1 - u0) + 320000 * (-Λ) * a0 * q.2 * s q.1 := by
    rw [hBdiff]
    calc
      _ ≤ ((-Λ) / 2) * (∫ t in u0..q.1, 2 * a0 * q.2 + 40000 * (-Λ) * a0 * q.2 * t ^ 2 * gamma (t, 0)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by
        have hfun : (fun t => 2 * a0 * q.2 + 40000 * (-Λ) * a0 * q.2 * t ^ 2 * gamma (t, 0)) =
            (fun t => 2 * a0 * q.2 + (40000 * (-Λ) * a0 * q.2) * (t ^ 2 * gamma (t, 0))) := by
          funext t
          ring
        rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
          ((hJc.const_mul (40000 * (-Λ) * a0 * q.2)).intervalIntegrable_of_Icc (μ := volume) hq.1.1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hJ]
        simp only [smul_eq_mul]
        ring
  have hMain : |b q - b (q.1, 0)| ≤ 10000 * (-Λ) * a0 * |u0| * q.2 + 16000000 * (-Λ) * a0 * q.2 * s q.1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hbmono q hq))]
    have huBound : q.1 - u0 ≤ |u0| := by rw [abs_of_neg hu0]; linarith [hq.1.2]
    have hh := mul_le_mul_of_nonneg_left huBound (show 0 ≤ (-Λ) * a0 * q.2 by positivity)
    have hn0 : 0 ≤ (-Λ) * a0 * |u0| * q.2 := by positivity
    have hn1 : 0 ≤ (-Λ) * a0 * q.2 * s q.1 := by positivity [hs0 q.1 hq.1]
    nlinarith
  have hVS : q.2 * s q.1 ≤ bgEpsilon (-Λ) a0 := by
    have heps := bgEpsilon_pos hL ha0
    have hsqrt : Real.sqrt q.2 ≤ 1 := Real.sqrt_le_one.mpr (hq.2.1.2.trans hwidth.2.1)
    calc
      q.2 * s q.1 = Real.sqrt q.2 * (Real.sqrt q.2 * s q.1) := by rw [← mul_assoc, Real.mul_self_sqrt hv0]
      _ ≤ Real.sqrt q.2 * bgEpsilon (-Λ) a0 := mul_le_mul_of_nonneg_left hq.2.2.1 (Real.sqrt_nonneg _)
      _ ≤ 1 * bgEpsilon (-Λ) a0 := mul_le_mul_of_nonneg_right hsqrt heps.le
      _ = _ := one_mul _
  have hSmall := bg_b_increment_small hL ha0 hu0 (hq.2.1.2.trans hwidth.2.2.2.2.1) hVS
  exact ⟨hMain, hSmall, bg_improve_a1_exp (hMain.trans hSmall) (hBS.2.2.1 q (hPsub hq))⟩

end CriticalCollapse.BpChainA
