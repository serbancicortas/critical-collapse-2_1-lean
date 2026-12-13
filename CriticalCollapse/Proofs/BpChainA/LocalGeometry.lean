module

public import CriticalCollapse.Proofs.BpChainA.Initial
public import CriticalCollapse.Proofs.BpChainA.GammaEnergy

public import CriticalCollapse.Proofs.BpChainA.LocalInitial

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG#geometry-improve-A2,
localized intrinsic strip proof: geometry, improvement of A2 and the first BG3 energy
estimate, from the actual equations, A1/A2 and the complete eta/delta
predecessor. No logarithmic or energy estimate is an added input. -/
theorem bg_local_geometry {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (hgammaEdge : ∀ v ∈ Icc 0 (min vGamma v1),
      renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u0, v) ≤
        2 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u0, 0))
    (U V : ℝ)
    (A1 : ∀ q ∈ localBackgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
      (bgEpsilon (-Λ) (Ω2 (u0, 0))) (stripS (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r) U V,
      partialV (Ico u0 0 ×ˢ Icc 0 v1) r q ≤
        100 * Real.exp (-stripB (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, 0)))
    (A2 : ∀ q ∈ localBackgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
      (bgEpsilon (-Λ) (Ω2 (u0, 0))) (stripS (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r) U V,
      renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r q ≤
        100 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, 0))
    (BP_BG_eta_le_delta :
      let D := Ico u0 0 ×ˢ Icc 0 v1
      let P := localBackgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
        (bgEpsilon (-Λ) (Ω2 (u0, 0))) (stripS (-Λ) u0 D Ω2 r) U V
      ∀ q ∈ P,
        bgEta (-Λ) (hawkingMass Λ D Ω2 r) r q ≤ bgDelta r q ∧
        bgDelta r q ≤ 200 * q.2 * |q.1| / u0 ^ 2) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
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
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let theta := renormDvPhi D r φ
  let b := stripB (-Λ) u0 D Ω2 r
  let s := stripS (-Λ) u0 D Ω2 r
  let a0 := Ω2 (u0, 0)
  let P := localBackgroundRegion u0 (bgWidth (-Λ) a0 u0 v1 vGamma) (bgEpsilon (-Λ) a0) s U V
  have hInit := bg_local_initial_delta hΛ hu0 hv1 hs hreg hin hout hm0 vGamma hvGamma hgammaEdge U V A1 A2
  have hBS := bs_normalized_strip hΛ hu0 hv1 hs hreg hin hout hm0
  have hG := bs_strip_geometry hΛ hu0 hv1 hs hreg hin hm0
  have ha0 : 0 < a0 := hs.2.2.2.2.2.1 (u0, 0) ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩
  have hL := neg_pos.mpr hΛ
  have hu0abs : 0 < |u0| := abs_pos.mpr hu0.ne
  have hwidth := bgWidth_bounds hL ha0 hu0 hv1 hvGamma
  have hPsub : P ⊆ D := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  have hsmono : MonotoneOn s (Ico u0 0) := hBS.2.2.2.2.2.2.1
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hz : s u0 = 0 := by simp [s, stripS]
    rw [← hz]
    exact hsmono ⟨le_rfl, hu0⟩ hu hu.1
  have hupper : ∀ q ∈ P, r q ≤ |q.1| := by
    intro q hq
    have hI := hInit.2.2.2.2 q hq
    have hnorm : r (q.1, 0) = |q.1| / 2 := by rw [hin q.1 hq.1, abs_of_neg hq.1.2]
    have hδ : r q / (|q.1| / 2) - 1 ≤ 1 / 10 := by
      have hh := hI.1.trans (hI.2.1.trans hI.2.2)
      simpa only [bgDelta, hnorm] using hh
    have hpos : 0 < |q.1| / 2 := by positivity [abs_pos.mpr hq.1.2.ne]
    have hh : r q / (|q.1| / 2) ≤ 11 / 10 := by linarith
    have h := (div_le_iff₀ hpos).mp hh
    linarith [abs_nonneg q.1]
  have hdu1 : ContDiffOn ℝ 1 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r D) hs.2.1
  have hduvc := (DoubleNull.contDiffOn_partialV (n := 0) hdu1 hs.2.1).continuousOn
  dsimp only
  intro q hq
  have hqp := hPsub hq
  have hv0 : 0 ≤ q.2 := hq.2.1.1
  have hU : 0 < |q.1| := abs_pos.mpr hq.1.2.ne
  have habs : |q.1| ≤ |u0| := by rw [abs_of_neg hq.1.2, abs_of_neg hu0]; linarith [hq.1.1]
  have hsegP : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ P := fun v hv =>
    bg_local_region_past hsmono hs0 hq ⟨hq.1, hv.1, hv.2.trans hq.2.1.2⟩ ⟨le_rfl, hv.2⟩
  have hseg : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ D := fun v hv => hPsub (hsegP v hv)
  have hg0 : 0 < gamma (q.1, 0) := div_pos (hs.2.2.2.2.2.1 _ (hseg 0 ⟨le_rfl, hq.2.1.1⟩))
    (hreg _ (hseg 0 ⟨le_rfl, hq.2.1.1⟩))
  have hgq : 0 < gamma q := div_pos (hs.2.2.2.2.2.1 _ hqp) (hreg _ hqp)
  have hLap := hBS.2.2.2.1.2 q.1 hq.1
  have hLog := bg_log_mass_bound_on_strip hΛ hu0 hv1 hs hreg hin hm0 hqp
    (fun v hv => A2 (q.1, v) (hsegP v hv))
  have hη := (BP_BG_eta_le_delta q hq).1
  have hI := hInit.2.2.2.2 q hq
  have hMassBound : hawkingMass Λ D Ω2 r q - hawkingMass Λ D Ω2 r (q.1, 0) ≤
      bgDelta r q * ((-Λ) * r q ^ 2) :=
    (div_le_iff₀ (mul_pos hL (sq_pos_of_pos (hG q hqp).2.1))).mp hη
  have hδ0 : 0 ≤ bgDelta r q := by
    have hn : r (q.1, 0) = |q.1| / 2 := by rw [hin q.1 hq.1, abs_of_neg hq.1.2]
    have hh : (1 : ℝ) ≤ r q / (|q.1| / 2) :=
      (le_div_iff₀ (div_pos hU (by norm_num))).mpr (by simpa using (hG q hqp).1)
    simp only [bgDelta, hn]
    linarith
  have hEnergy : Real.log (gamma q / gamma (q.1, 0)) ≤
      10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0) := by
    calc
      _ ≤ 50 * gamma (q.1, 0) * (bgDelta r q * ((-Λ) * r q ^ 2)) :=
        hLog.2.2.trans (mul_le_mul_of_nonneg_left hMassBound (by positivity))
      _ ≤ 50 * gamma (q.1, 0) *
          ((200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1|) * ((-Λ) * |q.1| ^ 2)) := by
        have hr2le : r q ^ 2 ≤ |q.1| ^ 2 :=
          (sq_le_sq₀ (hG q hqp).2.1.le (abs_nonneg _)).mpr (hupper q hq)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hI.1 (mul_le_mul_of_nonneg_left hr2le hL.le)
          (mul_nonneg hL.le (sq_nonneg _)) (by positivity)
      _ = _ := by field_simp; ring
  have hKE : 10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0) ≤
      20000 * (-Λ) * |u0| * a0 * q.2 := by
    calc
      _ = (10000 * (-Λ) * q.2 * |q.1|) * (Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) := by ring
      _ ≤ (10000 * (-Λ) * q.2 * |u0|) * (2 * a0) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hLap.2
          (mul_nonneg (Real.exp_pos _).le hg0.le) (by positivity)
      _ = _ := by ring
  have hV := (le_div_iff₀ (by positivity : 0 < 40000 * (-Λ) * a0 * |u0|)).mp
    (hq.2.1.2.trans hwidth.2.2.2.2.1)
  have hSmall : 20000 * (-Λ) * |u0| * a0 * q.2 ≤ 1 / 2 := by nlinarith
  have hDuAbs : |partialU D r q| ≤ 1 := by
    have hpoint : ∀ v ∈ Icc 0 q.2, -partialV D (partialU D r) (q.1, v) ≤
        10000 * (-Λ) * |u0| * a0 := by
      intro v hv
      have hp := hseg v hv
      have hpp := hsegP v hv
      have hΩprod : Ω2 (q.1, v) ≤ (100 * gamma (q.1, 0)) * (100 * Real.exp (-b (q.1, 0))) := by
        have he : gamma (q.1, v) * partialV D r (q.1, v) = Ω2 (q.1, v) :=
          div_mul_cancel₀ _ (hreg _ hp).ne'
        rw [← he]
        exact mul_le_mul (A2 _ hpp) (A1 _ hpp) (hreg _ hp).le (by positivity)
      have hproduct : ((-Λ) / 2) * Ω2 (q.1, v) * r (q.1, v) ≤ 10000 * (-Λ) * |u0| * a0 := by
        calc
          _ ≤ ((-Λ) / 2) * ((100 * gamma (q.1, 0)) * (100 * Real.exp (-b (q.1, 0)))) * |q.1| := by
            gcongr
            · exact (hG _ hp).2.1.le
            · exact hupper _ hpp
          _ = (5000 * (-Λ) * |q.1|) * (Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) := by ring
          _ ≤ (5000 * (-Λ) * |u0|) * (2 * a0) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hLap.2
              (mul_nonneg (Real.exp_pos _).le hg0.le) (by positivity)
          _ = _ := by ring
      have hc := DoubleNull.partialU_partialV_comm
        (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r D) hs.2.1 hp (strip_mem_closure_interior hu0 hv1 hp)
      have hw := (hs.2.2.2.2.2.2 _ hp).2.1
      rw [← hc]
      linarith
    have htracec := hduvc.comp (continuous_const.prodMk continuous_id).continuousOn hseg
    have hi := intervalIntegral.integral_mono_on hq.2.1.1
      (htracec.neg.intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
      ((continuousOn_const (c := 10000 * (-Λ) * |u0| * a0)).intervalIntegrable_of_Icc
        (μ := volume) hq.2.1.1) hpoint
    have hFTC := Energy2.integral_partialV_segment hs.2.1 hdu1 (a := 0) (b := q.2) (u := q.1)
      (by simpa only [uIcc_of_le hq.2.1.1] using hseg)
    change (∫ v in 0..q.2, -partialV D (partialU D r) (q.1, v)) ≤
      ∫ v in 0..q.2, 10000 * (-Λ) * |u0| * a0 at hi
    rw [intervalIntegral.integral_neg, hFTC, normalized_incoming_du hv1.le hs hin hq.1] at hi
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    rw [abs_of_nonpos ((hG q hqp).2.2.1.trans (by norm_num))]
    nlinarith
  refine ⟨⟨(hG q hqp).1, hupper q hq⟩, ⟨?_, hDuAbs⟩,
    ⟨hEnergy.trans hKE, hSmall⟩, bg_gamma_comparison hgq hg0 hLog.1 ((hEnergy.trans hKE).trans hSmall), ?_⟩
  · rw [abs_of_nonpos ((hG q hqp).2.2.1.trans (by norm_num))]
    linarith [(hG q hqp).2.2.1]
  · rw [hLog.2.1]
    exact hEnergy

end CriticalCollapse.BpChainA
