module

public import CriticalCollapse.Proofs.Mgh1o297.CutoffFubini

@[expose] public section
namespace CriticalCollapse.Mgh1o297

open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290
open scoped ENNReal

section WeightedGeneratorTransport

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
  {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hd hρ₀ hm hDp hv ha2

/-- Along every generator `x ∈ Ioc r₀ (r (0, a))`, integrating the `r^(-σ)`-weighted
`MG-PSI-ID` identity with Jacobian `v = volumeForm` over `s ∈ [0, stopTime D r a u r₀ x]` yields
the cutoff generator transport identity. -/
lemma generator_weighted_transport_integrated (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {u r₀ σ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a)))
    {x : ℝ} (hx : x ∈ Ioc r₀ (r (0, a))) :
    have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := psi U w
    let g := partialV U ps
    let G := sourceG U gb X
    let b := stopTime D r a u r₀ x
    let y := fun s => generatorRadius hd hDp hv hu0 s x
    let v := fun s => volumeForm hd hDp hv hu0 s x
    let P_σ : ℝ × ℝ → ℝ := fun q => gb q * g q ^ 2 / q.2 ^ (1 + σ)
    let T_σ : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ (2 + σ)) * (2 * ps q * g q)
    let Rhs_σ : ℝ × ℝ → ℝ := fun q =>
      g q * G q / q.2 ^ σ + 3 / 2 * partialV U gb q * g q ^ 2 / q.2 ^ σ +
        |Λ| * gam q * q.2 ^ (2 - σ) * X q ^ 2 * ps q * g q
    g (b, y b) ^ 2 * y b ^ (-σ) * v b +
        ∫ s in (0 : ℝ)..b, v s * ((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s)) =
      g (0, x) ^ 2 * x ^ (-σ) + ∫ s in (0 : ℝ)..b, v s * Rhs_σ (s, y s) := by
  intro hu0 U w X gb gam ps g G b y v P_σ T_σ Rhs_σ
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hx0a : x ∈ Ioc 0 (r (0, a)) := ⟨hr₀.1.trans hx.1, hx.2⟩
  have hxI : x ∈ Icc 0 (r (0, a)) := ⟨hx0a.1.le, hx0a.2⟩
  obtain ⟨hb_mem, -, hb_lt_end_imp, hyes, -⟩ :=
    stopTime_cutoff_facts hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ |>.2 x hx
  have hy_ge_r0 : ∀ s ∈ Icc 0 b, r₀ ≤ y s := fun s hs => by
    obtain ⟨t, _, _, hy⟩ := hyes s hs; exact hy.1
  have hy_pos : ∀ s ∈ Icc 0 b, 0 < y s := fun s hs => hr₀.1.trans_le (hy_ge_r0 s hs)
  have hV := sliceInverse_spec hd hDp hv hu0 hxI
  set vx := sliceInverse r 0 a x
  have hb_lt_end : b < uB D r vx := by
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · have hsi_a : vx = a := (radius_slice_strictMono hd hDp hv hu0).injOn hV.1 ⟨ha.le, le_rfl⟩ hV.2
      rw [hsi_a]
      exact hb_mem.2.trans_lt (hm_uB ⟨hu_pos.le, hua.le⟩ ⟨ha.le, le_rfl⟩ hua)
    · exact hb_lt_end_imp hx_lt
  obtain ⟨hvx_mem, hsub_iv, hχc_t⟩ := incomingCurve_eq_generator hΛ hd ha hDp hv hx0a
  have himg_end : uB D r '' Ico 0 vx = Ico 0 (uB D r vx) := by
    have hsub_Icc : Icc 0 vx ⊆ Icc 0 a := Icc_subset_Icc_right hvx_mem.2
    have him := (uB_continuous hd hDp hΛ ha.le |>.mono hsub_Icc).image_Ico_of_strictMonoOn
      hvx_mem.1.le (hm_uB.mono hsub_Icc)
    rwa [hz_uB] at him
  have hχc_s : ∀ s ∈ Ico 0 (uB D r vx), incomingCurve D (deltaP a) r vx s = (s, y s) := by
    intro s hs
    rw [← himg_end] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact hχc_t t ht
  have hsub_gen : Ico 0 (uB D r vx) ⊆ generatorTimes hd hDp hv hu0 x hxI := by
    intro s hs
    rw [← himg_end] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hvx_eq : generatorV hd hDp hv hu0 x hxI = vx :=
      generatorV_eq_sliceInverse hd hDp hv hu0 hxI
    exact ⟨t, ⟨⟨ht.1, by rw [hvx_eq]; exact ht.2.le⟩, ht.2.trans_le hvx_mem.2⟩, rfl⟩
  have hsub_gen_Icc : Icc 0 b ⊆ generatorTimes hd hDp hv hu0 x hxI := fun s hs =>
    hsub_gen ⟨hs.1, hs.2.trans_lt hb_lt_end⟩
  have hχ_eq_chi : ∀ s (hsG : s ∈ generatorTimes hd hDp hv hu0 x hxI),
      chi hd hDp hv hu0 x hxI s hsG = (s, y s) := fun s hsG =>
    Prod.ext rfl (generatorRadius_chi hd hΛ hDp hv hu0 hxI hsG).symm
  -- Continuity of `(s, y s)` and `v s` on `Icc 0 b`
  have hT_cont : ContinuousOn (fun s => (s, y s)) (Icc 0 b) := by
    refine continuousOn_id.prodMk ?_
    have hc_rad : ContinuousOn (fun s => (incomingCurve D (deltaP a) r vx s).2) (Icc 0 b) := by
      have hst := (Mgp282.straightening_regular hΛ hd hDp (deltaP_past (R := R)) hv).2.2.2.1
      have hsub_V : MapsTo (fun s => (s, vx)) (Icc 0 b) (timeLabelMap D r '' (deltaP a \ centerLine)) :=
        fun s hs => hsub_iv ⟨hs.1, hs.2.trans_lt hb_lt_end⟩
      exact (hst.continuousOn.snd.comp (continuousOn_id.prodMk continuousOn_const) hsub_V)
    refine hc_rad.congr fun s hs => ?_
    dsimp only
    rw [hχc_s s ⟨hs.1, hs.2.trans_lt hb_lt_end⟩]
  have hv_cont : ContinuousOn v (Icc 0 b) := fun s hs =>
    (volumeForm_hasDeriv hd hΛ hDp hv hu0 hxI (hsub_gen_Icc hs)).continuousWithinAt.mono hsub_gen_Icc
  have hmaps_cb : MapsTo (fun s => (s, y s)) (Icc 0 b) (cutoffBondi D r a u r₀) := fun s hs => hyes s hs
  have hCf := cutoff_fields_continuousOn hΛ hd hDp hv hf hu_pos.le hua hr₀.1 (σ := σ)
  have hg2_cont : ContinuousOn (fun s => g (s, y s) ^ 2 * y s ^ (-σ) * v s) (Icc 0 b) :=
    (hCf.2.2.2.2.2.2.2.2.2.2.2.comp hT_cont hmaps_cb).mul hv_cont
  have hP_cont : ContinuousOn (fun s => P_σ (s, y s)) (Icc 0 b) :=
    hCf.2.2.2.2.2.2.2.2.1.comp hT_cont hmaps_cb
  have hT_cont' : ContinuousOn (fun s => T_σ (s, y s)) (Icc 0 b) :=
    hCf.2.2.2.2.2.2.2.2.2.1.comp hT_cont hmaps_cb
  have hR_cont : ContinuousOn (fun s => Rhs_σ (s, y s)) (Icc 0 b) :=
    hCf.2.2.2.2.2.2.2.2.2.2.1.comp hT_cont hmaps_cb
  have hPT_i : IntervalIntegrable (fun s => v s * ((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s)))
      volume 0 b :=
    (hv_cont.mul ((continuousOn_const.mul hP_cont).sub hT_cont')).intervalIntegrable_of_Icc hb_mem.1.le
  have hR_i : IntervalIntegrable (fun s => v s * Rhs_σ (s, y s)) volume 0 b :=
    (hv_cont.mul hR_cont).intervalIntegrable_of_Icc hb_mem.1.le
  have hD_i : IntervalIntegrable (fun s => v s * (-((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s)) +
      Rhs_σ (s, y s))) volume 0 b :=
    (hv_cont.mul (((continuousOn_const.mul hP_cont).sub hT_cont').neg.add hR_cont)).intervalIntegrable_of_Icc
      hb_mem.1.le
  -- Pointwise derivative on `Ioo 0 b`
  have hderiv : ∀ s ∈ Ioo 0 b,
      HasDerivAt (fun t => g (t, y t) ^ 2 * y t ^ (-σ) * v t)
        (v s * (-((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s)) + Rhs_σ (s, y s))) s := by
    intro s hs
    have hsI : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le⟩
    have hIco_nhds : Ico 0 (uB D r vx) ∈ 𝓝 s := Ico_mem_nhds hs.1 (hs.2.trans hb_lt_end)
    set S := deltaP a \ centerLine
    set Uoff := BondiS210.bondiImage D r S
    set wOff := BondiS210.bondiW D r φ S
    set XOff := BondiS210.bondiX D r φ S
    set gbOff := BondiS210.bondiGamBar D r S
    set gamOff := BondiS210.bondiGam D Ω r S
    set psOff := psi Uoff wOff
    set gOff := partialV Uoff psOff
    set GOff := sourceG Uoff gbOff XOff
    have hs_iv : s ∈ incomingTimes D (deltaP a) r vx := hsub_iv ⟨hs.1.le, hs.2.trans hb_lt_end⟩
    have hχc_tan := (incomingCurve_tangent hΛ hd hDp (deltaP_past (R := R)) hv
      (Mixed204.deltaT_uniqueDiffOn ha) vx s hs_iv).hasDerivAt (mem_of_superset hIco_nhds hsub_iv)
    have hχc_y_deriv : HasDerivAt (fun t => (incomingCurve D (deltaP a) r vx t).2)
        (-gbOff (incomingCurve D (deltaP a) r vx s) / 2) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hχc_tan
    have hyeq : (fun t => (incomingCurve D (deltaP a) r vx t).2) =ᶠ[𝓝 s] y := by
      filter_upwards [hIco_nhds] with t ht
      rw [hχc_s t ht]
    have hχs : incomingCurve D (deltaP a) r vx s = (s, y s) :=
      hχc_s s ⟨hs.1.le, hs.2.trans hb_lt_end⟩
    have hs_off : (s, y s) ∈ Uoff :=
      cutoffBondi_subset_sdiff hd hDp hv hu_pos.le hua hr₀.1 (hyes s hsI)
    have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hs_off
    have hbrW := bondiW_sdiff_fields hΛ hd ha hDp hv hs_off
    have hG_sdiff := (bondiG_sdiff_fields hΛ hd hDp hv hf ha).1 _ hs_off
    have hy_deriv : HasDerivAt y (-gb (s, y s) / 2) s := by
      have h1 := hχc_y_deriv.congr_of_eventuallyEq hyeq.symm
      dsimp only [gbOff] at h1
      rwa [hχs, hbr.2.1] at h1
    have hy_pow_deriv : HasDerivAt (fun t => y t ^ (-σ))
        ((-σ) * y s ^ (-σ - 1) * (-gb (s, y s) / 2)) s := by
      convert (hy_deriv.rpow_const (Or.inl (hy_pos s hsI).ne')) using 1
      ring
    have hg_off_deriv := (mgPsiId hΛ hd hf hDp (deltaP_past (R := R)) hv (Mixed204.deltaT_uniqueDiffOn ha)
      vx s hs_iv).hasDerivAt (mem_of_superset hIco_nhds hsub_iv)
    have hgeq : (fun t => gOff (incomingCurve D (deltaP a) r vx t)) =ᶠ[𝓝 s] (fun t => g (t, y t)) := by
      filter_upwards [hIco_nhds] with t ht
      rw [hχc_s t ht]
      have ht_off : (t, y t) ∈ Uoff := by
        rw [← hχc_s t ht]
        exact (Mgp282.straightening_regular hΛ hd hDp (deltaP_past (R := R)) hv).1.mapsTo (hsub_iv ht)
      exact (bondiW_sdiff_fields hΛ hd ha hDp hv ht_off).2.2.2
    have hg_deriv : HasDerivAt (fun t => g (t, y t))
        ((G (s, y s) - gb (s, y s) / y s * g (s, y s) +
          (3 * gb (s, y s) / (4 * y s ^ 2)) * ps (s, y s) +
          2 * partialV U gb (s, y s) * g (s, y s) +
          |Λ| * gam (s, y s) * y s ^ 2 * X (s, y s) ^ 2 * ps (s, y s)) / 2) s := by
      have h1 := hg_off_deriv.congr_of_eventuallyEq hgeq.symm
      convert h1 using 1
      rw [hχs, hG_sdiff, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.2.1, hbrW.2.2.1, hbrW.2.2.2]
    have hg2_deriv : HasDerivAt (fun t => g (t, y t) ^ 2)
        (2 * g (s, y s) * ((G (s, y s) - gb (s, y s) / y s * g (s, y s) +
          (3 * gb (s, y s) / (4 * y s ^ 2)) * ps (s, y s) +
          2 * partialV U gb (s, y s) * g (s, y s) +
          |Λ| * gam (s, y s) * y s ^ 2 * X (s, y s) ^ 2 * ps (s, y s)) / 2)) s := by
      convert hg_deriv.pow 2 using 1
      ring
    have hsG : s ∈ generatorTimes hd hDp hv hu0 x hxI := hsub_gen ⟨hs.1.le, hs.2.trans hb_lt_end⟩
    have hv_deriv : HasDerivAt v (-(1 / 2) * partialV U gb (s, y s) * v s) s := by
      have hvd := (volumeForm_hasDeriv hd hΛ hDp hv hu0 hxI hsG).hasDerivAt
        (mem_of_superset hIco_nhds hsub_gen)
      rwa [hχ_eq_chi s hsG] at hvd
    have hprod := (hg2_deriv.mul hy_pow_deriv).mul hv_deriv
    convert hprod using 1
    have hy0 := hy_pos s hsI
    have hpm1 : y s ^ (-σ - 1) = (y s ^ (1 + σ))⁻¹ := by
      rw [← Real.rpow_neg hy0.le (1 + σ)]; congr 1; ring
    have hps0 : y s ^ (-σ) = (y s ^ σ)⁻¹ := Real.rpow_neg hy0.le σ
    have hp1 : (y s)⁻¹ * (y s ^ σ)⁻¹ = (y s ^ (1 + σ))⁻¹ := by
      exact (by rw [Real.rpow_add hy0, Real.rpow_one, mul_inv] :
        (y s ^ (1 + σ))⁻¹ = (y s)⁻¹ * (y s ^ σ)⁻¹).symm
    have hp2 : (y s ^ 2)⁻¹ * (y s ^ σ)⁻¹ = (y s ^ (2 + σ))⁻¹ := by
      exact (by rw [show (2 + σ : ℝ) = ((2 : ℕ) : ℝ) + σ by norm_num, Real.rpow_add hy0,
        Real.rpow_natCast, mul_inv] : (y s ^ (2 + σ))⁻¹ = (y s ^ 2)⁻¹ * (y s ^ σ)⁻¹).symm
    have h2r : y s ^ 2 = y s ^ (2 : ℝ) := (Real.rpow_natCast (y s) 2).symm
    have hps2 : y s ^ 2 * (y s ^ σ)⁻¹ = y s ^ (2 - σ) := by
      rw [h2r, ← Real.rpow_neg hy0.le σ, ← Real.rpow_add hy0, ← sub_eq_add_neg]
    calc v s * (-((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s)) + Rhs_σ (s, y s))
        = v s * (-(1 - σ / 2) * (gb (s, y s) * g (s, y s) ^ 2 * (y s ^ (1 + σ))⁻¹) +
            (3 * gb (s, y s) * 8⁻¹ * (y s ^ (2 + σ))⁻¹ * (2 * ps (s, y s) * g (s, y s))) +
            (g (s, y s) * G (s, y s) * (y s ^ σ)⁻¹ +
              3 / 2 * partialV U gb (s, y s) * g (s, y s) ^ 2 * (y s ^ σ)⁻¹ +
              |Λ| * gam (s, y s) * y s ^ (2 - σ) * X (s, y s) ^ 2 * ps (s, y s) * g (s, y s))) := by
          dsimp only [P_σ, T_σ, Rhs_σ]
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = v s * (-(1 - σ / 2) * (gb (s, y s) * g (s, y s) ^ 2 * ((y s)⁻¹ * (y s ^ σ)⁻¹)) +
            (3 * gb (s, y s) * 8⁻¹ * ((y s ^ 2)⁻¹ * (y s ^ σ)⁻¹) * (2 * ps (s, y s) * g (s, y s))) +
            (g (s, y s) * G (s, y s) * (y s ^ σ)⁻¹ +
              3 / 2 * partialV U gb (s, y s) * g (s, y s) ^ 2 * (y s ^ σ)⁻¹ +
              |Λ| * gam (s, y s) * (y s ^ 2 * (y s ^ σ)⁻¹) * X (s, y s) ^ 2 * ps (s, y s) * g (s, y s))) := by
          rw [hp1, hp2, hps2]
      _ = (2 * g (s, y s) * ((G (s, y s) - gb (s, y s) / y s * g (s, y s) +
              (3 * gb (s, y s) / (4 * y s ^ 2)) * ps (s, y s) +
              2 * partialV U gb (s, y s) * g (s, y s) +
              |Λ| * gam (s, y s) * y s ^ 2 * X (s, y s) ^ 2 * ps (s, y s)) / 2) * y s ^ (-σ) +
            g (s, y s) ^ 2 * (-σ * y s ^ (-σ - 1) * (-gb (s, y s) / 2))) * v s +
            g (s, y s) ^ 2 * y s ^ (-σ) * (-(1 / 2) * partialV U gb (s, y s) * v s) := by
          rw [hps0, hpm1, ← hp1]
          simp only [div_eq_mul_inv, mul_inv]
          ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_mem.1.le hg2_cont hderiv hD_i
  have hsub_int : (∫ s in (0 : ℝ)..b, v s * (-((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s)) +
      Rhs_σ (s, y s))) =
      -(∫ s in (0 : ℝ)..b, v s * ((1 - σ / 2) * P_σ (s, y s) - T_σ (s, y s))) +
        ∫ s in (0 : ℝ)..b, v s * Rhs_σ (s, y s) := by
    rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hR_i hPT_i]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have hy0_val : y 0 = x := by
    dsimp only [y]
    have hz : r (0, 0) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu0 ⟨le_rfl, ha.le⟩)).2.mpr rfl
    rw [generatorRadius_eq' hd hΛ hDp hv hu0 hz_uB.symm hu0 (by rw [hz]; exact hxI), hV.2]
  have hv0_val : v 0 = 1 := by
    dsimp only [v]
    have hz : r (0, 0) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu0 ⟨le_rfl, ha.le⟩)).2.mpr rfl
    rw [volumeForm_eq' hd hΛ hDp hv hu0 hz_uB.symm hu0 (by rw [hz]; exact hxI),
      div_self (hv _ (mem_deltaP_iff.mpr ⟨le_rfl, hV.1.1, hV.1.2, ha⟩)).ne']
  rw [hsub_int, hy0_val, hv0_val, mul_one] at hFTC
  linarith only [hFTC]

/-- Inner boundary change-of-variables (`r₀ ≤ x ≤ xCut(u_B(u))` via `x = xCut(s)`):
the top arrival term at `r = r₀` yields `(1/2) ∫₀^{u_B(u)} γ̄(s, r₀) r₀^{-σ} (∂_r Ψ(s, r₀))² ds`. -/
lemma inner_boundary_flux_eq (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {u r₀ σ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let g := partialV U (psi U (bondiW D r φ a))
    let sU := uB D r u
    let rCrit := xCut D r a r₀ sU
    ∫ x in r₀..rCrit,
      g (stopTime D r a u r₀ x, generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x) ^ 2 *
        generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x ^ (-σ) *
        volumeForm hd hDp hv hu0 (stopTime D r a u r₀ x) x =
      (1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2 := by
  intro hu0 U gb g sU rCrit
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hsU_pos : 0 < sU := by
    rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have hru_le : r (u, a) ≤ r (0, a) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 (t := u) ⟨hu_pos.le, hua⟩ hua.le le_rfl
  obtain ⟨hx0, hrc_mem, -, hmono_x, hcont_x, -, hx_deriv⟩ :=
    xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hrc_gt : r₀ < rCrit := by
    rcases hrc_mem with ⟨h, _⟩ | h
    · exact h
    · rw [mem_singleton_iff] at h
      have := radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 le_rfl hu_pos hua.le le_rfl hua
      linarith [hr₀.2, this, h]
  have hrc_le : rCrit ≤ r (0, a) := by
    rcases hrc_mem with ⟨_, h⟩ | h
    · exact h.le
    · rw [mem_singleton_iff] at h; exact h.le
  obtain ⟨himg_x, hs_mem, -, -, -, hs_cont, hs_left⟩ :=
    sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  let fn : ℝ → ℝ := fun x =>
    g (sCut D r a u r₀ x, r₀) ^ 2 * r₀ ^ (-σ) * volumeForm hd hDp hv hu0 (sCut D r a u r₀ x) x
  have hlhs_congr : (∫ x in r₀..rCrit,
      g (stopTime D r a u r₀ x, generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x) ^ 2 *
        generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x ^ (-σ) *
        volumeForm hd hDp hv hu0 (stopTime D r a u r₀ x) x) =
      ∫ x in r₀..rCrit, fn x := by
    refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
    rw [uIoo_of_le hrc_gt.le] at hx
    have hstop : stopTime D r a u r₀ x = sCut D r a u r₀ x := by
      dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h => False.elim (h hx.2.le)
    rw [hstop, (hs_mem x ⟨hx.1.le, hx.2.le⟩).2.2]
  rw [hlhs_congr]
  have hCf := cutoff_fields_continuousOn hΛ hd hDp hv hf hu_pos.le hua hr₀.1 (σ := σ)
  have hmaps_sc : MapsTo (fun x => (sCut D r a u r₀ x, r₀)) (Icc r₀ rCrit) (cutoffBondi D r a u r₀) := by
    intro x hx
    have hs := (hs_mem x hx).1
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua (by rwa [hz_uB])
    exact ⟨t, ht, hts.symm, ⟨le_rfl, hr₀.2.trans (radius_decreasing hd hΛ hDp hv
      ⟨ht.1, ht.2.trans_lt hua⟩ hρ₀ hm ha2 (t := u) ⟨ht.2, hua⟩ hua.le le_rfl)⟩⟩
  have hmaps_om : MapsTo (fun x => (x, sCut D r a u r₀ x)) (Icc r₀ rCrit) (cutoffOm D r a u r₀) := by
    intro x hx
    have hs := (hs_mem x hx).1
    have hstop : stopTime D r a u r₀ x = sCut D r a u r₀ x := by
      dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h => False.elim (h hx.2)
    exact ⟨⟨⟨hx.1, hx.2.trans hrc_le⟩, hs⟩, hstop.symm.le⟩
  obtain ⟨-, -, hmap_om, hvol_cont_om, hvol_nn⟩ := cutoff_om_data hΛ hd hρ₀ hm hDp hv ha2
    hu_pos hua hr₀ hu0 (continuousOn_const (c := (1 : ℝ)))
  have hvol_cont : ContinuousOn (fun x => volumeForm hd hDp hv hu0 (sCut D r a u r₀ x) x) (Icc r₀ rCrit) := by
    refine (hvol_cont_om.comp (continuousOn_id.prodMk hs_cont) hmaps_om).congr fun x _ => ?_
    simp [one_mul]
  have hfn_cont : ContinuousOn fn (Icc r₀ rCrit) :=
    (((hCf.2.2.2.2.2.2.1.comp (hs_cont.prodMk continuousOn_const) hmaps_sc).pow 2).mul
      continuousOn_const).mul hvol_cont
  let f' : ℝ → ℝ := fun s =>
    1 / 2 * gb (s, r₀) / volumeForm hd hDp hv hu0 s (xCut D r a r₀ s)
  have hf_deriv : ∀ s ∈ Ioo (min 0 sU) (max 0 sU),
      HasDerivWithinAt (xCut D r a r₀) (f' s) (Ioi s) s := by
    intro s hs
    rw [min_eq_left hsU_pos.le, max_eq_right hsU_pos.le] at hs
    have hs' : s ∈ Icc (uB D r 0) (uB D r u) := by rw [hz_uB]; exact ⟨hs.1.le, hs.2.le⟩
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua hs'
    have ht_pos : 0 < t := by
      apply lt_of_le_of_ne ht.1
      intro h0
      rw [← h0, hz_uB] at hts
      exact hs.1.ne hts
    have ht_lt : t < u := by
      apply lt_of_le_of_ne ht.2
      intro hu_eq
      rw [hu_eq] at hts
      exact hs.2.ne hts.symm
    rw [← hts]
    exact (hx_deriv t ⟨ht_pos, ht_lt⟩).hasDerivWithinAt
  have hprod_cont : ContinuousOn (fun s => fn (xCut D r a r₀ s) * f' s) (Icc 0 sU) := by
    have hmaps_s : MapsTo (fun s => (s, r₀)) (Icc 0 sU) (cutoffBondi D r a u r₀) := by
      intro s hs
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua (by rwa [hz_uB])
      exact ⟨t, ht, hts.symm, ⟨le_rfl, hr₀.2.trans (radius_decreasing hd hΛ hDp hv
        ⟨ht.1, ht.2.trans_lt hua⟩ hρ₀ hm ha2 (t := u) ⟨ht.2, hua⟩ hua.le le_rfl)⟩⟩
    have htarget : ContinuousOn (fun s => 1 / 2 * (gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2)) (Icc 0 sU) :=
      continuousOn_const.mul (((hCf.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps_s).mul
        continuousOn_const).mul ((hCf.2.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
          hmaps_s).pow 2))
    refine htarget.congr fun s hs => ?_
    have hx_om : (xCut D r a r₀ s, s) ∈ cutoffOm D r a u r₀ := by
      have hxc := himg_x ▸ mem_image_of_mem (xCut D r a r₀) hs
      have hst : stopTime D r a u r₀ (xCut D r a r₀ s) = s := by
        dsimp only [stopTime]; rw [ite_eq_left_iff.mpr fun h => False.elim (h hxc.2), hs_left s hs]
      exact ⟨⟨⟨hxc.1, hxc.2.trans hrc_le⟩, hs⟩, hst.symm.le⟩
    obtain ⟨t, ht, hts, -, hrt, hp1, hp2, -⟩ := hmap_om _ hx_om
    have hvol_pos : 0 < volumeForm hd hDp hv hu0 s (xCut D r a r₀ s) := by
      dsimp only at hts hrt
      rw [volumeForm_eq' hd hΛ hDp hv hu0 hts.symm ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨hrt, (himg_x ▸ mem_image_of_mem _ hs).2.trans hrc_le⟩]
      exact div_pos (hv _ hp1) (hv _ hp2)
    have hvn := hvol_pos.ne'
    dsimp only [fn, f']
    rw [hs_left s hs]
    field_simp
  have hcov := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := sU)
    (f := xCut D r a r₀) (f' := f') (g := fn)
    (by rw [uIcc_of_le hsU_pos.le]; exact hcont_x)
    hf_deriv
    (by
      rw [min_eq_left hsU_pos.le, max_eq_right hsU_pos.le]
      exact hfn_cont.mono (himg_x ▸ image_mono Ioo_subset_Icc_self))
    (by rw [uIcc_of_le hsU_pos.le, himg_x]; exact hfn_cont.integrableOn_Icc)
    (by rw [uIcc_of_le hsU_pos.le]; exact hprod_cont.integrableOn_Icc)
  rw [hx0] at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hsU_pos.le] at hs
  have hxc := himg_x ▸ mem_image_of_mem (xCut D r a r₀) hs
  have hst : stopTime D r a u r₀ (xCut D r a r₀ s) = s := by
    dsimp only [stopTime]; rw [ite_eq_left_iff.mpr fun h => False.elim (h hxc.2), hs_left s hs]
  obtain ⟨t, ht, hts, -, hrt, hp1, hp2, -⟩ := hmap_om (xCut D r a r₀ s, s)
    ⟨⟨⟨hxc.1, hxc.2.trans hrc_le⟩, hs⟩, hst.symm.le⟩
  have hvol_pos : 0 < volumeForm hd hDp hv hu0 s (xCut D r a r₀ s) := by
    dsimp only at hts hrt
    rw [volumeForm_eq' hd hΛ hDp hv hu0 hts.symm ⟨ht.1, ht.2.trans_lt hua⟩ ⟨hrt, hxc.2.trans hrc_le⟩]
    exact div_pos (hv _ hp1) (hv _ hp2)
  have hvn := hvol_pos.ne'
  dsimp only [Function.comp_apply, fn, f']
  rw [hs_left s hs]
  field_simp

/-- Outer slice change-of-variables (`xCut(u_B(u)) ≤ x ≤ r(0, a)`):
the generators hitting `u' = u` recover the `r₀`-truncated `s = u_B(u)` slice integral
`∫_{r₀}^{r(u, a)} y^{-σ} (∂_r Ψ(u_B(u), y))² dy`. -/
lemma outer_slice_eq (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {u r₀ σ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
    let U := bondiImage D r a
    let g := partialV U (psi U (bondiW D r φ a))
    let sU := uB D r u
    let rCrit := xCut D r a r₀ sU
    ∫ x in rCrit..(r (0, a)),
      g (stopTime D r a u r₀ x, generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x) ^ 2 *
        generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x ^ (-σ) *
        volumeForm hd hDp hv hu0 (stopTime D r a u r₀ x) x =
      ∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ) := by
  intro hu0 U g sU rCrit
  have ha : 0 < a := hu_pos.trans hua
  obtain ⟨-, hrc_mem, hrc_lt_iff, -, -, hx_eq, -⟩ :=
    xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hrc_le : rCrit ≤ r (0, a) := by
    rcases hrc_mem with ⟨_, h⟩ | h
    · exact h.le
    · rw [mem_singleton_iff] at h; exact h.le
  rcases eq_or_lt_of_le hrc_le with heq | hrc_lt
  · have hr₀_eq : r₀ = r (u, a) := by
      by_contra hne
      have hlt : r₀ < r (u, a) := lt_of_le_of_ne hr₀.2 hne
      exact (hrc_lt_iff hlt).ne heq
    rw [heq, hr₀_eq, intervalIntegral.integral_same, intervalIntegral.integral_same]
  · obtain ⟨-, hs_mem, -, -, -, -, hs_left⟩ := sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
    let hfn : ℝ → ℝ := fun y => g (sU, y) ^ 2 * y ^ (-σ)
    have hlhs_congr : (∫ x in rCrit..(r (0, a)),
        g (stopTime D r a u r₀ x, generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x) ^ 2 *
          generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x ^ (-σ) *
          volumeForm hd hDp hv hu0 (stopTime D r a u r₀ x) x) =
        ∫ x in rCrit..(r (0, a)),
          hfn (generatorRadius hd hDp hv hu0 sU x) * volumeForm hd hDp hv hu0 sU x := by
      refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
      rw [uIoo_of_le hrc_lt.le] at hx
      have hstop : stopTime D r a u r₀ x = sU := by
        dsimp only [stopTime]; exact ite_eq_right_iff.mpr fun h => False.elim (hx.1.not_ge h)
      rw [hstop]
    rw [hlhs_congr]
    have hvu := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩
    have hru_crit : r (0, u) ≤ rCrit := by
      change r (0, u) ≤ xCut D r a r₀ (uB D r u)
      rw [hx_eq u ⟨hu_pos.le, le_rfl⟩]
      exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨hu_pos.le, hua.le⟩
        ⟨hu_pos.le.trans hvu.1.1.le, hvu.1.2⟩ hvu.1.1.le
    have hsub : Icc rCrit (r (0, a)) ⊆ Icc (r (0, u)) (r (0, a)) := Icc_subset_Icc_left hru_crit
    have huI : u ∈ Ico 0 a := ⟨hu_pos.le, hua⟩
    have hfc : ContinuousOn (generatorRadius hd hDp hv hu0 sU) (Icc rCrit (r (0, a))) :=
      (generatorRadius_continuousOn hd hΛ hDp hv hu0 huI).mono hsub
    have hvc : ContinuousOn (volumeForm hd hDp hv hu0 sU) (Icc rCrit (r (0, a))) :=
      (volumeForm_continuousOn hd hΛ hDp hv hu0 huI).mono hsub
    have hmono : MonotoneOn (generatorRadius hd hDp hv hu0 sU) (Icc rCrit (r (0, a))) :=
      (generatorRadius_monotone hd hΛ hDp hv hu0 huI).mono hsub
    have hgen_crit : generatorRadius hd hDp hv hu0 sU rCrit = r₀ := by
      have hs := hs_left sU ⟨by
        have hz : uB D r 0 = 0 := by simp [uB]
        rw [← hz]
        exact (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos.le, le_rfl⟩
      have hrc_gt : r₀ < rCrit := by
        rcases hrc_mem with ⟨h, _⟩ | h
        · exact h
        · rw [mem_singleton_iff] at h
          have := radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 le_rfl hu_pos hua.le le_rfl hua
          linarith [hr₀.2, this, h]
      have hmem := (hs_mem rCrit ⟨hrc_gt.le, le_rfl⟩).2.2
      rwa [hs] at hmem
    have hgen_0a : generatorRadius hd hDp hv hu0 sU (r (0, a)) = r (u, a) := by
      have hr0a_pos := outer_radius_pos hd hDp hv hu0
      have hV0a := sliceInverse_spec hd hDp hv hu0 ⟨hr0a_pos.le, le_rfl⟩
      have hsi_a : sliceInverse r 0 a (r (0, a)) = a :=
        (radius_slice_strictMono hd hDp hv hu0).injOn hV0a.1 ⟨ha.le, le_rfl⟩ hV0a.2
      have hru_le : r (0, u) ≤ r (0, a) :=
        (radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨hu_pos.le, hua.le⟩ ⟨ha.le, le_rfl⟩ hua.le
      rw [generatorRadius_eq hd hΛ hDp hv hu0 huI ⟨hru_le, le_rfl⟩, hsi_a]
    have himg : generatorRadius hd hDp hv hu0 sU '' Icc rCrit (r (0, a)) ⊆ Icc r₀ (r (u, a)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hgen_crit ▸ hmono ⟨le_rfl, hrc_lt.le⟩ hx hx.1, hgen_0a ▸ hmono hx ⟨hrc_lt.le, le_rfl⟩ hx.2⟩
    have hCf := cutoff_fields_continuousOn hΛ hd hDp hv hf hu_pos.le hua hr₀.1 (σ := σ)
    have hmaps_y : MapsTo (fun y => (sU, y)) (Icc r₀ (r (u, a))) (cutoffBondi D r a u r₀) :=
      fun y hy => ⟨u, ⟨hu_pos.le, le_rfl⟩, rfl, hy⟩
    have hfn_c : ContinuousOn hfn (Icc r₀ (r (u, a))) :=
      hCf.2.2.2.2.2.2.2.2.2.2.2.comp (continuousOn_const.prodMk continuousOn_id) hmaps_y
    have hf_deriv : ∀ x ∈ Ioo (min rCrit (r (0, a))) (max rCrit (r (0, a))),
        HasDerivWithinAt (generatorRadius hd hDp hv hu0 sU) (volumeForm hd hDp hv hu0 sU x)
          (Ioi x) x := by
      intro x hx
      rw [min_eq_left hrc_lt.le, max_eq_right hrc_lt.le] at hx
      have hx' : x ∈ Icc (r (0, u)) (r (0, a)) := hsub ⟨hx.1.le, hx.2.le⟩
      have hd1 := generatorRadius_hasDeriv hd hΛ hDp hv hu0 huI hx'
      rw [← volumeForm_eq hd hΛ hDp hv hu0 huI hx'] at hd1
      have hnhd : Icc (r (0, u)) (r (0, a)) ∈ 𝓝 x :=
        Icc_mem_nhds (hru_crit.trans_lt hx.1) hx.2
      exact (hd1.hasDerivAt hnhd).hasDerivWithinAt
    have hcov := intervalIntegral.integral_comp_mul_deriv''' (a := rCrit) (b := r (0, a))
      (f := generatorRadius hd hDp hv hu0 sU) (f' := volumeForm hd hDp hv hu0 sU) (g := hfn)
      (by rw [uIcc_of_le hrc_lt.le]; exact hfc)
      hf_deriv
      (hfn_c.mono (himg.trans' (image_mono (by rw [min_eq_left hrc_lt.le, max_eq_right hrc_lt.le]; exact Ioo_subset_Icc_self))))
      (by
        rw [uIcc_of_le hrc_lt.le]
        exact (hfn_c.mono himg).integrableOn_compact (isCompact_Icc.image_of_continuousOn hfc))
      (by
        rw [uIcc_of_le hrc_lt.le]
        exact ((hfn_c.comp hfc fun x hx => himg ⟨x, hx, rfl⟩).mul hvc).integrableOn_Icc)
    rw [hgen_crit, hgen_0a] at hcov
    exact hcov

/-- Full cutoff energy-transport identity on `𝒟^{r₀}(u)` (`0 < u < a`, `r₀ ∈ (0, r(u, a)]`):
`S_{r₀,σ}(u) + (1/2) ∫₀^{u_B(u)} γ̄(s, r₀) r₀^{-σ} (∂_r Ψ(s, r₀))² ds`
`  + ∫₀^{u_B(u)} ∫_{r₀}^{r(T s, a)} ((1 - σ/2) P_σ - T_σ) dy ds`
`= S_{r₀,σ}(0) + ∫₀^{u_B(u)} ∫_{r₀}^{r(T s, a)} Rhs_σ dy ds`. -/
theorem cutoff_transport_identity (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {u r₀ σ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := psi U w
    let g := partialV U ps
    let G := sourceG U gb X
    let sU := uB D r u
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let P_σ : ℝ × ℝ → ℝ := fun q => gb q * g q ^ 2 / q.2 ^ (1 + σ)
    let T_σ : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ (2 + σ)) * (2 * ps q * g q)
    let Rhs_σ : ℝ × ℝ → ℝ := fun q =>
      g q * G q / q.2 ^ σ + 3 / 2 * partialV U gb q * g q ^ 2 / q.2 ^ σ +
        |Λ| * gam q * q.2 ^ (2 - σ) * X q ^ 2 * ps q * g q
    (∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ)) +
        ((1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) +
        ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), ((1 - σ / 2) * P_σ (s, y) - T_σ (s, y)) =
      (∫ y in r₀..(r (0, a)), g (0, y) ^ 2 * y ^ (-σ)) +
        ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Rhs_σ (s, y) := by
  intro U w X gb gam ps g G sU T P_σ T_σ Rhs_σ
  have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
  have ha : 0 < a := hu_pos.trans hua
  have hru_le : r (u, a) ≤ r (0, a) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 (t := u) ⟨hu_pos.le, hua⟩ hua.le le_rfl
  have hr0_le : r₀ ≤ r (0, a) := hr₀.2.trans hru_le
  have hCf := cutoff_fields_continuousOn hΛ hd hDp hv hf hu_pos.le hua hr₀.1 (σ := σ)
  have hPT_c : ContinuousOn (fun q => (1 - σ / 2) * P_σ q - T_σ q) (cutoffBondi D r a u r₀) :=
    (continuousOn_const.mul hCf.2.2.2.2.2.2.2.2.1).sub hCf.2.2.2.2.2.2.2.2.2.1
  have hR_c : ContinuousOn Rhs_σ (cutoffBondi D r a u r₀) := hCf.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hi_PT, hfub_PT⟩ := fubini_cutoff_signed hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hPT_c
  obtain ⟨hi_R, hfub_R⟩ := fubini_cutoff_signed hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hR_c
  let fTop : ℝ → ℝ := fun x =>
    g (stopTime D r a u r₀ x, generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x) ^ 2 *
      generatorRadius hd hDp hv hu0 (stopTime D r a u r₀ x) x ^ (-σ) *
      volumeForm hd hDp hv hu0 (stopTime D r a u r₀ x) x
  let fBot : ℝ → ℝ := fun x => g (0, x) ^ 2 * x ^ (-σ)
  obtain ⟨-, hrc_mem, -, -, -, -, -⟩ := xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  set rCrit := xCut D r a r₀ sU
  have hrc_gt : r₀ < rCrit := by
    rcases hrc_mem with ⟨h, _⟩ | h
    · exact h
    · rw [mem_singleton_iff] at h
      have := radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 le_rfl hu_pos hua.le le_rfl hua
      linarith [hr₀.2, this, h]
  have hrc_le : rCrit ≤ r (0, a) := by
    rcases hrc_mem with ⟨_, h⟩ | h
    · exact h.le
    · rw [mem_singleton_iff] at h; exact h.le
  -- `fTop` is `IntervalIntegrable` on `r₀..rCrit` and `rCrit..r(0, a)`
  have htop_inner := inner_boundary_flux_eq hΛ hd hρ₀ hm hDp hv ha2 hf hu_pos hua hr₀ (σ := σ)
  have htop_outer := outer_slice_eq hΛ hd hρ₀ hm hDp hv ha2 hf hu_pos hua hr₀ (σ := σ)
  -- `fBot` is `IntervalIntegrable` on `r₀..r(0, a)`
  have hbot_maps : MapsTo (fun y => (0, y)) (Icc r₀ (r (0, a))) (cutoffBondi D r a u r₀) :=
    fun y hy => ⟨0, ⟨le_rfl, hu_pos.le⟩, by simp [uB], hy⟩
  have hi_bot : IntervalIntegrable fBot volume r₀ (r (0, a)) :=
    (hCf.2.2.2.2.2.2.2.2.2.2.2.comp (continuousOn_const.prodMk continuousOn_id) hbot_maps).intervalIntegrable_of_Icc
      hr0_le
  -- Check `IntervalIntegrable fTop` on both subintervals from equality? No, prove it via `congr` cleanly:
  have hi_top1 : IntervalIntegrable fTop volume r₀ rCrit := by
    obtain ⟨himg_x, hs_mem, -, -, -, hs_cont, -⟩ :=
      sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
    obtain ⟨-, -, -, hvol_cont_om, -⟩ := cutoff_om_data hΛ hd hρ₀ hm hDp hv ha2
      hu_pos hua hr₀ hu0 (continuousOn_const (c := (1 : ℝ)))
    have hmaps_sc : MapsTo (fun x => (sCut D r a u r₀ x, r₀)) (Icc r₀ rCrit) (cutoffBondi D r a u r₀) := by
      intro x hx
      have hs := (hs_mem x hx).1
      have hz : uB D r 0 = 0 := by simp [uB]
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua (by rwa [hz])
      exact ⟨t, ht, hts.symm, ⟨le_rfl, hr₀.2.trans (radius_decreasing hd hΛ hDp hv
        ⟨ht.1, ht.2.trans_lt hua⟩ hρ₀ hm ha2 (t := u) ⟨ht.2, hua⟩ hua.le le_rfl)⟩⟩
    have hmaps_om : MapsTo (fun x => (x, sCut D r a u r₀ x)) (Icc r₀ rCrit) (cutoffOm D r a u r₀) := by
      intro x hx
      have hs := (hs_mem x hx).1
      have hstop : stopTime D r a u r₀ x = sCut D r a u r₀ x := by
        dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h => False.elim (h hx.2)
      exact ⟨⟨⟨hx.1, hx.2.trans hrc_le⟩, hs⟩, hstop.symm.le⟩
    have hfn_c : ContinuousOn (fun x =>
        g (sCut D r a u r₀ x, r₀) ^ 2 * r₀ ^ (-σ) * volumeForm hd hDp hv hu0 (sCut D r a u r₀ x) x)
        (Icc r₀ rCrit) :=
      (((hCf.2.2.2.2.2.2.1.comp (hs_cont.prodMk continuousOn_const) hmaps_sc).pow 2).mul
        continuousOn_const).mul
        ((hvol_cont_om.comp (continuousOn_id.prodMk hs_cont) hmaps_om).congr fun x _ => by simp [one_mul])
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hrc_gt.le).mpr
      (((hfn_c.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc)
    intro x hx
    have hstop : stopTime D r a u r₀ x = sCut D r a u r₀ x := by
      dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h => False.elim (h hx.2)
    dsimp only [fTop]; rw [hstop, (hs_mem x ⟨hx.1.le, hx.2⟩).2.2]
  have hi_top2 : IntervalIntegrable fTop volume rCrit (r (0, a)) := by
    rcases eq_or_lt_of_le hrc_le with heq | hrc_lt
    · rw [heq]
    · have huI : u ∈ Ico 0 a := ⟨hu_pos.le, hua⟩
      have hvu := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩
      have hru_crit : r (0, u) ≤ rCrit := by
        change r (0, u) ≤ xCut D r a r₀ (uB D r u)
        rw [(xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).2.2.2.2.2.1 u ⟨hu_pos.le, le_rfl⟩]
        exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨hu_pos.le, hua.le⟩
          ⟨hu_pos.le.trans hvu.1.1.le, hvu.1.2⟩ hvu.1.1.le
      have hsub : Icc rCrit (r (0, a)) ⊆ Icc (r (0, u)) (r (0, a)) := Icc_subset_Icc_left hru_crit
      have hfc := (generatorRadius_continuousOn hd hΛ hDp hv hu0 huI).mono hsub
      have hvc := (volumeForm_continuousOn hd hΛ hDp hv hu0 huI).mono hsub
      have hz_uB : uB D r 0 = 0 := by simp [uB]
      have hsU_nn : 0 ≤ sU := by
        rw [← hz_uB]; exact (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos.le
      have hmaps_sU : MapsTo (fun x => (sU, generatorRadius hd hDp hv hu0 sU x))
          (Icc rCrit (r (0, a))) (cutoffBondi D r a u r₀) := by
        intro x hx
        have hcb_yes := (stopTime_cutoff_facts hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).2 x
          ⟨hrc_gt.trans_le hx.1, hx.2⟩
        have hstop : stopTime D r a u r₀ x = sU := by
          by_cases he : x = rCrit
          · have hsc : stopTime D r a u r₀ x = sCut D r a u r₀ x := by
              dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h => False.elim (h he.le)
            have hsl := (sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).2.2.2.2.2.2 sU ⟨hsU_nn, le_rfl⟩
            rw [hsc, he]; exact hsl
          · have hgt : rCrit < x := lt_of_le_of_ne hx.1 (Ne.symm he)
            dsimp only [stopTime]; exact ite_eq_right_iff.mpr fun h => False.elim (hgt.not_ge h)
        dsimp only
        rw [← hstop]
        exact hcb_yes.2.2.2.1 _ ⟨hsU_nn.trans_eq hstop.symm, le_rfl⟩
      have hfn_c : ContinuousOn (fun x =>
          g (sU, generatorRadius hd hDp hv hu0 sU x) ^ 2 *
            generatorRadius hd hDp hv hu0 sU x ^ (-σ) *
            volumeForm hd hDp hv hu0 sU x) (Icc rCrit (r (0, a))) :=
        (hCf.2.2.2.2.2.2.2.2.2.2.2.comp (continuousOn_const.prodMk hfc) hmaps_sU).mul hvc
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hrc_lt.le).mpr
        (((hfn_c.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc)
      intro x hx
      have hstop : stopTime D r a u r₀ x = sU := by
        dsimp only [stopTime]; exact ite_eq_right_iff.mpr fun h => False.elim (hx.1.not_ge h)
      dsimp only [fTop]; rw [hstop]
  have hi_top : IntervalIntegrable fTop volume r₀ (r (0, a)) := hi_top1.trans hi_top2
  have hgen_eq : (∫ x in r₀..(r (0, a)),
      fTop x + ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        ((1 - σ / 2) * P_σ (s, generatorRadius hd hDp hv hu0 s x) -
          T_σ (s, generatorRadius hd hDp hv hu0 s x)) * volumeForm hd hDp hv hu0 s x) =
      ∫ x in r₀..(r (0, a)),
        fBot x + ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
          Rhs_σ (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x := by
    refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
    rw [uIoo_of_le hr0_le] at hx
    have hg := generator_weighted_transport_integrated hΛ hd hρ₀ hm hDp hv ha2 hf hu_pos hua hr₀
      ⟨hx.1, hx.2.le⟩ (σ := σ)
    have e1 : (∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        ((1 - σ / 2) * P_σ (s, generatorRadius hd hDp hv hu0 s x) -
          T_σ (s, generatorRadius hd hDp hv hu0 s x)) * volumeForm hd hDp hv hu0 s x) =
        ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
          volumeForm hd hDp hv hu0 s x * ((1 - σ / 2) * P_σ (s, generatorRadius hd hDp hv hu0 s x) -
            T_σ (s, generatorRadius hd hDp hv hu0 s x)) :=
      intervalIntegral.integral_congr fun s _ => mul_comm _ _
    have e2 : (∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        Rhs_σ (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x) =
        ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
          volumeForm hd hDp hv hu0 s x * Rhs_σ (s, generatorRadius hd hDp hv hu0 s x) :=
      intervalIntegral.integral_congr fun s _ => mul_comm _ _
    dsimp only [fTop, fBot]
    rw [e1, e2]
    exact hg
  rw [intervalIntegral.integral_add hi_top hi_PT, intervalIntegral.integral_add hi_bot hi_R,
    ← intervalIntegral.integral_add_adjacent_intervals hi_top1 hi_top2,
    htop_inner, htop_outer, hfub_PT, hfub_R] at hgen_eq
  dsimp only [U, w, X, gb, gam, ps, g, G, sU, T, fBot] at hgen_eq ⊢
  rw [add_comm (1 / 2 * _)] at hgen_eq
  exact hgen_eq

end WeightedGeneratorTransport

section RootTheorems

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}

/-- Uncut compact time-truncated null set `Δ_p(a) ∩ {u' ≤ u}` ( L1154). -/
def truncNull (a u : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ deltaP a | p.1 ≤ u}

/-- Uncut compact time-truncated Bondi image `Φ(Δ_p(a) ∩ {u' ≤ u})`. -/
def truncBondi (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u : ℝ) : Set (ℝ × ℝ) :=
  chartMap (uB D r) r '' truncNull a u

lemma truncBondi_isCompact (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) {u : ℝ} (hu0 : 0 ≤ u) (hua : u < a) :
    IsCompact (truncBondi D r a u) ∧
    chartMap (uB D r) r (0, 0) ∈ truncBondi D r a u := by
  have ha : 0 < a := hu0.trans_lt hua
  have hB0_eq : truncNull a u = (Icc 0 u ×ˢ Icc 0 a) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext ⟨t, v⟩
    simp only [truncNull, mem_deltaP_iff, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, h3, _⟩, htu⟩
      exact ⟨⟨⟨h1, htu⟩, ⟨h1.trans h2, h3⟩⟩, h2⟩
    · rintro ⟨⟨⟨h1, htu⟩, ⟨_, h3⟩⟩, h2⟩
      exact ⟨⟨h1, h2, h3, htu.trans_lt hua⟩, htu⟩
  have htn_comp : IsCompact (truncNull a u) := by
    rw [hB0_eq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
  have hsub : truncNull a u ⊆ deltaP a := fun _ hp => hp.1
  have hch_cont : ContinuousOn (chartMap (uB D r) r) (truncNull a u) :=
    ((uB_continuous hd hDp hΛ ha.le).comp continuousOn_fst fun _ hp =>
      ⟨(mem_deltaP_iff.mp hp.1).1, (mem_deltaP_iff.mp hp.1).2.2.2.le⟩).prodMk
      (hrc.mono (hsub.trans hDp))
  refine ⟨htn_comp.image_of_continuousOn hch_cont,
    mem_image_of_mem _ ⟨mem_deltaP_iff.mpr ⟨le_rfl, le_rfl, ha.le, ha⟩, hu0⟩⟩

lemma cutoffBondi_subset_truncBondi (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    {u r₀ : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (hr₀ : 0 < r₀) :
    cutoffBondi D r a u r₀ ⊆ truncBondi D r a u := by
  rw [cutoffBondi_eq_image hd hDp hv hu0 hua hr₀]
  exact image_mono fun _ hp => ⟨hp.1, hp.2.1⟩

lemma truncBondi_subset_bondiImage (a u : ℝ) :
    truncBondi D r a u ⊆ bondiImage D r a :=
  image_mono fun _ hp => hp.1

private lemma cutoff_exists_drW_bound (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    {u : ℝ} (hu0 : 0 ≤ u) (hua : u < a) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ q ∈ truncBondi D r a u, |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M := by
  have ha : 0 < a := hu0.trans_lt hua
  obtain ⟨ht_comp, _⟩ := truncBondi_isCompact hΛ hd hDp hu0 hua
  have hwc : ContinuousOn (partialV (bondiImage D r a) (bondiW D r φ a)) (truncBondi D r a u) :=
    (MassGap194.mgW3v_bondiForms_drW hΛ hd ha hDp hv).mono (truncBondi_subset_bondiImage a u)
  obtain ⟨C, hC⟩ := ht_comp.exists_bound_of_continuousOn hwc
  refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
  exact (Real.norm_eq_abs _ ▸ hC q hq).trans (le_max_left _ _)

private lemma cutoff_gb_bounds (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u r₀ : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (hr₀ : 0 < r₀) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    ∀ q ∈ cutoffBondi D r a u r₀,
      q.2 ≤ R ∧ 1 ≤ bondiGamBar D r a q ∧
      bondiGamBar D r a q ≤ 1 + |Λ| * q.2 ^ 2 / δ ∧
      1 + |Λ| * q.2 ^ 2 / δ ≤ 1 + |Λ| * R ^ 2 / δ ∧
      0 ≤ partialV (bondiImage D r a) (bondiGamBar D r a) q := by
  intro δ q hq
  have ha : 0 < a := hu0.trans_lt hua
  rw [cutoffBondi_eq_image hd hDp hv hu0 hua hr₀] at hq
  rcases hq with ⟨⟨t, v⟩, ⟨hp, -, -⟩, rfl⟩
  obtain ⟨ht0, htv, hva, hta⟩ := mem_deltaP_iff.mp hp
  have hv2 : v ≤ 2 * ρ₀ := hva.trans ha2
  have hgeom := Mgv242.mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t, v) hp hv2
  have hinit_cone : (0, v) ∈ initialCone R :=
    ⟨rfl, ht0.trans htv, hva.trans (ha2.trans (by linarith [hρ₀.2]))⟩
  have hr0v : r (0, v) = v / 2 := (hd.2.2.2.2.2.2.2.2 _ hinit_cone).1
  have hr_le : r (t, v) ≤ r (0, v) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 ⟨ht0, hta⟩ htv hva
  have hq2_nn : 0 ≤ (chartMap (uB D r) r (t, v)).2 :=
    (hd.2.2.2.2.2.2.1 _ (hDp hp)).1
  have hq2_le : (chartMap (uB D r) r (t, v)).2 ≤ R := by
    change r (t, v) ≤ R
    linarith [hr_le, hr0v, hv2, hρ₀.2]
  have hδ : 0 < δ := sub_pos.mpr hm
  refine ⟨hq2_le, hgeom.2.1.1, hgeom.2.1.2, ?_, hgeom.2.2.2.1.1⟩
  have hsq : (chartMap (uB D r) r (t, v)).2 ^ 2 ≤ R ^ 2 := by
    nlinarith [hq2_nn, hq2_le]
  have hmul : |Λ| * (chartMap (uB D r) r (t, v)).2 ^ 2 / δ ≤ |Λ| * R ^ 2 / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) hδ.le
  linarith

/-- Single-slice radial weighted Hardy + IBP coercive bound for `s = uB D r t` (`0 ≤ t ≤ u < a`). -/
private lemma cutoff_slice_coercive (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a : ℝ} (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    {u t r₀ σ : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a)))
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 7) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let ps := psi U w
    let g := partialV U ps
    let s := uB D r t
    let R₁ := r (t, a)
    let c := (7 + 3 * σ) / (8 * (1 + σ))
    let P_σ : ℝ × ℝ → ℝ := fun q => gb q * g q ^ 2 / q.2 ^ (1 + σ)
    let Q_σ : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ (3 + σ)
    let Gm_σ : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ (2 + σ)
    let T_σ : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ (2 + σ)) * (2 * ps q * g q)
    r₀ ≤ R₁ ∧
    ((gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) + (1 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) ≤
      (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
        (∫ y in r₀..R₁, P_σ (s, y)) + ∫ y in r₀..R₁, Gm_σ (s, y)) ∧
    ((∫ y in r₀..R₁, T_σ (s, y)) =
      3 / 8 * (gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) -
        3 / 8 * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
        (3 * (2 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) - 3 * (∫ y in r₀..R₁, Gm_σ (s, y))) / 8) ∧
    ((1 - σ / 2) * (∫ y in r₀..R₁, P_σ (s, y)) - (∫ y in r₀..R₁, T_σ (s, y)) ≥
      1 / 9 * (∫ y in r₀..R₁, P_σ (s, y)) + 1 / 8 * (∫ y in r₀..R₁, Q_σ (s, y)) -
        (c - 3 / 8) * (∫ y in r₀..R₁, Gm_σ (s, y)) -
        (c - 3 / 8) * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ))) := by
  intro U w gb ps g s R₁ c P_σ Q_σ Gm_σ T_σ
  have hu0 : 0 ≤ u := ht0.trans htu
  have hr_dec : r (u, a) ≤ R₁ :=
    radius_decreasing hd hΛ hDp hv ⟨ht0, htu.trans_lt hua⟩ hρ₀ hm ha2 ⟨htu, hua⟩ hua.le le_rfl
  have hrle : r₀ ≤ R₁ := hr₀.2.trans hr_dec
  have hmaps : MapsTo (fun y : ℝ => (s, y)) (Icc r₀ R₁) (cutoffBondi D r a u r₀) :=
    fun y hy => ⟨t, ⟨ht0, htu⟩, rfl, hy⟩
  have hcb_sdiff := cutoffBondi_subset_sdiff hd hDp hv hu0 hua hr₀.1
  have hmaps_off : MapsTo (fun y : ℝ => (s, y)) (Icc r₀ R₁)
      (BondiS210.bondiImage D r (deltaP a \ centerLine)) :=
    fun y hy => hcb_sdiff (hmaps hy)
  have hmaps_U : MapsTo (fun y : ℝ => (s, y)) (Icc r₀ R₁) U := fun y hy => by
    have h := hmaps_off hy; rw [bondiImage_sdiff_eq hd hDp] at h; exact h.1
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hReg := mgPsiReg hΛ hd hf hDp (deltaP_past (R := R)) hv (Mixed204.deltaT_uniqueDiffOn ha)
  have hSdiff := bondiG_sdiff_fields hΛ hd hDp hv hf ha
  have hg_cont : ContinuousOn g (cutoffBondi D r a u r₀) := hSdiff.2.2.1.mono hcb_sdiff
  have hgb_bds := cutoff_gb_bounds hΛ hd hρ₀ hm hDp hv ha2 hu0 hua hr₀.1
  have hPsi : ∀ y ∈ Icc r₀ R₁, HasDerivWithinAt (fun y : ℝ => ps (s, y)) (g (s, y)) (Icc r₀ R₁) y := by
    intro y hy
    have hder := (hReg.1.1.differentiableOn (by norm_num) (s, y) (hmaps_off hy)).hasFDerivWithinAt
    have hlin : HasDerivWithinAt (fun y : ℝ => (s, y)) ((0 : ℝ), (1 : ℝ)) (Icc r₀ R₁) y :=
      (hasDerivWithinAt_const y (Icc r₀ R₁) s).prodMk (hasDerivWithinAt_id y (Icc r₀ R₁))
    have hcomp := hder.comp_hasDerivWithinAt y hlin hmaps_off
    have hcon : HasDerivWithinAt (fun y : ℝ => ps (s, y))
        (partialV (BondiS210.bondiImage D r (deltaP a \ centerLine))
          (psi (BondiS210.bondiImage D r (deltaP a \ centerLine))
            (BondiS210.bondiW D r φ (deltaP a \ centerLine))) (s, y)) (Icc r₀ R₁) y :=
      hcomp.congr (fun y' hy' => (bondiW_sdiff_fields hΛ hd ha hDp hv (hmaps_off hy')).2.2.1.symm)
        (bondiW_sdiff_fields hΛ hd ha hDp hv (hmaps_off hy)).2.2.1.symm
    rwa [(bondiW_sdiff_fields hΛ hd ha hDp hv (hmaps_off hy)).2.2.2] at hcon
  have hGb : ∀ y ∈ Icc r₀ R₁,
      HasDerivWithinAt (fun y : ℝ => gb (s, y)) (partialV U gb (s, y)) (Icc r₀ R₁) y := by
    intro y hy
    have hder := (hgeo.1 (s, y) (hmaps_U hy)).hasFDerivWithinAt
    exact hder.comp_hasDerivWithinAt y
      ((hasDerivWithinAt_const y (Icc r₀ R₁) s).prodMk (hasDerivWithinAt_id y (Icc r₀ R₁))) hmaps_U
  have hwh := weighted_hardy_ibp_radial hr₀.1 hrle hσ0 hσ1 hPsi
    (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) hmaps)
    hGb ((hgeo.2.2.mono fun _ hq => (bondiImage_sdiff_eq hd hDp ▸ hcb_sdiff hq).1).comp
      (continuousOn_const.prodMk continuousOn_id) hmaps)
    (fun y hy => le_trans zero_le_one (hgb_bds _ (hmaps hy)).2.1)
  exact ⟨hrle, hwh.1, hwh.2.1, hwh.2.2⟩

/-- Development form of `MG-PSIp#cutoff-identity` ( L1148-1154):
cutoff region compactness off centre, `r^(-σ)`-weighted `MG-PSI-ID` identity with inner flux
`(1/2) ∫ γ̄ r₀^{-σ} (∂_r Ψ)² ≥ 0`, slicewise Hardy + radial IBP on `[r₀, R(s)]`,
`(1/9, 1/8)` coercive bulk energy inequality for `0 < σ < 1/7`, `r₀`-independent `M` bound
on `∂_r w`, net bad term `≤ (1/2)(1 + |Λ| R²/δ) u* r₀^{1-σ} M²`, and limit `→ 0` as `r₀ ↓ 0`. -/
theorem mgPsiPCutoffIdentity_dev (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a : ℝ} (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    {u : ℝ} (hu : u ∈ Ico 0 a) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 7)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := psi U w
    let g := partialV U ps
    let G := sourceG U gb X
    let sU := uB D r u
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let c := (7 + 3 * σ) / (8 * (1 + σ))
    let P_σ : ℝ × ℝ → ℝ := fun q => gb q * g q ^ 2 / q.2 ^ (1 + σ)
    let Q_σ : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ (3 + σ)
    let Gm_σ : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ (2 + σ)
    let T_σ : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ (2 + σ)) * (2 * ps q * g q)
    let Rhs_σ : ℝ × ℝ → ℝ := fun q =>
      g q * G q / q.2 ^ σ + 3 / 2 * partialV U gb q * g q ^ 2 / q.2 ^ σ +
        |Λ| * gam q * q.2 ^ (2 - σ) * X q ^ 2 * ps q * g q
    ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ truncBondi D r a u, |partialV U w q| ≤ M) ∧
      (∀ r₀ ∈ Ioc 0 (r (u, a)),
        IsCompact (cutoffBondi D r a u r₀) ∧
        cutoffBondi D r a u r₀ ⊆ BondiS210.bondiImage D r (deltaP a \ centerLine) ∧
        ContinuousOn g (cutoffBondi D r a u r₀) ∧
        ((∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ)) +
            ((1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) +
            ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), ((1 - σ / 2) * P_σ (s, y) - T_σ (s, y)) =
          (∫ y in r₀..(r (0, a)), g (0, y) ^ 2 * y ^ (-σ)) +
            ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Rhs_σ (s, y)) ∧
        0 ≤ (1 / 2) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) ∧
        (∀ s ∈ Icc 0 sU,
          let R₁ := r (T s, a)
          r₀ ≤ R₁ ∧
          ((gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) + (1 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) ≤
            (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
              (∫ y in r₀..R₁, P_σ (s, y)) + ∫ y in r₀..R₁, Gm_σ (s, y)) ∧
          ((∫ y in r₀..R₁, T_σ (s, y)) =
            3 / 8 * (gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) -
              3 / 8 * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
              (3 * (2 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) - 3 * (∫ y in r₀..R₁, Gm_σ (s, y))) / 8) ∧
          ((1 - σ / 2) * (∫ y in r₀..R₁, P_σ (s, y)) - (∫ y in r₀..R₁, T_σ (s, y)) ≥
            1 / 9 * (∫ y in r₀..R₁, P_σ (s, y)) + 1 / 8 * (∫ y in r₀..R₁, Q_σ (s, y)) -
              (c - 3 / 8) * (∫ y in r₀..R₁, Gm_σ (s, y)) -
              (c - 3 / 8) * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)))) ∧
        c ≤ 7 / 8 ∧ c - 3 / 8 ≤ 1 / 2 ∧
        ((∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ)) +
            ((1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) +
            (1 / 9) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), P_σ (s, y)) +
            (1 / 8) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Q_σ (s, y)) ≤
          (∫ y in r₀..(r (0, a)), g (0, y) ^ 2 * y ^ (-σ)) +
            (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Gm_σ (s, y)) +
            (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
            (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Rhs_σ (s, y))) ∧
        (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) ≤
          (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2) ∧
      Tendsto (fun r₀ : ℝ => (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  intro U w X gb gam ps g G sU T c P_σ Q_σ Gm_σ T_σ Rhs_σ
  obtain ⟨M, hM0, hM⟩ := cutoff_exists_drW_bound hΛ hd hDp hv hu.1 hu.2
  have hδ_pos : 0 < δ := by rw [hδ]; linarith
  have hco := weighted_coercive_constants hσ0 hσ1
  have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, ha⟩
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hsU_le_a : sU ≤ a := by
    have hwidth := Mgd230.mgDomain_timeWidth hd hΛ hDp hu0
    rw [hz_uB, sub_zero] at hwidth
    have hinit_a : (0, a) ∈ initialCone R := ⟨rfl, ha.le, ha2.trans (by linarith [hρ₀.2])⟩
    have hra : r (0, a) = a / 2 := (hd.2.2.2.2.2.2.2.2 _ hinit_a).1
    have hmono_ua : sU ≤ uB D r a :=
      hm_uB.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨ha.le, le_rfl⟩ hu.2.le
    linarith
  have hlim : Tendsto (fun r₀ : ℝ => (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h1ms : 0 < 1 - σ := by linarith
    have hpow : ContinuousAt (fun r₀ : ℝ => r₀ ^ (1 - σ)) 0 :=
      (continuous_id.rpow_const fun _ => Or.inr h1ms.le).continuousAt
    have hpow' : Tendsto (fun r₀ : ℝ => r₀ ^ (1 - σ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - σ))) :=
      hpow.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow h1ms.ne'] at hpow'
    have hlim' : Tendsto (fun r₀ : ℝ => ((1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a) * r₀ ^ (1 - σ) * M ^ 2)
        (𝓝[>] 0) (𝓝 (((1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a) * 0 * M ^ 2)) :=
      (hpow'.const_mul _).mul_const _
    simpa only [mul_zero, zero_mul, mul_assoc] using hlim'
  refine ⟨M, hM0, hM, fun r₀ hr₀ => ?_, hlim⟩
  have hcb_comp := cutoffBondi_isCompact hΛ hd hDp hv hu.1 hu.2 hr₀.1
  have hcb_sdiff := cutoffBondi_subset_sdiff hd hDp hv hu.1 hu.2 hr₀.1
  have hSdiff := bondiG_sdiff_fields hΛ hd hDp hv hf ha
  have hg_cont : ContinuousOn g (cutoffBondi D r a u r₀) := hSdiff.2.2.1.mono hcb_sdiff
  have hgb_bds := cutoff_gb_bounds hΛ hd hρ₀ hm hDp hv ha2 hu.1 hu.2 hr₀.1
  -- Case split `u = 0` vs `0 < u`
  rcases eq_or_lt_of_le hu.1 with hu0_eq | hu_pos
  · have hu0_eq' : u = 0 := hu0_eq.symm
    have hsU0 : sU = 0 := by dsimp only [sU]; rw [hu0_eq', hz_uB]
    have hT0 : T 0 = 0 := by
      have h := hm_uB.injOn.leftInvOn_invFunOn ⟨le_rfl, ha.le⟩
      dsimp only [T]; rwa [hz_uB] at h
    have hbad0 : (0 : ℝ) ≤ (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2 := by
      have hp : 0 ≤ r₀ ^ (1 - σ) := Real.rpow_nonneg hr₀.1.le _
      have h1 : 0 ≤ 1 + |Λ| * R ^ 2 / δ :=
        add_nonneg zero_le_one (div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hδ_pos.le)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) ha.le) hp) (sq_nonneg M)
    refine ⟨hcb_comp, hcb_sdiff, hg_cont, ?_, ?_, fun s hs => ?_, hco.2.1, hco.2.2.2.1, ?_, ?_⟩
    · simp [hsU0, hu0_eq']
    · simp [hsU0]
    · have hs0 : s = 0 := le_antisymm (hs.2.trans hsU0.le) hs.1
      subst hs0
      have hc := cutoff_slice_coercive hΛ hd hf hρ₀ hm hDp hv ha ha2 le_rfl hu.1 hu.2 hr₀ hσ0 hσ1
      dsimp only at hc ⊢
      rw [hz_uB] at hc
      rwa [hT0]
    · simp [hsU0, hu0_eq']
    · simp only [hsU0, intervalIntegral.integral_same, mul_zero]
      exact hbad0
  · -- Main case: `0 < u < a`
    have hEq := cutoff_transport_identity hΛ hd hρ₀ hm hDp hv ha2 hf hu_pos hu.2 hr₀ (σ := σ)
    have hCf := cutoff_fields_continuousOn hΛ hd hDp hv hf hu.1 hu.2 hr₀.1 (σ := σ)
    have hCf_P := hCf.2.2.2.2.2.2.2.2.1
    have hCf_T := hCf.2.2.2.2.2.2.2.2.2.1
    have hQ_c : ContinuousOn Q_σ (cutoffBondi D r a u r₀) := by
      have hp_pow : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (3 + σ)) (cutoffBondi D r a u r₀) :=
        continuousOn_snd.rpow_const fun q hq => by rcases hq with ⟨_, _, _, hy⟩; exact Or.inl (hr₀.1.trans_le hy.1).ne'
      exact (hCf.1.mul (hCf.2.2.2.2.2.1.pow 2)).div hp_pow fun q hq => by
        rcases hq with ⟨_, _, _, hy⟩; exact (Real.rpow_pos_of_pos (hr₀.1.trans_le hy.1) _).ne'
    have hGm_c : ContinuousOn Gm_σ (cutoffBondi D r a u r₀) := by
      have hp_pow : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (2 + σ)) (cutoffBondi D r a u r₀) :=
        continuousOn_snd.rpow_const fun q hq => by rcases hq with ⟨_, _, _, hy⟩; exact Or.inl (hr₀.1.trans_le hy.1).ne'
      exact (hCf.2.2.1.mul (hCf.2.2.2.2.2.1.pow 2)).div hp_pow fun q hq => by
        rcases hq with ⟨_, _, _, hy⟩; exact (Real.rpow_pos_of_pos (hr₀.1.trans_le hy.1) _).ne'
    obtain ⟨hsp_P, hi_P⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hu.2 hr₀ hCf_P
    obtain ⟨hsp_Q, hi_Q⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hu.2 hr₀ hQ_c
    obtain ⟨hsp_Gm, hi_Gm⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hu.2 hr₀ hGm_c
    obtain ⟨hsp_T, hi_T⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hu.2 hr₀ hCf_T
    have hsU_pos : 0 < sU := by
      rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hu.2.le⟩ hu_pos
    have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm_uB.injOn.leftInvOn_invFunOn ht
    have hslice_all : ∀ s ∈ Icc 0 sU,
        let R₁ := r (T s, a)
        r₀ ≤ R₁ ∧
        ((gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) + (1 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) ≤
          (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
            (∫ y in r₀..R₁, P_σ (s, y)) + ∫ y in r₀..R₁, Gm_σ (s, y)) ∧
        ((∫ y in r₀..R₁, T_σ (s, y)) =
          3 / 8 * (gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) -
            3 / 8 * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
            (3 * (2 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) - 3 * (∫ y in r₀..R₁, Gm_σ (s, y))) / 8) ∧
        ((1 - σ / 2) * (∫ y in r₀..R₁, P_σ (s, y)) - (∫ y in r₀..R₁, T_σ (s, y)) ≥
          1 / 9 * (∫ y in r₀..R₁, P_σ (s, y)) + 1 / 8 * (∫ y in r₀..R₁, Q_σ (s, y)) -
            (c - 3 / 8) * (∫ y in r₀..R₁, Gm_σ (s, y)) -
            (c - 3 / 8) * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ))) := by
      intro s hs
      dsimp only
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hu.2 (by rwa [hz_uB])
      have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hTt t ⟨ht.1, ht.2.trans hu.2.le⟩
      have hc := cutoff_slice_coercive hΛ hd hf hρ₀ hm hDp hv ha ha2 ht.1 ht.2 hu.2 hr₀ hσ0 hσ1
      dsimp only at hc
      rw [hts] at hc
      rwa [hTs]
    have hmaps_r0 : MapsTo (fun s => (s, r₀)) (Icc 0 sU) (cutoffBondi D r a u r₀) := by
      intro s hs
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hu.2 (by rwa [hz_uB])
      have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hTt t ⟨ht.1, ht.2.trans hu.2.le⟩
      exact ⟨t, ht, hts.symm, ⟨le_rfl, hTs ▸ (hsp_P s hs).1⟩⟩
    have hflux_nn : 0 ≤ (1 / 2) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) := by
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hsU_pos.le fun s hs => ?_)
      have hgb_ge := (hgb_bds (s, r₀) (hmaps_r0 hs)).2.1
      have hrp := Real.rpow_nonneg hr₀.1.le (-σ)
      exact mul_nonneg (mul_nonneg (by linarith) hrp) (sq_nonneg _)
    have hB_i : IntervalIntegrable (fun s => gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) volume 0 sU := by
      have hBc : ContinuousOn (fun s => gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) (Icc 0 sU) :=
        ((hCf.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps_r0).mul
          ((hCf.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps_r0).pow 2)).div_const _
      exact hBc.intervalIntegrable_of_Icc hsU_pos.le
    have hLHS_int : IntervalIntegrable
        (fun s => ∫ y in r₀..(r (T s, a)), ((1 - σ / 2) * P_σ (s, y) - T_σ (s, y))) volume 0 sU := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hsU_pos.le).mpr ?_
      refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hsU_pos.le).mp
        ((hi_P.const_mul (1 - σ / 2)).sub hi_T)).congr_fun ?_ measurableSet_Ioc)
      intro s hs
      dsimp only [P_σ, T_σ, T]
      have hsc : s ∈ Icc 0 sU := ⟨hs.1.le, hs.2⟩
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((hsp_P s hsc).2.const_mul _) (hsp_T s hsc).2]
    have hRHS_low_i : IntervalIntegrable
        (fun s => 1 / 9 * (∫ y in r₀..(r (T s, a)), P_σ (s, y)) +
          1 / 8 * (∫ y in r₀..(r (T s, a)), Q_σ (s, y)) -
          (c - 3 / 8) * (∫ y in r₀..(r (T s, a)), Gm_σ (s, y)) -
          (c - 3 / 8) * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ))) volume 0 sU :=
      (((hi_P.const_mul _).add (hi_Q.const_mul _)).sub (hi_Gm.const_mul _)).sub (hB_i.const_mul _)
    have hcoerc_int := intervalIntegral.integral_mono_on hsU_pos.le hRHS_low_i hLHS_int fun s hs => by
      have hsl := (hslice_all s hs).2.2.2
      have hsub_s : (∫ y in r₀..(r (T s, a)), (1 - σ / 2) * P_σ (s, y) - T_σ (s, y)) =
          (1 - σ / 2) * (∫ y in r₀..(r (T s, a)), P_σ (s, y)) - ∫ y in r₀..(r (T s, a)), T_σ (s, y) := by
        rw [intervalIntegral.integral_sub ((hsp_P s hs).2.const_mul _) (hsp_T s hs).2,
          intervalIntegral.integral_const_mul]
      linarith [hsl, hsub_s]
    rw [intervalIntegral.integral_sub (((hi_P.const_mul _).add (hi_Q.const_mul _)).sub (hi_Gm.const_mul _))
        (hB_i.const_mul _),
      intervalIntegral.integral_sub ((hi_P.const_mul _).add (hi_Q.const_mul _)) (hi_Gm.const_mul _),
      intervalIntegral.integral_add (hi_P.const_mul _) (hi_Q.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcoerc_int
    have hcoerc_final : (∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ)) +
        ((1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) +
        (1 / 9) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), P_σ (s, y)) +
        (1 / 8) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Q_σ (s, y)) ≤
        (∫ y in r₀..(r (0, a)), g (0, y) ^ 2 * y ^ (-σ)) +
          (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Gm_σ (s, y)) +
          (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
          (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Rhs_σ (s, y)) := by
      linarith only [hEq, hcoerc_int]
    have hbad_pt : ∀ s ∈ Icc 0 sU,
        gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ) ≤
          (1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2 := by
      intro s hs
      have hgb_bd := hgb_bds (s, r₀) (hmaps_r0 hs)
      have hgb_le : gb (s, r₀) ≤ 1 + |Λ| * R ^ 2 / δ := by
        rw [hδ]; exact hgb_bd.2.2.1.trans hgb_bd.2.2.2.1
      have hw_le : |partialV U w (s, r₀)| ≤ M :=
        hM (s, r₀) (cutoffBondi_subset_truncBondi hd hDp hv hu.1 hu.2 hr₀.1 (hmaps_r0 hs))
      have hw_sq : partialV U w (s, r₀) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hw_le]
      have hps_id : ps (s, r₀) ^ 2 / r₀ ^ (2 + σ) = r₀ ^ (1 - σ) * partialV U w (s, r₀) ^ 2 := by
        have hps_def : ps (s, r₀) = r₀ ^ (3 / 2 : ℝ) * partialV U w (s, r₀) := rfl
        have hr03 : (r₀ ^ (3 / 2 : ℝ)) ^ 2 = r₀ ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast (r₀ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hr₀.1.le]; norm_num
        have hrpow : r₀ ^ (3 : ℝ) / r₀ ^ (2 + σ) = r₀ ^ (1 - σ) := by
          rw [← Real.rpow_sub hr₀.1]; congr 1; ring
        rw [hps_def, mul_pow, hr03, mul_div_right_comm, hrpow]
      rw [mul_div_assoc, hps_id]
      have hpow_nn : 0 ≤ r₀ ^ (1 - σ) := Real.rpow_nonneg hr₀.1.le _
      have hprod_le : gb (s, r₀) * (r₀ ^ (1 - σ) * partialV U w (s, r₀) ^ 2) ≤
          (1 + |Λ| * R ^ 2 / δ) * (r₀ ^ (1 - σ) * M ^ 2) :=
        mul_le_mul hgb_le (mul_le_mul_of_nonneg_left hw_sq hpow_nn)
          (mul_nonneg hpow_nn (sq_nonneg _)) (by positivity)
      linarith only [hprod_le]
    have hbad_int : (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) ≤
        sU * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hsU_pos.le hB_i intervalIntegrable_const hbad_pt
      exact hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
    have hbad_bound : (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) ≤
        (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2 := by
      have hnonneg_c : 0 ≤ c - 3 / 8 := by linarith [hco.1]
      have h1 : (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) ≤
          (1 / 2) * (sU * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2)) :=
        mul_le_mul hco.2.2.2.1 hbad_int
          (intervalIntegral.integral_nonneg hsU_pos.le fun s hs =>
            div_nonneg (mul_nonneg (le_trans zero_le_one (hgb_bds _ (hmaps_r0 hs)).2.1) (sq_nonneg _))
              (Real.rpow_pos_of_pos hr₀.1 _).le)
          (by norm_num)
      have hpow_nn : 0 ≤ r₀ ^ (1 - σ) := Real.rpow_nonneg hr₀.1.le _
      have hbig_nn : 0 ≤ (1 / 2) * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2) := by positivity
      have h2 : (1 / 2) * (sU * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2)) ≤
          (1 / 2) * (a * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2)) := by
        have h3 : sU * ((1 / 2) * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2)) ≤
            a * ((1 / 2) * ((1 + |Λ| * R ^ 2 / δ) * r₀ ^ (1 - σ) * M ^ 2)) :=
          mul_le_mul_of_nonneg_right hsU_le_a hbig_nn
        linarith only [h3]
      linarith only [h1, h2]
    exact ⟨hcb_comp, hcb_sdiff, hg_cont, hEq, hflux_nn, hslice_all, hco.2.1, hco.2.2.2.1,
      hcoerc_final, hbad_bound⟩

/-- Graph node `MG-PSIp#cutoff-identity`:
for a maximal `C^k` (`k ≥ 2`) development of `C³` data `φd` on `[0, R]` with `Λ < 0`,
`ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`, `u* = a`, `δ = 1 - 𝔪(φ_d, ρ₀)`, every `u ∈ [0, u*)` and
`σ ∈ (0, 1/7)` yield an `r₀`-independent bound `M ≥ 0` on `|∂_r w|` on `𝒟 ∩ {u' ≤ u}` such that
for every `r₀ ∈ (0, r(u, u*)]`, `𝒟^{r₀}(u)` is compact off centre, `∂_r Ψ` is continuous there,
the `r^{-σ}`-weighted `MG-PSI-ID` transport identity holds with nonnegative inner boundary flux
`(1/2) ∫ γ̄ r₀^{-σ} (∂_r Ψ)² ≥ 0`, slicewise Hardy + radial IBP yield the `(1/9, 1/8)` coercive
bulk inequality with `c = (7+3σ)/(8(1+σ)) ≤ 7/8`, and the net inner bad term is at most
`(1/2)(1 + |Λ| R² / δ) u* r₀^{1-σ} M² → 0` as `r₀ ↓ 0`. Consumes `MG-PSI-ID`, `MG-PSI-REG`,
`MG-W3V`, `MG-GEOM`, `MG-VOL#flow`, `MG-VOL#iterated`, and `MG-CENTRE-REDUCTION`. -/
theorem mgPsiPCutoffIdentity {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u : ℝ} (hu : u ∈ Ico 0 a) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 7)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := psi U w
    let g := partialV U ps
    let G := sourceG U gb X
    let sU := uB D r u
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let c := (7 + 3 * σ) / (8 * (1 + σ))
    let P_σ : ℝ × ℝ → ℝ := fun q => gb q * g q ^ 2 / q.2 ^ (1 + σ)
    let Q_σ : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ (3 + σ)
    let Gm_σ : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ (2 + σ)
    let T_σ : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ (2 + σ)) * (2 * ps q * g q)
    let Rhs_σ : ℝ × ℝ → ℝ := fun q =>
      g q * G q / q.2 ^ σ + 3 / 2 * partialV U gb q * g q ^ 2 / q.2 ^ σ +
        |Λ| * gam q * q.2 ^ (2 - σ) * X q ^ 2 * ps q * g q
    ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ truncBondi D r a u, |partialV U w q| ≤ M) ∧
      (∀ r₀ ∈ Ioc 0 (r (u, a)),
        IsCompact (cutoffBondi D r a u r₀) ∧
        cutoffBondi D r a u r₀ ⊆ BondiS210.bondiImage D r (deltaP a \ centerLine) ∧
        ContinuousOn g (cutoffBondi D r a u r₀) ∧
        ((∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ)) +
            ((1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) +
            ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), ((1 - σ / 2) * P_σ (s, y) - T_σ (s, y)) =
          (∫ y in r₀..(r (0, a)), g (0, y) ^ 2 * y ^ (-σ)) +
            ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Rhs_σ (s, y)) ∧
        0 ≤ (1 / 2) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) ∧
        (∀ s ∈ Icc 0 sU,
          let R₁ := r (T s, a)
          r₀ ≤ R₁ ∧
          ((gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) + (1 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) ≤
            (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
              (∫ y in r₀..R₁, P_σ (s, y)) + ∫ y in r₀..R₁, Gm_σ (s, y)) ∧
          ((∫ y in r₀..R₁, T_σ (s, y)) =
            3 / 8 * (gb (s, R₁) * ps (s, R₁) ^ 2 / R₁ ^ (2 + σ)) -
              3 / 8 * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
              (3 * (2 + σ) * (∫ y in r₀..R₁, Q_σ (s, y)) - 3 * (∫ y in r₀..R₁, Gm_σ (s, y))) / 8) ∧
          ((1 - σ / 2) * (∫ y in r₀..R₁, P_σ (s, y)) - (∫ y in r₀..R₁, T_σ (s, y)) ≥
            1 / 9 * (∫ y in r₀..R₁, P_σ (s, y)) + 1 / 8 * (∫ y in r₀..R₁, Q_σ (s, y)) -
              (c - 3 / 8) * (∫ y in r₀..R₁, Gm_σ (s, y)) -
              (c - 3 / 8) * (gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)))) ∧
        c ≤ 7 / 8 ∧ c - 3 / 8 ≤ 1 / 2 ∧
        ((∫ y in r₀..(r (u, a)), g (sU, y) ^ 2 * y ^ (-σ)) +
            ((1 / 2) * ∫ s in (0 : ℝ)..sU, gb (s, r₀) * r₀ ^ (-σ) * g (s, r₀) ^ 2) +
            (1 / 9) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), P_σ (s, y)) +
            (1 / 8) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Q_σ (s, y)) ≤
          (∫ y in r₀..(r (0, a)), g (0, y) ^ 2 * y ^ (-σ)) +
            (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Gm_σ (s, y)) +
            (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) +
            (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), Rhs_σ (s, y))) ∧
        (c - 3 / 8) * (∫ s in (0 : ℝ)..sU, gb (s, r₀) * ps (s, r₀) ^ 2 / r₀ ^ (2 + σ)) ≤
          (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2) ∧
      Tendsto (fun r₀ : ℝ => (1 / 2) * (1 + |Λ| * R ^ 2 / δ) * a * r₀ ^ (1 - σ) * M ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  have hd := hmax.1
  have hcentre := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q
      (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
  have ha : 0 < a := hu.1.trans_lt hu.2
  have _ := Mgv242.mgVolFlow hmax hΛ hρ₀ hm haFirst hvFirst hu hδ
  have _ := Mgv242.mgVolIterated hmax hΛ hρ₀ hm haFirst hvFirst hu hδ
  exact mgPsiPCutoffIdentity_dev hΛ hd hf hρ₀ hm hDp hv ha hcentre.2.2.2.2.1 hu hσ0 hσ1 hδ

end RootTheorems

end CriticalCollapse.Mgh1o297
