module

public import CriticalCollapse.Proofs.O2Chain.QuotientMoments
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-D2 (RR-63D-64C1 §3.4): the perturbed outgoing
scalar amplitude follows from the matching trace, outgoing radius
profile and ingoing scalar bound via the actual scalar wave equation. -/
theorem o2D2_perturbedScalarProfile {n k L H : ℝ}
    (hn : 4 ≤ n) (hk : 0 < k) (hL : 0 < L) (hH : 0 < H) :
    let h := 3 - 1 / (2 * n)
    ∃ C > 0, ∀ {a x V μ Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      0 < a → a ≤ x → x ≤ 1 → k * |V| ^ (2 * n / h) ≤ a →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      let p := fun s : ℝ => (-s, V)
      let y := |V|
      let f := fun s => μ * partialV D φ (p s)
      (∀ s ∈ Icc a x, p s ∈ D ∧ L * s ≤ r (p s) ∧
        |μ * partialV D r (p s)| ≤ H * (s ^ h + y ^ (2 * n - 1)) ∧
        |partialU D φ (p s)| ≤ H / s) →
      |Real.sqrt (r (p a)) * f a| ≤ H * y ^ (n - 1) →
      |f x| ≤ C * (x ^ (h - 1) + y ^ (n - 1) * x ^ (-(1 / 2 : ℝ))) := by
  intro h
  let A := (k ^ (h / (2 * n)))⁻¹
  have hA : 0 ≤ A := inv_nonneg.mpr (Real.rpow_nonneg hk.le _)
  let M := H ^ 2 / (2 * Real.sqrt L)
  let C := (M + H + 2 * M * A ^ n) / Real.sqrt L
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro a x V μ Λ D Ω r φ ha hax hx1 hmatch hSol p y f hrows hdatum
  have hx := ha.trans_le hax
  let F := fun s => Real.sqrt (r (p s)) * f s
  let G := fun s => (μ * partialV D r (p s)) * partialU D φ (p s) /
    (2 * Real.sqrt (r (p s)))
  let W := fun s : ℝ => (s ^ h + y ^ (2 * n - 1)) * s ^ (-(3 / 2 : ℝ))
  have hpos (s : ℝ) (hs : s ∈ Icc a x) : 0 < r (p s) :=
    (mul_pos hL (ha.trans_le hs.1)).trans_le (hrows s hs).2.1
  have hp : MapsTo p (Icc a x) D := fun s hs => (hrows s hs).1
  have hc : ContinuousOn p (Icc a x) := by dsimp only [p]; fun_prop
  have hr := hSol.2.2.2.1.continuousOn.comp hc hp
  have hvr := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp hc hp
  have hv := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp hc hp
  have hu := (contDiffOn_partialU (n := 1)
    (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp hc hp
  have hF : ContinuousOn F (Icc a x) := hr.sqrt.mul (hv.const_mul μ)
  have hG : ContinuousOn G (Icc a x) :=
    ((hvr.const_mul μ).mul hu).div (hr.sqrt.const_mul 2)
      (fun s hs => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos s hs)).ne')
  have hder (s : ℝ) (hs : s ∈ Icc a x) : HasDerivWithinAt F (G s) (Icc a x) s := by
    have hcurve : HasDerivWithinAt p ((-1 : ℝ), (0 : ℝ)) (Icc a x) s :=
      (hasDerivWithinAt_id s _).neg.prodMk (hasDerivWithinAt_const s _ V)
    have hline {w : ℝ × ℝ → ℝ} (hw : DifferentiableWithinAt ℝ w D (p s)) :
        HasDerivWithinAt (fun t => w (p t)) (-partialU D w (p s)) (Icc a x) s := by
      have ht := hw.hasFDerivWithinAt.comp_hasDerivWithinAt s hcurve hp
      rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg] at ht
      exact ht
    have hrd := hline (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hp hs))
    have hφd := (hline (differentiableWithinAt_partialV
      (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1 (hp hs))).const_mul μ
    have hW := ((Model2.pDoubleNullSystem_iff.mp hSol).2.2.2.2.2.2 _ (hp hs)).1
    have hR := hpos s hs
    have h := ((hrd.sqrt hR.ne').mul hφd)
    convert h using 1
    dsimp only [G]
    field_simp [(Real.sqrt_pos.mpr hR).ne']
    rw [Real.sq_sqrt hR.le]
    linarith only [congrArg (μ * ·) hW]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax hF
    (fun s hs => (hder s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hG.intervalIntegrable_of_Icc hax)
  have hroot (s : ℝ) (hs : s ∈ Icc a x) :
      Real.sqrt L * Real.sqrt s ≤ Real.sqrt (r (p s)) := by
    rw [← Real.sqrt_mul hL.le]
    exact Real.sqrt_le_sqrt (hrows s hs).2.1
  have hForce (s : ℝ) (hs : s ∈ Icc a x) : |G s| ≤ M * W s := by
    have hs0 := ha.trans_le hs.1
    change |(μ * partialV D r (p s)) * partialU D φ (p s) /
      (2 * Real.sqrt (r (p s)))| ≤ _
    rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (H * (s ^ h + y ^ (2 * n - 1)) * (H / s)) /
          (2 * (Real.sqrt L * Real.sqrt s)) :=
        div_le_div₀ (by positivity) (mul_le_mul (hrows s hs).2.2.1 (hrows s hs).2.2.2
          (abs_nonneg _) (by positivity)) (by positivity)
          (mul_le_mul_of_nonneg_left (hroot s hs) (by norm_num))
      _ = _ := by
        have hpw : s * Real.sqrt s = s ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          calc
            _ = s ^ (1 : ℝ) * s ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hs0]; norm_num
        have hInv : (s * Real.sqrt s)⁻¹ = s ^ (-(3 / 2 : ℝ)) := by
          rw [hpw, Real.rpow_neg hs0.le]
        dsimp only [M, W]
        rw [← hInv]
        ring
  have hI (b : ℝ) : ContinuousOn (fun s : ℝ => s ^ b) (Icc a x) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl (ha.trans_le hs.1).ne')
  have hW : ContinuousOn W (Icc a x) := ((hI h).add continuousOn_const).mul (hI _)
  have hN : 0 < n := by linarith
  have hhLo : 23 / 8 ≤ h := by
    have hi : 1 / (2 * n) ≤ (1 / 8 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    dsimp [h]
    linarith
  have hY : 0 ≤ y := abs_nonneg V
  have htail : y ^ (2 * n - 1) * a ^ (-(1 / 2 : ℝ)) ≤ A ^ n * y ^ (n - 1) := by
    have hExp : 0 < h / (2 * n) := div_pos (by linarith) (by positivity)
    have hpw := Real.rpow_le_rpow (mul_nonneg hk.le (Real.rpow_nonneg hY _)) hmatch hExp.le
    rw [Real.mul_rpow hk.le (Real.rpow_nonneg hY _), ← Real.rpow_mul hY,
      show 2 * n / h * (h / (2 * n)) = 1 by
        field_simp [show h ≠ 0 by linarith], Real.rpow_one] at hpw
    have hyA : y ≤ A * a ^ (h / (2 * n)) := by
      dsimp only [A]
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hk _)).mpr (by linarith only [hpw])
    have hpow := Real.rpow_le_rpow hY hyA hN.le
    rw [Real.mul_rpow hA (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
      show h / (2 * n) * n = h / 2 by field_simp] at hpow
    have he : y ^ (2 * n - 1) = y ^ (n - 1) * y ^ n := by
      rw [← Real.rpow_add' hY (by linarith : n - 1 + n ≠ 0)]
      congr 1
      ring
    calc
      _ = y ^ (n - 1) * (y ^ n * a ^ (-(1 / 2 : ℝ))) := by rw [he, mul_assoc]
      _ ≤ y ^ (n - 1) * ((A ^ n * a ^ (h / 2)) * a ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = y ^ (n - 1) * (A ^ n * a ^ (h / 2 - 1 / 2)) := by
        rw [mul_assoc (A ^ n), ← Real.rpow_add ha]
        rfl
      _ ≤ y ^ (n - 1) * A ^ n := by
        gcongr
        exact mul_le_of_le_one_right (Real.rpow_nonneg hA _) (Real.rpow_le_one ha.le
          (hax.trans hx1) (by linarith))
      _ = _ := mul_comm _ _
  have hkernel : (∫ s in a..x, W s) ≤ x ^ (h - 1 / 2) + 2 * A ^ n * y ^ (n - 1) := by
    have hwpow : (∫ s in a..x, W s) =
        (∫ s in a..x, s ^ (h - 3 / 2)) +
          y ^ (2 * n - 1) * (∫ s in a..x, s ^ (-(3 / 2 : ℝ))) := by
      calc
        _ = ∫ s in a..x, s ^ (h - 3 / 2) + y ^ (2 * n - 1) * s ^ (-(3 / 2 : ℝ)) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hax]
          intro s hs
          dsimp only [W]
          rw [add_mul, ← Real.rpow_add (ha.trans_le hs.1),
            show h + -(3 / 2 : ℝ) = h - 3 / 2 by ring]
        _ = _ := by
          rw [intervalIntegral.integral_add ((hI _).intervalIntegrable_of_Icc hax)
            (((hI _).const_mul _).intervalIntegrable_of_Icc hax), intervalIntegral.integral_const_mul]
    have h1 := o2D2_positiveMoment (x := x) ha (show -1 < h - 3 / 2 by linarith)
    rw [show h - 3 / 2 + 1 = h - 1 / 2 by ring] at h1
    have h1' := h1.trans (div_le_self (Real.rpow_nonneg hx.le _) (show 1 ≤ h - 1 / 2 by linarith))
    have h2 := o2D2_negativeMoment ha hax (show -(3 / 2 : ℝ) < -1 by norm_num)
    have h2' : (∫ s in a..x, s ^ (-(3 / 2 : ℝ))) ≤ 2 * a ^ (-(1 / 2 : ℝ)) := by
      convert h2 using 1
      norm_num
      ring
    rw [hwpow]
    calc
      _ ≤ x ^ (h - 1 / 2) + y ^ (2 * n - 1) * (2 * a ^ (-(1 / 2 : ℝ))) :=
        add_le_add h1' (mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg hY _))
      _ = x ^ (h - 1 / 2) + 2 * (y ^ (2 * n - 1) * a ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using add_le_add_right
          (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2)) (x ^ (h - 1 / 2))
  have hIntegral : (∫ s in a..x, |G s|) ≤
      M * (x ^ (h - 1 / 2) + 2 * A ^ n * y ^ (n - 1)) := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hax (hG.abs.intervalIntegrable_of_Icc hax)
      ((hW.const_mul M).intervalIntegrable_of_Icc hax) hForce
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hkernel hM.le)
  have hfx : F x = F a + ∫ s in a..x, G s := by rw [hFTC]; ring
  have hb : Real.sqrt L * Real.sqrt x * |f x| ≤
      M * x ^ (h - 1 / 2) + (H + 2 * M * A ^ n) * y ^ (n - 1) := by
    calc
      _ ≤ |F x| := by
        simp only [F, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hroot x ⟨hax, le_rfl⟩) (abs_nonneg _)
      _ ≤ |F a| + (∫ s in a..x, |G s|) := by
        rw [hfx]
        exact (abs_add_le _ _).trans (add_le_add_right
          (intervalIntegral.abs_integral_le_integral_abs hax) _)
      _ ≤ _ := (add_le_add hdatum hIntegral).trans_eq (by ring)
  have heq : x ^ (h - 1 / 2) = Real.sqrt x * x ^ (h - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    congr 1
    ring
  have heq' : Real.sqrt x * x ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hCeq : Real.sqrt L * C = M + H + 2 * M * A ^ n := by
    dsimp only [C]
    field_simp [(Real.sqrt_pos.mpr hL).ne']
  have hC1 : M ≤ Real.sqrt L * C := by
    rw [hCeq]
    linarith only [show 0 ≤ 2 * M * A ^ n by positivity, hH]
  have hC2 : H + 2 * M * A ^ n ≤ Real.sqrt L * C := by rw [hCeq]; linarith only [hM]
  apply le_of_mul_le_mul_left _ (mul_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hx))
  calc
    _ ≤ M * x ^ (h - 1 / 2) + (H + 2 * M * A ^ n) * y ^ (n - 1) := hb
    _ ≤ (Real.sqrt L * C) * x ^ (h - 1 / 2) + (Real.sqrt L * C) * y ^ (n - 1) := by gcongr
    _ = _ := calc
      _ = (Real.sqrt L * C) * (Real.sqrt x * x ^ (h - 1)) +
          (Real.sqrt L * C) * y ^ (n - 1) * (Real.sqrt x * x ^ (-(1 / 2 : ℝ))) := by
        rw [heq, heq', mul_one]
      _ = _ := by ring

end CriticalCollapse.O2Chain
