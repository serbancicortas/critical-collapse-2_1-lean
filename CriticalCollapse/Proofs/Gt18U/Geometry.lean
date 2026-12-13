module

public import CriticalCollapse.Proofs.Gt18U.LapseEnergy

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- Graph node GT-18p (GENERAL-THEORY L.1238–1240): explicit centre coefficient in lapse reconstruction. -/
theorem lapse_outgoing_explicit {Λ d K c m : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤
        (8 * K / m) * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d +
        ∫ v in p.1..p.2,
          |partialV (CentreExt.centreTriangle 0 d)
            (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)| := by
  let h := B.comparison
  let C := 8 * K / m
  have hC : 0 ≤ C := by positivity
  let D := CentreExt.centreTriangle 0 d
  have hcentre := centre_lapse_explicit hm B
  have hr₁ : ContDiffOn ℝ 2 r₁ D := h.left.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := h.right.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) h.left.2.1).continuousOn
  have hω₁ := h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')
  have hω₂ := h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')
  intro s hs p hp
  have hMb : BddAbove ((fun q => |partialV D (delta r₁ r₂) q|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hrv.abs.mono (pastTriangle_subset s d))
  have hdiag : (p.1, p.1) ∈ pastTriangle s d :=
    ⟨hp.1, hp.2.1, le_rfl, hp.2.2.1.trans hp.2.2.2⟩
  have hMd : |partialV D (delta r₁ r₂) (p.1, p.1)| ≤ radiusDerivativeMax D r₁ r₂ s d :=
    le_csSup hMb ⟨(p.1, p.1), hdiag, rfl⟩
  have hc := (hcentre p.1 ⟨hp.1, hp.2.2.1.trans hp.2.2.2⟩).trans
    (mul_le_mul_of_nonneg_left hMd hC)
  have hrec := gt18p_diagonal_reconstruction h.left.2.1
    (hω₁.of_le (by norm_num)) (hω₂.of_le (by norm_num)) (pastTriangle_subset s d hp)
  change |delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p| ≤ _
  rw [hrec]
  exact (abs_add_le _ _).trans (add_le_add hc
    (intervalIntegral.abs_integral_le_integral_abs hp.2.2.1))
/-- Graph node GT-18p (GENERAL-THEORY L.1245): explicit geometry component coefficient. -/
theorem geometry_components_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s d ≤
        (1 + c⁻¹) * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d + logLapseMax Ω₁ Ω₂ s d := by
  let h := B.comparison
  have hnorm := normalized_radius_explicit hd hc B d ⟨hd.le, le_rfl⟩
  intro s hs
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, hd.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    have hr := (radiusDerivativeMax_bounds h hs).2 p hp
    have hn := hnorm s hs p hp
    have hω := logLapseMax_point_bound h hp
    nlinarith


/-- GENERAL-THEORY L.1232: explicit radius bootstrap coefficient. -/
noncomputable def radiusBootstrapConstant (K c m : ℝ) : ℝ :=
  parameterConstant K m * K * c⁻¹ * K + parameterConstant K m * K * K

/-- Graph node GT-18p (GENERAL-THEORY L.1232–1245): explicit radius supremum bootstrap. -/
theorem radius_sup_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d ≤
        radiusBootstrapConstant k c m * s * (radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d + logLapseMax Ω₁ Ω₂ s d) := by
  let h := BC.comparison
  let D := CentreExt.centreTriangle 0 d
  let N := c⁻¹
  have hN : 0 ≤ N := inv_nonneg.mpr hc.le
  have hnorm := normalized_radius_explicit hd hc BC d ⟨hd.le, le_rfl⟩
  let L := k
  have hL : 0 ≤ L := hk
  have hlog : ∀ p ∈ D, |delta Ω₁ Ω₂ p| ≤ L * |Real.log (Ω₁ p) - Real.log (Ω₂ p)| := by
    intro p hp
    exact lapse_difference_bound (h.left.2.2.2.2.2.1 p hp) (h.right.2.2.2.2.2.1 p hp)
      ((le_abs_self _).trans (BC.lapse_left.value p hp))
      ((le_abs_self _).trans (BC.lapse_right.value p hp))
  let U := k
  let R₁ := k
  let R₂ := k
  have hU : 0 ≤ U := hk
  have hR₁ : 0 ≤ R₁ := hk
  have hR₂ : 0 ≤ R₂ := hk
  have hUb := BC.lapse_left.value
  have hR₁b := BC.radius_left.value
  have hR₂b := BC.radius_right.value
  let P := parameterConstant k m
  have hΛ : |Λ / 2| ≤ P := equation_parameter_bound hd hk hm BC
  have hP : 0 ≤ P := (abs_nonneg _).trans hΛ
  let A := P * U * N * R₁
  let B := P * R₂ * L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := A + B
  have hK : 0 ≤ K := add_nonneg hA hB
  have hAK : A ≤ K := le_add_of_nonneg_right hB
  have hBK : B ≤ K := le_add_of_nonneg_left hA
  intro s hs
  let M := radiusDerivativeMax D r₁ r₂ s d
  let W := logLapseMax Ω₁ Ω₂ s d
  have hM : 0 ≤ M := (radiusDerivativeMax_bounds h hs).1
  have hW : 0 ≤ W := logLapseMax_nonneg h hs
  have hforce : ∀ q ∈ pastTriangle s d,
      |(Λ / 2) * (Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q)| ≤ K * (M + W) := by
    intro q hq
    have hqD := pastTriangle_subset s d hq
    have hr : |delta r₁ r₂ q| ≤ N * R₁ * M := by
      by_cases he : q.1 = q.2
      · have hdiag : q = (q.1, q.1) := by ext <;> simp [he]
        have hz : delta r₁ r₂ q = 0 := by
          rw [hdiag]
          simp [delta, h.regular_left.radiusZero q.1
            ⟨hq.1, le_rfl, hq.2.2.1.trans hq.2.2.2⟩,
            h.regular_right.radiusZero q.1 ⟨hq.1, le_rfl, hq.2.2.1.trans hq.2.2.2⟩]
        rw [hz, abs_zero]
        positivity
      · have hp := h.radius_left_positive q hqD (lt_of_le_of_ne hq.2.2.1 he)
        have hi := (div_le_iff₀ hp).1 (hnorm s hs q hq)
        have hb : r₁ q ≤ R₁ := (le_abs_self _).trans (hR₁b q hqD)
        have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg hN hM)
        nlinarith
    have hΩ : |delta Ω₁ Ω₂ q| ≤ L * W :=
      (hlog q hqD).trans (mul_le_mul_of_nonneg_left (logLapseMax_point_bound h hq) hL)
    have hUq := hUb q hqD
    have hR₂q := hR₂b q hqD
    have htri : |Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q| ≤
        |Ω₁ q| * |delta r₁ r₂ q| + |r₂ q| * |delta Ω₁ Ω₂ q| := by
      simpa only [abs_mul] using abs_add_le (Ω₁ q * delta r₁ r₂ q) (r₂ q * delta Ω₁ Ω₂ q)
    calc
      _ = |Λ / 2| * |Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q| := abs_mul _ _
      _ ≤ |Λ / 2| * (|Ω₁ q| * |delta r₁ r₂ q| + |r₂ q| * |delta Ω₁ Ω₂ q|) :=
        mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ ≤ |Λ / 2| * (U * (N * R₁ * M) + R₂ * (L * W)) := by gcongr
      _ ≤ P * (U * (N * R₁ * M) + R₂ * (L * W)) := by gcongr
      _ = A * M + B * W := by dsimp [A, B]; ring
      _ ≤ K * M + K * W := add_le_add (mul_le_mul_of_nonneg_right hAK hM)
        (mul_le_mul_of_nonneg_right hBK hW)
      _ = _ := by ring
  have hpoint : ∀ p ∈ pastTriangle s d, |partialV D (delta r₁ r₂) p| ≤ K * s * (M + W) := by
    intro p hp
    have hrec := gt18p_radius_integral (u := p.1) (v := p.2) hd h.left h.right h.same_radius
      (pastTriangle_subset s d hp)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := p.1) (C := K * (M + W))
      (f := fun x => (Λ / 2) * (Ω₁ (x, p.2) * delta r₁ r₂ (x, p.2) +
        r₂ (x, p.2) * delta Ω₁ Ω₂ (x, p.2))) (by
        intro x hx
        rw [uIoc_of_le hp.1] at hx
        exact hforce (x, p.2) ⟨hx.1.le, hx.2.trans hp.2.1,
          hx.2.trans hp.2.2.1, hp.2.2.2⟩)
    have hi : |partialV D (delta r₁ r₂) p| ≤ K * (M + W) * p.1 := by
      rw [hrec]
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hp.1] using hn
    have hm := mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hK (add_nonneg hM hW))
    nlinarith
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, hd.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    exact hpoint p hp


/-- Graph node GT-18p (GENERAL-THEORY L.1238–1245): explicit lapse supremum bootstrap. -/
theorem lapse_sup_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hK : 0 ≤ K) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      logLapseMax Ω₁ Ω₂ s d ≤
        (8 * K / m) * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d +
        (lapseEnergyConstant K c m + 1) * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d) +
        (lapseEnergyConstant K c m + 1) * d * logLapseMax Ω₁ Ω₂ s d := by
  have hout := lapse_outgoing_explicit hK hm B
  have hint := lapse_L1_small_explicit hd hd1 hK hc hm B
  intro s hs
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, hd.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    exact (hout s hs p hp).trans (by linarith [hint s hs p hp])

/-- GENERAL-THEORY L.1245: explicit geometry coefficient. -/
noncomputable def geometryConstant (K c m : ℝ) : ℝ :=
  4 * (1 + c⁻¹) * (lapseEnergyConstant K c m + 1)

/-- GENERAL-THEORY L.1245–1246: explicit geometry absorption width. -/
noncomputable def geometryWidth (K c m : ℝ) : ℝ :=
  (2 * (1 + (lapseEnergyConstant K c m + 1) +
    (1 + 2 * (8 * K / m)) * radiusBootstrapConstant K c m))⁻¹

/-- Graph node GT-18p (GENERAL-THEORY L.1245–1246): positivity and both
numerical absorption inequalities for the explicit geometry width. -/
theorem geometryWidth_bounds {K c m : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hm : 0 < m) :
    0 < geometryWidth K c m ∧
    (lapseEnergyConstant K c m + 1) * geometryWidth K c m ≤ 1 / 2 ∧
    (1 + 2 * (8 * K / m)) * radiusBootstrapConstant K c m * geometryWidth K c m ≤ 1 / 2 := by
  let C := lapseEnergyConstant K c m + 1
  let R := 8 * K / m
  let A := radiusBootstrapConstant K c m
  have hC : 0 ≤ C := by dsimp [C]; linarith [lapseEnergyConstant_nonneg (K := K) (m := m) hc]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hP : 0 ≤ parameterConstant K m := by unfold parameterConstant; positivity
  have hA : 0 ≤ A := by dsimp [A, radiusBootstrapConstant]; positivity
  let T := 1 + C + (1 + 2 * R) * A
  have hT : 0 < T := by dsimp [T]; positivity
  have hw : 0 < geometryWidth K c m := by change 0 < (2 * T)⁻¹; positivity
  have he : T * geometryWidth K c m = 1 / 2 := by change T * (2 * T)⁻¹ = _; field_simp
  have hCT : C ≤ T := by dsimp [T]; nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + 2 * R) hA]
  have hAT : (1 + 2 * R) * A ≤ T := by dsimp [T]; linarith
  exact ⟨hw, (mul_le_mul_of_nonneg_right hCT hw.le).trans_eq he,
    (mul_le_mul_of_nonneg_right hAT hw.le).trans_eq he⟩

/-- Graph node GT-18p#delta-geometry-log-estimates (GENERAL-THEORY L.1245–1246):
geometry estimate on the explicit bounded-family absorption width. -/
theorem geometry_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hK : 0 ≤ K) (hc : 0 < c) (hm : 0 < m) (hdw : d ≤ geometryWidth K c m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s d ≤
        geometryConstant K c m * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d) := by
  let h := B.comparison
  let N := c⁻¹
  let A := radiusBootstrapConstant K c m
  let R := 8 * K / m
  let C := lapseEnergyConstant K c m + 1
  have hN : 0 ≤ N := inv_nonneg.mpr hc.le
  have hC : 0 ≤ C := by dsimp [C]; linarith [lapseEnergyConstant_nonneg (K := K) (m := m) hc]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hP : 0 ≤ parameterConstant K m := by unfold parameterConstant; positivity
  have hA : 0 ≤ A := by dsimp [A, radiusBootstrapConstant]; positivity
  have hY := geometry_components_explicit hd hc B
  have hrad := radius_sup_explicit hd hK hc hm B
  have hlapse := lapse_sup_explicit hd hd1 hK hc hm B
  obtain ⟨hw, hCd', hAs'⟩ := geometryWidth_bounds hK hc hm
  intro s hs
  have hCd : C * d ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hdw hC).trans hCd'
  have hAs : (1 + 2 * R) * A * s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hs.2.trans hdw) (by positivity)).trans hAs'
  let M := radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d
  let W := logLapseMax Ω₁ Ω₂ s d
  let E := scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d
  have hM : 0 ≤ M := (radiusDerivativeMax_bounds h hs).1
  have hW : 0 ≤ W := logLapseMax_nonneg h hs
  have hMr := hrad s hs
  have hWr := hlapse s hs
  change M ≤ A * s * (M + W) at hMr
  change W ≤ R * M + C * Real.sqrt E + C * d * W at hWr
  have hsmallW := mul_le_mul_of_nonneg_right hCd hW
  have hWbound : W ≤ 2 * R * M + 2 * C * Real.sqrt E := by nlinarith
  have hstep := mul_le_mul_of_nonneg_left hMr (show 0 ≤ 1 + 2 * R by positivity)
  have hsmallSum := mul_le_mul_of_nonneg_right hAs (add_nonneg hM hW)
  have hsum : M + W ≤ 4 * C * Real.sqrt E := by nlinarith
  calc
    _ ≤ (1 + N) * M + W := hY s hs
    _ ≤ (1 + N) * (M + W) := by nlinarith [mul_nonneg hN hW]
    _ ≤ (1 + N) * (4 * C * Real.sqrt E) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold geometryConstant; ring

end CriticalCollapse.Gt18U
