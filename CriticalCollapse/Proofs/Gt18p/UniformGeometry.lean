module

public import CriticalCollapse.Proofs.Gt18p.UniformBounds

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming lapse squared L1 bound is uniform before restricting the width. -/
theorem gt18p_lapse_L1_sq_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 a)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ^ 2 ≤
      K * a * scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a +
        K * a ^ 4 * logLapseMax Ω₁ Ω₂ s a ^ 2 := by
  obtain ⟨K, hK, hforceU⟩ := gt18p_lapse_forcing_energy_uniform hd H
  refine ⟨K, hK, ?_⟩
  intro a ha had
  let D := CentreExt.centreTriangle 0 a
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  have h := H.restrict ha had
  have hforce := hforceU a ha had
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  intro s hs p hp
  rcases p with ⟨u, v⟩
  have hvol := volterra_gap_L1_triangle_sq hs.1 hs.2 hp hFc
  have hactual : (∫ y in u..v, |partialV D
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, y)|) =
      ∫ y in u..v, |∫ x in 0..u, F (x, y)| := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hp.2.2.1] at hy
    exact congrArg abs (gt18p_lapse_volterra ha h (show (u, y) ∈ D from
      ⟨hp.1, hy.1, hy.2.trans hp.2.2.2⟩))
  rw [hactual]
  have hm := mul_le_mul_of_nonneg_left (hforce s hs) ha.le
  nlinarith [hvol]

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming lapse L1 constant is fixed before the restricted width and slice. -/
theorem gt18p_lapse_L1_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 a)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ≤
      C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a) +
        C * a * logLapseMax Ω₁ Ω₂ s a := by
  obtain ⟨K, hK, hboundU⟩ := gt18p_lapse_L1_sq_uniform hd H
  let C := K + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hC2 : K ≤ C ^ 2 := by dsimp [C]; nlinarith [sq_nonneg K]
  refine ⟨C, hC, ?_⟩
  intro a ha had ha1
  have h := H.restrict ha had
  have hbound := hboundU a ha had
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self ha.le ha1]
  have ha4 : a ^ 4 ≤ a ^ 2 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha2)]
  intro s hs p hp
  let B := scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a
  let M := logLapseMax Ω₁ Ω₂ s a
  have hB : 0 ≤ B := scalarBulk_nonneg h hs
  have hM : 0 ≤ M := logLapseMax_nonneg h hs
  have h₁ := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hK hB)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 hK) (sq_nonneg M)
  have h₃ := mul_le_mul_of_nonneg_right hC2 hB
  have h₄ := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg a) (sq_nonneg M))
  have hroot := Real.sq_sqrt hB
  have hright : 0 ≤ C * Real.sqrt B + C * a * M := by positivity
  have hcross : 0 ≤ (C * Real.sqrt B) * (C * a * M) := by positivity
  have hi := hbound s hs p hp
  have hn : 0 ≤ ∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 a)
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)| :=
    intervalIntegral.integral_nonneg_of_forall hp.2.2.1 (fun _ => abs_nonneg _)
  nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the radius supremum bootstrap constant is chosen before the restricted width. -/
theorem gt18p_radius_sup_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ s ∈ Icc 0 a,
      radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a ≤
        K * s * (radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a) := by
  obtain ⟨N, hN, hnormU⟩ := gt18p_normalized_radius_uniform hd H
  obtain ⟨L, hL, hlogU⟩ := gt18p_lapse_log_lipschitz H.left H.right
  obtain ⟨U, hU, hUbU⟩ := continuousOn_triangle_abs_bound H.left.2.2.1.continuousOn
  obtain ⟨R₁, hR₁, hR₁bU⟩ := continuousOn_triangle_abs_bound H.left.2.2.2.1.continuousOn
  obtain ⟨R₂, hR₂, hR₂bU⟩ := continuousOn_triangle_abs_bound H.right.2.2.2.1.continuousOn
  let A := |Λ / 2| * U * N * R₁
  let B := |Λ / 2| * R₂ * L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := A + B
  have hK : 0 ≤ K := add_nonneg hA hB
  have hAK : A ≤ K := le_add_of_nonneg_right hB
  have hBK : B ≤ K := le_add_of_nonneg_left hA
  refine ⟨K, hK, ?_⟩
  intro a ha had
  let D := CentreExt.centreTriangle 0 a
  have h := H.restrict ha had
  have hsub : D ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hnorm := hnormU a ha had
  have hlog : ∀ p ∈ D, |delta Ω₁ Ω₂ p| ≤ L * |Real.log (Ω₁ p) - Real.log (Ω₂ p)| :=
    fun p hp => hlogU p (hsub hp)
  have hUb : ∀ p ∈ D, |Ω₁ p| ≤ U := fun p hp => hUbU p (hsub hp)
  have hR₁b : ∀ p ∈ D, |r₁ p| ≤ R₁ := fun p hp => hR₁bU p (hsub hp)
  have hR₂b : ∀ p ∈ D, |r₂ p| ≤ R₂ := fun p hp => hR₂bU p (hsub hp)
  intro s hs
  let M := radiusDerivativeMax D r₁ r₂ s a
  let W := logLapseMax Ω₁ Ω₂ s a
  have hM : 0 ≤ M := (radiusDerivativeMax_bounds h hs).1
  have hW : 0 ≤ W := logLapseMax_nonneg h hs
  have hforce : ∀ q ∈ pastTriangle s a,
      |(Λ / 2) * (Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q)| ≤ K * (M + W) := by
    intro q hq
    have hqD := pastTriangle_subset s a hq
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
      _ = A * M + B * W := by dsimp [A, B]; ring
      _ ≤ K * M + K * W := add_le_add (mul_le_mul_of_nonneg_right hAK hM)
        (mul_le_mul_of_nonneg_right hBK hW)
      _ = _ := by ring
  have hpoint : ∀ p ∈ pastTriangle s a, |partialV D (delta r₁ r₂) p| ≤ K * s * (M + W) := by
    intro p hp
    have hrec := gt18p_radius_integral (u := p.1) (v := p.2) ha h.left h.right h.same_radius
      (pastTriangle_subset s a hp)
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
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    exact hpoint p hp

/-- Graph node GT-18p#delta-geometry-log-estimates:
the component bound for Y is uniform before the restricted width. -/
theorem gt18p_geometry_components_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ N ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ s ∈ Icc 0 a,
      geometryMax (CentreExt.centreTriangle 0 a) Ω₁ Ω₂ r₁ r₂ s a ≤
        (1 + N) * radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a := by
  obtain ⟨N, hN, hnormU⟩ := gt18p_normalized_radius_uniform hd H
  refine ⟨N, hN, ?_⟩
  intro a ha had s hs
  have h := H.restrict ha had
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    have hr := (radiusDerivativeMax_bounds h hs).2 p hp
    have hn := hnormU a ha had s hs p hp
    have hω := logLapseMax_point_bound h hp
    nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the lapse supremum bootstrap constants are chosen before restricting the width. -/
theorem gt18p_lapse_sup_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ R ≥ 0, ∃ C ≥ 0, ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      logLapseMax Ω₁ Ω₂ s a ≤
        R * radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a +
        C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a) +
        C * a * logLapseMax Ω₁ Ω₂ s a := by
  obtain ⟨R, hR, hcentreU⟩ := gt18p_centre_lapse_uniform hd H
  obtain ⟨C, hC, hL1U⟩ := gt18p_lapse_L1_uniform hd H
  refine ⟨R, hR, C, hC, ?_⟩
  intro a ha had ha1 s hs
  have h := H.restrict ha had
  have hω₁ := h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')
  have hω₂ := h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    have hdiag : (p.1, p.1) ∈ pastTriangle s a :=
      ⟨hp.1, hp.2.1, le_rfl, hp.2.2.1.trans hp.2.2.2⟩
    have hr := (radiusDerivativeMax_bounds h hs).2 (p.1, p.1) hdiag
    have hc := (hcentreU a ha had p.1 ⟨hp.1, hp.2.2.1.trans hp.2.2.2⟩).trans
      (mul_le_mul_of_nonneg_left hr hR)
    have hrec := gt18p_diagonal_reconstruction h.left.2.1
      (hω₁.of_le (by norm_num)) (hω₂.of_le (by norm_num)) (pastTriangle_subset s a hp)
    have hout : |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤
        R * radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a +
        ∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 a)
          (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)| := by
      change |delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p| ≤ _
      rw [hrec]
      exact (abs_add_le _ _).trans (add_le_add hc (intervalIntegral.abs_integral_le_integral_abs hp.2.2.1))
    exact hout.trans (by linarith [hL1U a ha had ha1 s hs p hp])

/-- Graph node GT-18p#delta-geometry-log-estimates:
a positive width and geometric estimate are fixed from the ambient solutions before
all smaller widths and slices. In particular this is a nonvacuous local Y estimate. -/
theorem gt18p_geometry_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ δ₁ > 0, ∃ K ≥ 0, δ₁ ≤ d ∧ δ₁ ≤ 1 ∧ ∀ a, 0 < a → a ≤ δ₁ → ∀ s ∈ Icc 0 a,
      geometryMax (CentreExt.centreTriangle 0 a) Ω₁ Ω₂ r₁ r₂ s a ≤
        K * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a) := by
  obtain ⟨N, hN, hYU⟩ := gt18p_geometry_components_uniform hd H
  obtain ⟨A, hA, hradU⟩ := gt18p_radius_sup_uniform hd H
  obtain ⟨R, hR, C, hC, hlapseU⟩ := gt18p_lapse_sup_uniform hd H
  obtain ⟨ε, hε, hCε, hAε⟩ := gt18p_bootstrap_width hA hR hC
  let δ₁ := min d (min 1 ε)
  have hδ : 0 < δ₁ := lt_min hd (lt_min (by norm_num) hε)
  have hδd : δ₁ ≤ d := min_le_left _ _
  have hδ1 : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ₁ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₁, hδ, 4 * (1 + N) * C, by positivity, hδd, hδ1, ?_⟩
  intro a ha haδ s hs
  have had := haδ.trans hδd
  have ha1 := haδ.trans hδ1
  have haε := haδ.trans hδε
  have h := H.restrict ha had
  let M := radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a
  let W := logLapseMax Ω₁ Ω₂ s a
  let B := scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a
  have hM : 0 ≤ M := (radiusDerivativeMax_bounds h hs).1
  have hW : 0 ≤ W := logLapseMax_nonneg h hs
  have hMr := hradU a ha had s hs
  have hWr := hlapseU a ha had ha1 s hs
  have hCd : C * a ≤ 1 / 2 := (mul_le_mul_of_nonneg_left haε hC).trans hCε
  have hAs : (1 + 2 * R) * A * s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hs.2.trans haε) (by positivity)).trans hAε
  have hsmallW := mul_le_mul_of_nonneg_right hCd hW
  have hWbound : W ≤ 2 * R * M + 2 * C * Real.sqrt B := by nlinarith
  have hstep := mul_le_mul_of_nonneg_left hMr (show 0 ≤ 1 + 2 * R by positivity)
  have hsmallSum := mul_le_mul_of_nonneg_right hAs (add_nonneg hM hW)
  have hsum : M + W ≤ 4 * C * Real.sqrt B := by nlinarith
  calc
    _ ≤ (1 + N) * M + W := hYU a ha had s hs
    _ ≤ (1 + N) * (M + W) := by nlinarith [mul_nonneg hN hW]
    _ ≤ (1 + N) * (4 * C * Real.sqrt B) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the source-power lapse L2 estimate has one constant fixed before all restricted widths. -/
theorem gt18p_lapse_L2_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a, partialV (CentreExt.centreTriangle 0 a)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      K * a * scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a +
        K * a ^ 2 * logLapseMax Ω₁ Ω₂ s a ^ 2 := by
  obtain ⟨K, hK, hforceU⟩ := gt18p_lapse_forcing_energy_uniform hd H
  refine ⟨K, hK, ?_⟩
  intro a ha had ha1 s hs
  let D := CentreExt.centreTriangle 0 a
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  have h := H.restrict ha had
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  have hvol := volterra_gap_L2_triangle hs.1 hs.2 ha hFc
  have hactual : (∫ u in 0..s, ∫ v in u..a,
      partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) =
      ∫ u in 0..s, ∫ v in u..a, incomingIntegral F (u, v) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    change partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2 =
      incomingIntegral F (u, v) ^ 2
    rw [gt18p_lapse_volterra ha h (show (u, v) ∈ D from ⟨hu.1, hv.1, hv.2⟩)]
  have hm := mul_le_mul_of_nonneg_left (hforceU a ha had s hs) ha.le
  have hi : (∫ u in 0..s, ∫ v in u..a,
      partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      K * a * scalarBulk D r₁ (delta φ₁ φ₂) s a + K * a ^ 4 * logLapseMax Ω₁ Ω₂ s a ^ 2 := by
    rw [hactual]
    nlinarith [hvol]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self ha.le ha1]
  have ha4 : a ^ 4 ≤ a ^ 2 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha2)]
  exact hi.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 hK) (sq_nonneg _)))

/-- Graph node GT-18p#delta-geometry-log-estimates:
all three geometry/log estimates, with the positive local width and common constant
chosen from the ambient classical solutions before every restricted width and slice.
Only the outgoing log-lapse derivative appears in the estimates. -/
theorem gt18p_deltaGeometryLogEstimates {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ δ₁ > 0, ∃ C ≥ 0, δ₁ ≤ d ∧ δ₁ ≤ 1 ∧ ∀ a, 0 < a → a ≤ δ₁ → ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a, partialV (CentreExt.centreTriangle 0 a)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
        C * a * scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a +
          C * a ^ 2 * logLapseMax Ω₁ Ω₂ s a ^ 2 ∧
      (∀ p ∈ pastTriangle s a, (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 a)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ≤
        C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a) +
          C * a * logLapseMax Ω₁ Ω₂ s a) ∧
      geometryMax (CentreExt.centreTriangle 0 a) Ω₁ Ω₂ r₁ r₂ s a ≤
        C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a) := by
  obtain ⟨δ₁, hδ, Y, hY, hδd, hδ1, hYU⟩ := gt18p_geometry_uniform hd H
  obtain ⟨L, hL, hL1U⟩ := gt18p_lapse_L1_uniform hd H
  obtain ⟨K, hK, hL2U⟩ := gt18p_lapse_L2_uniform hd H
  let C := max Y (max L K)
  have hYC : Y ≤ C := le_max_left _ _
  have hLC : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := hY.trans hYC
  refine ⟨δ₁, hδ, C, hC, hδd, hδ1, ?_⟩
  intro a ha haδ s hs
  have had := haδ.trans hδd
  have ha1 := haδ.trans hδ1
  have h := H.restrict ha had
  have hB := scalarBulk_nonneg h hs
  have hM := logLapseMax_nonneg h hs
  refine ⟨?_, ?_, ?_⟩
  · exact (hL2U a ha had ha1 s hs).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC ha.le) hB)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (sq_nonneg a)) (sq_nonneg _)))
  · intro p hp
    exact (hL1U a ha had ha1 s hs p hp).trans (add_le_add
      (mul_le_mul_of_nonneg_right hLC (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC ha.le) hM))
  · exact (hYU a ha haδ s hs).trans (mul_le_mul_of_nonneg_right hYC (Real.sqrt_nonneg _))

end Gt18p
end CriticalCollapse
