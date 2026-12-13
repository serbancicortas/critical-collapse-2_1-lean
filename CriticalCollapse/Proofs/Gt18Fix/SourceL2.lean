module

public import CriticalCollapse.Proofs.Gt18Fix.ForcingBounds
public import CriticalCollapse.Proofs.Gt18Fix.UniformAnalysis
public import CriticalCollapse.Proofs.Gt18Fix.FluxBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
the source's weighted L² norm is bounded by scalar bulk energy and the two
geometry component suprema, with one constant before all smaller widths. -/
theorem gt18p_source_L2_preGeometry {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a ≤
        C * (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
          (radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a) ^ 2) := by
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let ω := delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))
  let T := partialT D (delta r₁ r₂)
  let V := partialV D T
  let e := fun p => r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2)
  let z := partialV D ω
  let b := fun p => T p ^ 2 / r₁ p
  let q := fun p => scalarSource D r₁ r₂ φ₂ p ^ 2 / r₁ p
  obtain ⟨Cs, hCs, hCsb⟩ := gt18p_source_structure hd H.left H.right H.regular_left H.regular_right H.radius_left_positive
  obtain ⟨N, hN, hNb⟩ := gt18p_normalized_radius_ambient hd H
  obtain ⟨R, hR, hRb⟩ := continuousOn_triangle_abs_bound H.left.2.2.2.1.continuousOn
  obtain ⟨Q, hQ, hQb⟩ := gt18p_radiusTime_forcing_sq hd H
  obtain ⟨K, hK, hKb⟩ := gt18p_lapse_L2_ambient hd H
  obtain ⟨c, hc, hcb⟩ := gt18p_radiusTime_L2_uniform hd H
  let P := 3 * Cs ^ 2 * (N ^ 2 + 1) * R
  let J := Q * (K + 1) / c
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have ht : ContDiffOn ℝ 1 T D := radiusTime_contDiff H
  have hVc : ContinuousOn V D := (contDiffOn_partialV (n := 0) ht H.left.2.1).continuousOn
  have hω : ContDiffOn ℝ 2 ω D :=
    (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).sub
      (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne'))
  have hzc := (contDiffOn_partialV (n := 1) hω H.left.2.1).continuousOn
  have hψ : ContDiffOn ℝ 2 ψ D := H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ H.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ H.left.2.1).continuousOn
  have hEc : ContinuousOn e D := H.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have hqc : ContinuousOn q D := gt18p_source_density_continuous hd H
  obtain ⟨c0, hc0, hc0b⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  obtain ⟨Kt, -, hKtb⟩ := exists_gap_bound_of_diagonal_zero ht (fun t ht => radiusTime_zero H ht)
  have hbc : ContinuousOn b D := continuousOn_sq_div_radius hc0 ht.continuousOn
    H.left.2.2.2.1.continuousOn hc0b
    (fun t ht => H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩) hKtb
  have hrd : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hrdc := (contDiffOn_partialV (n := 1) hrd H.left.2.1).continuousOn
  have hωc := hω.continuousOn
  refine ⟨P + 3 * Cs ^ 2 * J, by positivity, ?_⟩
  intro a ha had ha1 s hs
  have haD : a ∈ Icc 0 d := ⟨ha.le, had⟩
  have hsub : CentreExt.centreTriangle 0 a ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  let M := radiusDerivativeMax D r₁ r₂ s a
  let W := logLapseMax Ω₁ Ω₂ s a
  let X := M + W
  let B := scalarBulk D r₁ ψ s a
  have hM : 0 ≤ M := (componentMax_bounds haD hs hrdc).1
  have hW : 0 ≤ W := (componentMax_bounds haD hs hωc).1
  have hX : 0 ≤ X := add_nonneg hM hW
  have hB : 0 ≤ B := by
    rw [show B = scalarBulk (CentreExt.centreTriangle 0 a) r₁ ψ s a from (scalarBulk_restrict ha had hs H).symm]
    exact scalarBulk_nonneg (H.restrict ha had) hs
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
  have hMX : M ^ 2 ≤ X ^ 2 := by dsimp [X]; nlinarith only [hM, hW]
  have hWX : W ^ 2 ≤ X ^ 2 := by dsimp [X]; nlinarith only [hM, hW]
  have hforce : (∫ u in 0..s, ∫ v in u..a, V (u, v) ^ 2) ≤
      Q * ((∫ u in 0..s, ∫ _v in u..a, X ^ 2) +
        (∫ u in 0..s, ∫ v in u..a, z (u, v) ^ 2) + B) := by
    have hfp : ∀ p ∈ pastTriangle s a, V p ^ 2 ≤ Q * (X ^ 2 + z p ^ 2 + e p) := by
      intro p hp
      have hh := hQb a haD s hs p hp
      change V p ^ 2 ≤ Q * (X ^ 2 + z p ^ 2 + r₁ p * partialV D ψ p ^ 2) at hh
      have hr0 := H.regular_left.radiusNonneg p (hsub (pastTriangle_subset s a hp))
      have hle : X ^ 2 + z p ^ 2 + r₁ p * partialV D ψ p ^ 2 ≤ X ^ 2 + z p ^ 2 + e p := by
        dsimp [e]
        nlinarith only [mul_nonneg hr0 (sq_nonneg (partialU D ψ p))]
      exact hh.trans (mul_le_mul_of_nonneg_left hle hQ)
    have hi := past_integral_mono hs.1 hs.2 ((hVc.pow 2).mono hsub)
      ((((continuousOn_const.add (hzc.pow 2)).add hEc).const_mul Q).mono hsub) hfp
    simp only [intervalIntegral.integral_const_mul] at hi
    change (∫ u in 0..s, ∫ v in u..a, V (u, v) ^ 2) ≤
      Q * (∫ u in 0..s, ∫ v in u..a, (X ^ 2 + z (u, v) ^ 2 + e (u, v))) at hi
    rw [past_integral_add hs.1 hs.2 (f := fun p => X ^ 2 + z p ^ 2) (g := e)
        ((continuousOn_const.add (hzc.pow 2)).mono hsub) (hEc.mono hsub),
      past_integral_add hs.1 hs.2 (f := fun _ => X ^ 2) (g := fun p => z p ^ 2)
        continuousOn_const ((hzc.pow 2).mono hsub)] at hi
    exact hi
  have hforce2 : (∫ u in 0..s, ∫ v in u..a, V (u, v) ^ 2) ≤ Q * (K + 1) * (B + X ^ 2) := by
    have harea := past_integral_const_le hs.1 hs.2 (sq_nonneg X)
    have harea1 : (∫ u in 0..s, ∫ _v in u..a, X ^ 2) ≤ X ^ 2 :=
      harea.trans (by nlinarith only [ha2, sq_nonneg X])
    have hlap := hKb a ha had ha1 s hs
    have hlap1 : (∫ u in 0..s, ∫ v in u..a, z (u, v) ^ 2) ≤ K * B + K * X ^ 2 := by
      apply hlap.trans
      exact add_le_add
        (by change K * a * B ≤ K * B; nlinarith only [ha1, mul_nonneg hK hB])
        (by
          change K * a ^ 2 * W ^ 2 ≤ K * X ^ 2
          have hh : a ^ 2 * W ^ 2 ≤ X ^ 2 :=
            (mul_le_mul_of_nonneg_right ha2 (sq_nonneg W)).trans (by simpa only [one_mul] using hWX)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hK)
    calc
      _ ≤ Q * ((X ^ 2) + (K * B + K * X ^ 2) + B) :=
        hforce.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add harea1 hlap1) (le_refl B)) hQ)
      _ = _ := by ring
  have htime : (∫ u in 0..s, ∫ v in u..a, b (u, v)) ≤ J * (B + X ^ 2) := by
    have hi := hcb a haD s hs
    calc
      _ ≤ a / c * (Q * (K + 1) * (B + X ^ 2)) :=
        hi.trans (mul_le_mul_of_nonneg_left hforce2 (div_nonneg ha.le hc.le))
      _ ≤ 1 / c * (Q * (K + 1) * (B + X ^ 2)) := by gcongr
      _ = _ := by dsimp [J]; ring
  have hpoint : ∀ p ∈ pastTriangle s a, q p ≤ P * X ^ 2 + 3 * Cs ^ 2 * b p := by
    intro p hp
    have hpD := hsub (pastTriangle_subset s a hp)
    have hi := source_point_majorant hCs hN hR hM
      (H.regular_left.radiusNonneg p hpD) ((le_abs_self _).trans (hRb p hpD))
      (hNb a haD s hs p hp) ((componentMax_bounds haD hs hrdc).2 p hp) (hCsb p hpD).1
    change q p ≤ 3 * Cs ^ 2 * ((N ^ 2 + 1) * R * M ^ 2 + b p) at hi
    calc
      _ ≤ 3 * Cs ^ 2 * ((N ^ 2 + 1) * R * X ^ 2 + b p) := by apply hi.trans; gcongr
      _ = _ := by dsimp [P]; ring
  have hsource : sourceEnergy D r₁ r₂ φ₂ s a ≤
      P * (∫ u in 0..s, ∫ _v in u..a, X ^ 2) + 3 * Cs ^ 2 * (∫ u in 0..s, ∫ v in u..a, b (u, v)) := by
    have hi := past_integral_mono hs.1 hs.2 (hqc.mono hsub)
      ((continuousOn_const.add (hbc.const_mul (3 * Cs ^ 2))).mono hsub) hpoint
    change (∫ u in 0..s, ∫ v in u..a, q (u, v)) ≤
      ∫ u in 0..s, ∫ v in u..a, (P * X ^ 2 + 3 * Cs ^ 2 * b (u, v)) at hi
    rw [past_integral_add hs.1 hs.2 (f := fun _ => P * X ^ 2) (g := fun p => 3 * Cs ^ 2 * b p)
      continuousOn_const ((hbc.const_mul (3 * Cs ^ 2)).mono hsub)] at hi
    simp only [intervalIntegral.integral_const_mul] at hi
    exact hi
  have harea := past_integral_const_le hs.1 hs.2 (sq_nonneg X)
  have harea1 : (∫ u in 0..s, ∫ _v in u..a, X ^ 2) ≤ X ^ 2 :=
    harea.trans (by nlinarith only [ha2, sq_nonneg X])
  calc
    _ ≤ P * X ^ 2 + 3 * Cs ^ 2 * (J * (B + X ^ 2)) := hsource.trans
      (add_le_add (mul_le_mul_of_nonneg_left harea1 hP) (mul_le_mul_of_nonneg_left htime (by positivity)))
    _ ≤ (P + 3 * Cs ^ 2 * J) * (B + X ^ 2) := by nlinarith only [mul_nonneg hP hB]

/-- Graph node GT-18p#source-L2-gronwall-closure:
the source is bounded in L²(1/r) by scalar bulk energy, with one positive local
width and one common coefficient chosen from the ambient solutions first. -/
theorem gt18p_source_L2 {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ δ₁ > 0, ∃ C ≥ 0, δ₁ ≤ d ∧ δ₁ ≤ 1 ∧ ∀ a, 0 < a → a ≤ δ₁ → ∀ s ∈ Icc 0 a,
      sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a ≤
        C * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a := by
  obtain ⟨δ₁, hδ, K, hK, hδd, hδ1, hgeom⟩ := gt18p_geometry_uniform hd H
  obtain ⟨Q, hQ, hsource⟩ := gt18p_source_L2_preGeometry hd H
  refine ⟨δ₁, hδ, Q * (1 + 4 * K ^ 2), by positivity, hδd, hδ1, ?_⟩
  intro a ha haδ s hs
  let D := CentreExt.centreTriangle 0 d
  let B := scalarBulk D r₁ (delta φ₁ φ₂) s a
  let X := radiusDerivativeMax D r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a
  have had := haδ.trans hδd
  have hcomp := gt18p_components_le_geometry hd H ⟨ha.le, had⟩ hs
  have hg := hgeom a ha haδ s hs
  rw [geometryMax_restrict ha had H, scalarBulk_restrict ha had hs H] at hg
  have hXB : X ≤ 2 * K * Real.sqrt B := by
    exact hcomp.2.trans (by nlinarith only [hg])
  have hB : 0 ≤ B := by
    rw [show B = scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a from
      (scalarBulk_restrict ha had hs H).symm]
    exact scalarBulk_nonneg (H.restrict ha had) hs
  have hX : 0 ≤ X := by
    have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
      (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
    have hω := (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
      (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne')).continuousOn
    exact add_nonneg (componentMax_bounds ⟨ha.le, had⟩ hs
      (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn).1
      (componentMax_bounds ⟨ha.le, had⟩ hs hω).1
  have hsq := mul_self_le_mul_self hX hXB
  have he : (2 * K * Real.sqrt B) ^ 2 = 4 * K ^ 2 * B := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB]
    ring
  have hX2 : X ^ 2 ≤ 4 * K ^ 2 * B := by
    have hh : X ^ 2 ≤ (2 * K * Real.sqrt B) ^ 2 := by simpa only [pow_two] using hsq
    rwa [he] at hh
  have hi := hsource a ha had (haδ.trans hδ1) s hs
  exact hi.trans (by change Q * (B + X ^ 2) ≤ _; nlinarith only [mul_le_mul_of_nonneg_left hX2 hQ])

end CriticalCollapse.Gt18Fix.Analysis
