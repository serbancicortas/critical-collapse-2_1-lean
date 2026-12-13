module

public import CriticalCollapse.Proofs.Gt18U.Forcing
public import CriticalCollapse.Proofs.Gt18U.LapseEnergy

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set MeasureTheory DoubleNull Gt18p Gt18Fix.Analysis

/-- Graph node GT-18p (GENERAL-THEORY L.1249): weighted radius-time estimate
with the explicit coefficient 1/c, before every smaller endpoint. -/
theorem radiusTime_L2_explicit {Λ d K c m : ℝ} (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a,
        partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v) ^ 2 / r₁ (u, v)) ≤
      a / c * ∫ u in 0..s, ∫ v in u..a,
        partialV (CentreExt.centreTriangle 0 d)
          (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) (u, v) ^ 2 := by
  let H := B.comparison
  let D := CentreExt.centreTriangle 0 d
  have hcb := B.radius_lower
  have ht := radiusTime_contDiff H
  have hfc := (contDiffOn_partialV (n := 0) ht H.left.2.1).continuousOn
  obtain ⟨K, -, hKb⟩ := exists_gap_bound_of_diagonal_zero ht (fun _ ht => radiusTime_zero H ht)
  intro a ha s hs
  have hsub : CentreExt.centreTriangle 0 a ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans ha.2⟩
  apply outgoing_primitive_L2 hs hc (hfc.mono hsub) (ht.continuousOn.mono hsub)
    (H.left.2.2.2.1.continuousOn.mono hsub) (fun p hp => hcb p (hsub hp))
    (fun t ht => H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2.trans ha.2⟩)
    ⟨K, fun p hp => hKb p (hsub hp)⟩
  intro p hp
  have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2) D :=
    fun y hy => ⟨hp.1, hy.1, hy.2.trans (hp.2.2.trans ha.2)⟩
  have hi := integral_partialV hp.2.1 H.left.2.1 ht hm
  rw [radiusTime_zero H ⟨hp.1, hp.2.1.trans (hp.2.2.trans ha.2)⟩, sub_zero] at hi
  exact hi.symm

/-- Graph node GT-18p (GENERAL-THEORY L.1243): explicit lapse L² estimate in ambient derivative conventions. -/
theorem lapse_L2_ambient_explicit {Λ d k c m : ℝ} (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a,
        partialV (CentreExt.centreTriangle 0 d)
          (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      lapseEnergyConstant k c m * a * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
        lapseEnergyConstant k c m * a ^ 2 * logLapseMax Ω₁ Ω₂ s a ^ 2 := by
  let H := B.comparison
  have hKb := fun (a : ℝ) (ha : 0 < a) (had : a ≤ d) (ha1 : a ≤ 1) => lapse_L2_small_explicit ha ha1 hk hc hm (B.restrict ha had)
  intro a ha had ha1 s hs
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 a
  let ω := delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))
  have hω : ContDiffOn ℝ 2 ω D :=
    (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).sub
      (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne'))
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have he : (∫ u in 0..s, ∫ v in u..a, partialV D ω (u, v) ^ 2) =
      ∫ u in 0..s, ∫ v in u..a, partialV Q ω (u, v) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    change partialV D ω (u, v) ^ 2 = partialV Q ω (u, v) ^ 2
    have hp : (u, v) ∈ Q := ⟨hu.1, hv.1, hv.2⟩
    rw [Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp
      (hω.differentiableOn (by norm_num) (u, v) (hsub hp))]
  rw [he]
  simpa only [scalarBulk_restrict ha had hs H] using hKb a ha had ha1 s hs


/-- GENERAL-THEORY L.1248–1250: explicit source L² coefficient before geometry closure. -/
noncomputable def preSourceConstant (K c m : ℝ) : ℝ :=
  let Cs := sourceConstant K c
  let N := c⁻¹
  let Q := forcingConstant K c m
  let F := lapseEnergyConstant K c m
  3 * Cs ^ 2 * (N ^ 2 + 1) * K + 3 * Cs ^ 2 * (Q * (F + 1) / c)

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1248–1250): explicit source L² bound before geometry absorption. -/
theorem source_L2_preGeometry_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a ≤
        preSourceConstant k c m * (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
          (radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a) ^ 2) := by
  let H := BC.comparison
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let ω := delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))
  let T := partialT D (delta r₁ r₂)
  let V := partialV D T
  let e := fun p => r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2)
  let z := partialV D ω
  let b := fun p => T p ^ 2 / r₁ p
  let q := fun p => scalarSource D r₁ r₂ φ₂ p ^ 2 / r₁ p
  let Cs := sourceConstant k c
  have hCs : 0 ≤ Cs := by dsimp [Cs, sourceConstant]; positivity
  have hCsb := gt18p_source_structure_explicit hk hc H.left H.right
    H.regular_left H.regular_right BC.radius_left BC.scalar_right BC.radius_lower
  let N := c⁻¹
  have hN : 0 ≤ N := inv_nonneg.mpr hc.le
  have hNb := normalized_radius_explicit hd hc BC
  let R := k
  have hR : 0 ≤ R := hk
  have hRb := BC.radius_left.value
  let Q := forcingConstant k c m
  have hQ : 0 ≤ Q := by dsimp [Q, forcingConstant]; positivity
  have hQb := radiusTime_forcing_sq_explicit hd hk hc hm BC
  let K := lapseEnergyConstant k c m
  have hK : 0 ≤ K := lapseEnergyConstant_nonneg hc
  have hKb := lapse_L2_ambient_explicit hk hc hm BC
  have hcb := radiusTime_L2_explicit hc BC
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
  intro a ha had ha1 s hs
  change _ ≤ (P + 3 * Cs ^ 2 * J) * _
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


end CriticalCollapse.Gt18U
