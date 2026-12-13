module

public import CriticalCollapse.Proofs.Gt18U.BasicEstimates

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- Graph node GT-18p (GENERAL-THEORY L.1242): explicit quadratic lapse-source bound. -/
theorem lapse_source_sq_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ p ∈ CentreExt.centreTriangle 0 d,
      lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p ^ 2 ≤
        (3 * lapseSourceConstant K m ^ 2) * (partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p ^ 2 +
          partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p ^ 2 +
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2) := by
  let C := lapseSourceConstant K m
  have hbound := lapse_source_explicit hd hK hm B
  intro p hp
  have hb := hbound p hp
  let a := |partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p|
  let b := |partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p|
  let z := |Real.log (Ω₁ p) - Real.log (Ω₂ p)|
  have hsum : (a + b + z) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - z), sq_nonneg (b - z)]
  have hs : lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p ^ 2 ≤ (C * (a + b + z)) ^ 2 := by
    change |lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p| ≤ C * (a + b + z) at hb
    have ht := mul_self_le_mul_self (abs_nonneg (lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p)) hb
    nlinarith [sq_abs (lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p)]
  calc
    _ ≤ C ^ 2 * (a + b + z) ^ 2 := by simpa only [mul_pow] using hs
    _ ≤ C ^ 2 * (3 * (a ^ 2 + b ^ 2 + z ^ 2)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
    _ = _ := by simp only [a, b, z, sq_abs]; ring


/-- GENERAL-THEORY L.1242–1244: explicit coefficient for the weighted lapse forcing. -/
noncomputable def lapseEnergyConstant (K c m : ℝ) : ℝ :=
  (3 * lapseSourceConstant K m ^ 2) / c + 3 * lapseSourceConstant K m ^ 2

/-- Graph node GT-18p (GENERAL-THEORY L.1242–1244): the weighted forcing
energy bound with its coefficient fixed solely by K,c,m. -/
theorem lapse_forcing_energy_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d, (v - u) *
        lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ (u, v) ^ 2) ≤
      lapseEnergyConstant k c m * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        lapseEnergyConstant k c m * d ^ 3 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  let h := B.comparison
  let D := CentreExt.centreTriangle 0 d
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  let E := fun p => r₁ p * (partialU D (delta φ₁ φ₂) p ^ 2 + partialV D (delta φ₁ φ₂) p ^ 2)
  have hlower := B.radius_lower
  let Q := 3 * lapseSourceConstant k m ^ 2
  have hQ : 0 ≤ Q := by positivity
  have hforce := lapse_source_sq_explicit hd hk hm B
  have hQc : 0 ≤ Q / c := div_nonneg hQ hc.le
  let K := Q / c + Q
  have hK : 0 ≤ K := add_nonneg hQc hQ
  have hK₁ : Q / c ≤ K := le_add_of_nonneg_right hQ
  have hK₂ : Q ≤ K := le_add_of_nonneg_left hQc
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  have hψ := h.left.2.2.2.2.1.sub h.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ h.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ h.left.2.1).continuousOn
  have hEc : ContinuousOn E D := h.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have hωc := (h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  intro s hs
  let M := logLapseMax Ω₁ Ω₂ s d
  have hMb : BddAbove ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hωc.abs.mono (pastTriangle_subset s d))
  have hMn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s d := ⟨le_rfl, hs.1, le_rfl, hd.le⟩
    exact (abs_nonneg _).trans (le_csSup hMb ⟨(0, 0), h0, rfl⟩)
  have hpoint : ∀ p ∈ pastTriangle s d,
      (p.2 - p.1) * F p ^ 2 ≤ (Q / c) * E p + Q * d * M ^ 2 := by
    intro p hp
    have hpD := pastTriangle_subset s d hp
    have hg : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2.1
    have hgd : p.2 - p.1 ≤ d := by linarith [hp.1, hp.2.2.2]
    have hgr : p.2 - p.1 ≤ r₁ p / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hlower p hpD)
    have hm : |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤ M := le_csSup hMb ⟨p, hp, rfl⟩
    have hm2 : (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ M ^ 2 := by
      have ht := mul_self_le_mul_self (abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p))) hm
      nlinarith [sq_abs (Real.log (Ω₁ p) - Real.log (Ω₂ p))]
    have h₁ := mul_le_mul_of_nonneg_left (hforce p hpD) hg
    have h₂ := mul_le_mul_of_nonneg_right hgr
      (mul_nonneg hQ (add_nonneg (sq_nonneg (partialU D (delta φ₁ φ₂) p))
        (sq_nonneg (partialV D (delta φ₁ φ₂) p))))
    have h₃ : Q * (p.2 - p.1) * (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ Q * d * M ^ 2 := by
      gcongr
    calc
      _ ≤ (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2 + (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2)) := h₁
      _ = (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * (p.2 - p.1) *
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 := by ring
      _ ≤ (r₁ p / c) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * d * M ^ 2 := add_le_add h₂ h₃
      _ = _ := by dsimp [E]; ring
  have hforceInt := past_integral_mono hs.1 hs.2
    ((continuous_snd.sub continuous_fst).continuousOn.mul (hFc.pow 2))
    ((hEc.const_mul (Q / c)).add continuousOn_const) hpoint
  change (∫ u in 0..s, ∫ v in u..d, (v - u) * F (u, v) ^ 2) ≤
    ∫ u in 0..s, ∫ v in u..d, ((Q / c) * E (u, v) + Q * d * M ^ 2) at hforceInt
  rw [past_integral_add hs.1 hs.2 (hEc.const_mul (Q / c)) continuousOn_const] at hforceInt
  simp only [intervalIntegral.integral_const_mul] at hforceInt
  have harea := past_integral_const_le hs.1 hs.2 (mul_nonneg (mul_nonneg hQ hd.le) (sq_nonneg M))
  have hbulk : 0 ≤ scalarBulk D r₁ (delta φ₁ φ₂) s d := by
    apply intervalIntegral.integral_nonneg hs.1
    intro u hu
    apply intervalIntegral.integral_nonneg (hu.2.trans hs.2)
    intro v hv
    exact mul_nonneg (h.regular_left.radiusNonneg (u, v) ⟨hu.1, hv.1, hv.2⟩)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hforceBound : (∫ u in 0..s, ∫ v in u..d, (v - u) * F (u, v) ^ 2) ≤
      (Q / c) * scalarBulk D r₁ (delta φ₁ φ₂) s d + Q * d ^ 3 * M ^ 2 := by
    calc
      _ ≤ (Q / c) * (∫ u in 0..s, ∫ v in u..d, E (u, v)) +
          (∫ u in 0..s, ∫ v in u..d, Q * d * M ^ 2) := by
            simpa only [intervalIntegral.integral_const_mul] using hforceInt
      _ ≤ _ := by dsimp [scalarBulk, E]; nlinarith [harea]
  have hcoeff₁ := mul_le_mul_of_nonneg_right hK₁ hbulk
  have hcoeff₂ := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg (pow_nonneg hd.le 3) (sq_nonneg M))
  change _ ≤ K * scalarBulk D r₁ (delta φ₁ φ₂) s d + K * d ^ 3 * M ^ 2
  exact hforceBound.trans (by nlinarith)

/-- Graph node GT-18p (GENERAL-THEORY L.1243): nonnegativity of the explicit forcing coefficient. -/
theorem lapseEnergyConstant_nonneg {K c m : ℝ} (hc : 0 < c) :
    0 ≤ lapseEnergyConstant K c m := by unfold lapseEnergyConstant; positivity

/-- Graph node GT-18p (GENERAL-THEORY L.1244): explicit squared L¹ estimate. -/
theorem lapse_L1_sq_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ^ 2 ≤
      lapseEnergyConstant k c m * d * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        lapseEnergyConstant k c m * d ^ 4 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  let h := B.comparison
  let D := CentreExt.centreTriangle 0 d
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  have hforce := lapse_forcing_energy_explicit hd hk hc hm B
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
    exact congrArg abs (gt18p_lapse_volterra hd h (show (u, y) ∈ D from
      ⟨hp.1, hy.1, hy.2.trans hp.2.2.2⟩))
  rw [hactual]
  have hm := mul_le_mul_of_nonneg_left (hforce s hs) hd.le
  nlinarith [hvol]


/-- Graph node GT-18p (GENERAL-THEORY L.1243): explicit outgoing lapse L² estimate. -/
theorem lapse_L2_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d, partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      lapseEnergyConstant k c m * d * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        lapseEnergyConstant k c m * d ^ 4 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  let h := B.comparison
  let D := CentreExt.centreTriangle 0 d
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  intro s hs
  have hvol := volterra_gap_L2_triangle hs.1 hs.2 hd hFc
  have hactual : (∫ u in 0..s, ∫ v in u..d,
      partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) =
      ∫ u in 0..s, ∫ v in u..d, incomingIntegral F (u, v) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    change partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2 =
      incomingIntegral F (u, v) ^ 2
    rw [gt18p_lapse_volterra hd h (show (u, v) ∈ D from ⟨hu.1, hv.1, hv.2⟩)]
  rw [hactual]
  have hi := mul_le_mul_of_nonneg_left (lapse_forcing_energy_explicit hd hk hc hm B s hs) hd.le
  nlinarith only [hvol, hi]

/-- Graph node GT-18p (GENERAL-THEORY L.1244): explicit L¹ coefficient. -/
theorem lapse_L1_small_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ≤
      (lapseEnergyConstant k c m + 1) * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d) +
        (lapseEnergyConstant k c m + 1) * d * logLapseMax Ω₁ Ω₂ s d := by
  let h := BC.comparison
  let K := lapseEnergyConstant k c m
  have hK := lapseEnergyConstant_nonneg (K := k) (m := m) hc
  have hbound := lapse_L1_sq_explicit hd hk hc hm BC
  let C := K + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hC2 : K ≤ C ^ 2 := by dsimp [C]; nlinarith [sq_nonneg K]
  have hd2 : d ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self hd.le hd1]
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd2)]
  intro s hs p hp
  let B := scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d
  let M := logLapseMax Ω₁ Ω₂ s d
  have hB : 0 ≤ B := scalarBulk_nonneg h hs
  have hM : 0 ≤ M := logLapseMax_nonneg h hs
  have h₁ := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hK hB)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 hK) (sq_nonneg M)
  have h₃ := mul_le_mul_of_nonneg_right hC2 hB
  have h₄ := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg d) (sq_nonneg M))
  have hroot := Real.sq_sqrt hB
  have hright : 0 ≤ C * Real.sqrt B + C * d * M := by positivity
  have hcross : 0 ≤ (C * Real.sqrt B) * (C * d * M) := by positivity
  have hi := hbound s hs p hp
  have hn : 0 ≤ ∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 d)
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)| :=
    intervalIntegral.integral_nonneg_of_forall hp.2.2.1 (fun _ => abs_nonneg _)
  nlinarith

/-- Graph node GT-18p (GENERAL-THEORY L.1243): explicit lapse L² estimate
with the source's second power of the width for d≤1. -/
theorem lapse_L2_small_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hK : 0 ≤ K) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d, partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      lapseEnergyConstant K c m * d * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        lapseEnergyConstant K c m * d ^ 2 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  have hF := lapseEnergyConstant_nonneg (K := K) (m := m) hc
  have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd2)]
  intro s hs
  exact (lapse_L2_explicit hd hK hc hm B s hs).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 hF) (sq_nonneg _)))

end CriticalCollapse.Gt18U
