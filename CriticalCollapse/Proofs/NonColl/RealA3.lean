module

public import CriticalCollapse.Proofs.NonColl.RealJEstimate
public import CriticalCollapse.Proofs.A3g306.Main

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Riixi300 A3g306

private lemma realGfCoeff {q α t ξ_val I_val : ℝ} (ht : t ≠ 0) :
    RiiX2.gfCoefficient q α (fun _ => I_val) (fun _ => ξ_val) t * ξ_val =
      |t|⁻¹ * ξ_val * ((ξ_val - 1) * |t| ^ (2 - α) - q - α - |t| * I_val) := by
  simp only [RiiX2.gfCoefficient]
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  ring

/-- Exact integration and curve-lapse normalization (source L.1582–1590). -/
private theorem realA3Integrate {Λ A c uIn uTilde vTilde : ℝ}
    (hΛ : Λ < 0) (hA : 0 < A) (hq0 : 0 < c ^ 2) (hq1 : c ^ 2 < 1)
    (huIn : uIn ∈ Ico (-((1 / (4 * A)) ^ (1 / (2 - alphaC c)))) 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hData : HasCurveCData c Λ uIn D A Ω2 r φ)
    (hCurveSub : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D)
    (hγ_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      0 < Model2.renormLapse D Ω2 r p)
    (hdvr_C_pos : ∀ u ∈ Ico uIn 0, 0 < partialV D r (u, vCurve c Λ u))
    (hODE : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      partialU D (fun q => Model2.renormLapse D Ω2 r q /
        Model2.renormLapse D Ω2 r (q.1, vCurve c Λ q.1)) p =
        |p.1|⁻¹ * (Model2.renormLapse D Ω2 r p /
          Model2.renormLapse D Ω2 r (p.1, vCurve c Λ p.1)) *
          ((Model2.renormLapse D Ω2 r p /
            Model2.renormLapse D Ω2 r (p.1, vCurve c Λ p.1) - 1) * |p.1| ^ (2 - alphaC c) -
            c ^ 2 - alphaC c -
            |p.1| * ((Model2.renormLapse D Ω2 r p /
              Model2.renormLapse D Ω2 r (p.1, vCurve c Λ p.1) - 1) * |p.1| ^ (1 - alphaC c) -
              (c ^ 2 + alphaC c) / |p.1| -
              partialU D (fun q => Real.log (Model2.renormLapse D Ω2 r q /
                Model2.renormLapse D Ω2 r (q.1, vCurve c Λ q.1))) p)))
    (hDeriv : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      HasDerivWithinAt
        (fun t => Model2.renormLapse D Ω2 r (t, p.2) /
          Model2.renormLapse D Ω2 r (t, vCurve c Λ t))
        (partialU D (fun q => Model2.renormLapse D Ω2 r q /
          Model2.renormLapse D Ω2 r (q.1, vCurve c Λ q.1)) p)
        (Icc uTilde (uCurve c Λ p.2)) p.1)
    (hIcont : ContinuousOn
      (fun q =>
        (Model2.renormLapse D Ω2 r q /
          Model2.renormLapse D Ω2 r (q.1, vCurve c Λ q.1) - 1) * |q.1| ^ (1 - alphaC c) -
        (c ^ 2 + alphaC c) / |q.1| -
        partialU D (fun p => Real.log (Model2.renormLapse D Ω2 r p /
          Model2.renormLapse D Ω2 r (p.1, vCurve c Λ p.1))) q)
      (regionIIBootXi c Λ uIn uTilde vTilde)) :
    let E := regionIIBootXi c Λ uIn uTilde vTilde
    let α := alphaC c
    let γ := Model2.renormLapse D Ω2 r
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    let I : ℝ × ℝ → ℝ := fun q =>
      (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
    let J : ℝ × ℝ → ℝ := fun q => ∫ t in uCurve c Λ q.2..q.1, -I (t, q.2)
    ∀ p ∈ E,
      0 < γC p.1 ∧ 0 < ξ p ∧
      |Real.log (γC p.1 / RiiX2.curveGamma |Λ| α p.1)| ≤ A * |p.1| ^ (2 - α) ∧
      (∃ eC : ℝ, |eC| ≤ (2 * A) * |p.1| ^ (2 - α) ∧
        (1 + eC) / γ p = (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹) ∧
      (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ =
        (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
          Real.exp ((|uCurve c Λ p.2| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) - J p) -
        |Λ| / 4 * ∫ t in uCurve c Λ p.2..p.1,
          (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) := by
  intro E α γ γC ξ I J p hp
  have hcn : c ≠ 0 := by intro h; simp [h] at hq0
  have hβ_pos : 0 < 2 - α := sub_pos.mpr (RiiX2.regionAlpha_lt_two hq0 hq1)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hu_mem : p.1 ∈ Ico uIn 0 := ⟨hp.1.1, hp.1.2.1⟩
  have hu_neg : p.1 < 0 := hp.1.2.1
  have hv_neg : p.2 < 0 := hp.1.2.2.2
  have hγCp : 0 < γC p.1 :=
    div_pos (hSol.2.2.2.2.2.1 _ (hCurveSub hu_mem)) (hdvr_C_pos p.1 hu_mem)
  have hγp : 0 < γ p := hγ_pos p hp
  have hξp : 0 < ξ p := div_pos hγp hγCp
  have hγCa_pos : 0 < RiiX2.curveGamma |Λ| α p.1 := by
    unfold RiiX2.curveGamma
    exact mul_pos (div_pos (by norm_num) hL) (Real.rpow_pos_of_pos (abs_pos.mpr hu_neg.ne) _)
  have hpC : (p.1, vCurve c Λ p.1) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨hu_mem, rfl⟩
  have hlog_raw := (hData (p.1, vCurve c Λ p.1) hpC).2.2.2.2.2.2.2
  have hlog_eq : Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ p.1 / p.1)) =
      Real.log (RiiX2.curveGamma |Λ| α p.1) := by
    rw [Riixi300.curveC_log_gamma_exact hq0 hΛ hu_neg]
    unfold RiiX2.curveGamma
    simp only [div_eq_mul_inv, α]
  have hlog_diff : |Real.log (γC p.1 / RiiX2.curveGamma |Λ| α p.1)| ≤ A * |p.1| ^ (2 - α) := by
    rw [Real.log_div hγCp.ne' hγCa_pos.ne']
    simpa only [γC, γ, Model2.renormLapse, hlog_eq] using hlog_raw
  refine ⟨hγCp, hξp, hlog_diff, ?_, ?_⟩
  · have hU_le : |p.1| ≤ (1 / (4 * A)) ^ (1 / (2 - α)) := by
      rw [abs_of_neg hu_neg]
      linarith [hp.1.1, huIn.1]
    have hA_small : A * |p.1| ^ (2 - α) ≤ 1 := by
      have hp_pow := Real.rpow_le_rpow (abs_nonneg p.1) hU_le hβ_pos.le
      have heq : ((1 / (4 * A)) ^ (1 / (2 - α))) ^ (2 - α) = 1 / (4 * A) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      have hle : A * |p.1| ^ (2 - α) ≤ 1 / 4 := by
        calc
          A * |p.1| ^ (2 - α) ≤ A * (1 / (4 * A)) := mul_le_mul_of_nonneg_left (hp_pow.trans_eq heq) hA.le
          _ = 1 / 4 := by field_simp [hA.ne']
      linarith
    have hexp_log : Real.exp (Real.log (γC p.1 / RiiX2.curveGamma |Λ| α p.1)) =
        γC p.1 / RiiX2.curveGamma |Λ| α p.1 :=
      Real.exp_log (div_pos hγCp hγCa_pos)
    refine ⟨γC p.1 / RiiX2.curveGamma |Λ| α p.1 - 1, ?_, ?_⟩
    · have h_abs := abs_exp_sub_one_le_two_mul hlog_diff hA_small
      rw [hexp_log] at h_abs
      linarith
    · change (1 + (γC p.1 / RiiX2.curveGamma |Λ| α p.1 - 1)) / γ p =
        (γ p / γC p.1 * RiiX2.curveGamma |Λ| α p.1)⁻¹
      field_simp [hγp.ne', hγCp.ne', hγCa_pos.ne']
      ring
  · have hs_eq : uCurve c Λ p.2 = RiiX2.curveU |Λ| (c ^ 2) p.2 :=
      uCurve_eq_curveU hq0 hΛ p.2
    have hslice := mem_regionIIBootXi_slice hcn hΛ hTilde hp
    have hu_le_s : p.1 ≤ uCurve c Λ p.2 :=
      (xi_vCurve_le_iff_le_uCurve hcn hΛ hu_neg hv_neg).1 hp.1.2.2.1
    have hu_mem_Icc : p.1 ∈ Icc uTilde (RiiX2.curveU |Λ| (c ^ 2) p.2) := by
      rw [← hs_eq]; exact ⟨hp.2.1, hu_le_s⟩
    have hs_mem_E : (uCurve c Λ p.2, p.2) ∈ E :=
      hslice ⟨hp.2.1.trans hu_le_s, le_rfl⟩
    have hint_I : IntegrableOn (fun t => I (t, p.2)) (Icc uTilde (RiiX2.curveU |Λ| (c ^ 2) p.2)) := by
      rw [← hs_eq]
      exact (hIcont.comp (continuousOn_id.prodMk continuousOn_const) hslice).integrableOn_Icc
    have hGF : ∀ t ∈ Icc uTilde (RiiX2.curveU |Λ| (c ^ 2) p.2),
        HasDerivWithinAt (fun x => ξ (x, p.2))
          (RiiX2.gfCoefficient (c ^ 2) (RiiX2.regionAlpha (c ^ 2))
            (fun x => I (x, p.2)) (fun x => ξ (x, p.2)) t * ξ (t, p.2))
          (Icc uTilde (RiiX2.curveU |Λ| (c ^ 2) p.2)) t := by
      intro t ht
      rw [← hs_eq] at ht ⊢
      have htE : (t, p.2) ∈ E := hslice ht
      have hD := hDeriv (t, p.2) htE
      have hO := hODE (t, p.2) htE
      dsimp only at hD hO
      rw [hO] at hD
      have halg : RiiX2.gfCoefficient (c ^ 2) (RiiX2.regionAlpha (c ^ 2))
          (fun x => I (x, p.2)) (fun x => ξ (x, p.2)) t * ξ (t, p.2) =
          |t|⁻¹ * ξ (t, p.2) *
            ((ξ (t, p.2) - 1) * |t| ^ (2 - alphaC c) - c ^ 2 - alphaC c -
              |t| * I (t, p.2)) :=
        realGfCoeff htE.1.2.1.ne
      rw [halg]
      exact hD
    have h1 : ξ (RiiX2.curveU |Λ| (c ^ 2) p.2, p.2) = 1 := by
      rw [← hs_eq]
      have hγs : 0 < γ (uCurve c Λ p.2, p.2) := hγ_pos _ hs_mem_E
      have hvc : vCurve c Λ (uCurve c Λ p.2) = p.2 := Riid288.vCurve_uCurve hq0 hΛ hv_neg
      dsimp [ξ, γC]
      rw [hvc, div_self hγs.ne']
    have hSF := (CompRem183.sliceFormulas hΛ hq0 hq1 hv_neg hint_I hGF h1 hu_mem_Icc).1
    have hJ_eq : ∀ x : ℝ, RiiX2.errorPrimitive (fun t => I (t, p.2)) (uCurve c Λ p.2) x = J (x, p.2) := by
      intro x
      dsimp [RiiX2.errorPrimitive, J]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm x (uCurve c Λ p.2), neg_neg]
    dsimp only [RiiX2.regionAlpha] at hSF
    rw [← hs_eq] at hSF
    simp_rw [hJ_eq] at hSF
    exact hSF

/-- The positive reciprocal lapse kernels give the relative comparison (source L.1607–1611). -/
private theorem realA3Compare {Λ A CJ c uIn uTilde vTilde : ℝ}
    (hΛ : Λ < 0) (hA : 0 < A) (hCJ : 0 ≤ CJ)
    (hq0 : 0 < c ^ 2) (hq1 : c ^ 2 < 1)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (hγ_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      0 < Model2.renormLapse D Ω2 r p)
    (hIcont : ContinuousOn
      (fun q =>
        (Model2.renormLapse D Ω2 r q /
          Model2.renormLapse D Ω2 r (q.1, vCurve c Λ q.1) - 1) * |q.1| ^ (1 - alphaC c) -
        (c ^ 2 + alphaC c) / |q.1| -
        partialU D (fun p => Real.log (Model2.renormLapse D Ω2 r p /
          Model2.renormLapse D Ω2 r (p.1, vCurve c Λ p.1))) q)
      (regionIIBootXi c Λ uIn uTilde vTilde))
    (hInt :
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      let J : ℝ × ℝ → ℝ := fun q => ∫ t in uCurve c Λ q.2..q.1, -I (t, q.2)
      ∀ p ∈ E,
        0 < γC p.1 ∧ 0 < ξ p ∧
        |Real.log (γC p.1 / RiiX2.curveGamma |Λ| α p.1)| ≤ A * |p.1| ^ (2 - α) ∧
        (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ =
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|uCurve c Λ p.2| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) - J p) -
          |Λ| / 4 * ∫ t in uCurve c Λ p.2..p.1,
            (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p))
    (hJ :
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      let J : ℝ × ℝ → ℝ := fun q => ∫ t in uCurve c Λ q.2..q.1, -I (t, q.2)
      ∀ p ∈ E, |J p| ≤ CJ * |p.1| ^ (2 - α))
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde)
    (hsmall1 : |p.1| ^ (2 - alphaC c) ≤ 2 - alphaC c)
    (hsmallM : (2 * CJ + A) * |p.1| ^ (2 - alphaC c) ≤ 1)
    (hsmall0 : (2 / (2 - alphaC c) + 3 / (c ^ 2 + 2)) * |p.1| ^ (2 - alphaC c) ≤ 1)
    (hsmallA3 : 4 * (min ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2)) (|Λ| / (4 * (c ^ 2 + 2))))⁻¹ *
      (2 * CJ + A) * |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 2) :
    let α := alphaC c
    let γ := Model2.renormLapse D Ω2 r
    let M := 2 * CJ + A
    let C₀ := 2 / (2 - α) + 3 / (c ^ 2 + 2)
    (∃ e₁ : ℝ, |e₁| ≤ (C₀ + 4 * M) * |p.1| ^ (2 - α) ∧
      γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
        |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e₁)) ∧
    (∃ e₂ : ℝ, |e₂| ≤ (2 * M) * |p.1| ^ (2 - α) ∧
      γ p = CriticalCollapse.gammaA c Λ p * (1 + e₂)) ∧
    |γ p - CriticalCollapse.gammaA c Λ p| ≤
      (1 / 2) * |p.1| ^ ((2 - α) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ := by
  intro α γ M C₀
  let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
  let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
  let I : ℝ × ℝ → ℝ := fun q =>
    (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun q => Real.log (ξ q)) q
  let J : ℝ × ℝ → ℝ := fun q => ∫ t in uCurve c Λ q.2..q.1, -I (t, q.2)
  have hcn : c ≠ 0 := by intro h; simp [h] at hq0
  have hβ_pos : 0 < 2 - α := sub_pos.mpr (RiiX2.regionAlpha_lt_two hq0 hq1)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hu_neg : p.1 < 0 := hp.1.2.1
  have hv_neg : p.2 < 0 := hp.1.2.2.2
  have hs_neg : uCurve c Λ p.2 < 0 := xi_uCurve_neg_of_neg hcn hΛ hv_neg
  have hu_le_s : p.1 ≤ uCurve c Λ p.2 :=
    (xi_vCurve_le_iff_le_uCurve hcn hΛ hu_neg hv_neg).1 hp.1.2.2.1
  have hγp : 0 < γ p := hγ_pos p hp
  obtain ⟨hγCp, hξp, hlog_diff, hForm⟩ := hInt p hp
  have hγCa_pos : 0 < RiiX2.curveGamma |Λ| α p.1 := by
    unfold RiiX2.curveGamma
    exact mul_pos (div_pos (by norm_num) hL) (Real.rpow_pos_of_pos (abs_pos.mpr hu_neg.ne) _)
  have hga_pos : 0 < CriticalCollapse.gammaA c Λ p := by
    rw [gammaA_eq_rii153 hq0 hΛ]
    exact Rii153.riiGa_pos hL hq0 hv_neg (by rw [← uCurve_eq_curveU hq0 hΛ]; exact hu_le_s)
  let s := uCurve c Λ p.2
  let δ := 2 * CJ * |p.1| ^ (2 - α)
  have hδ : 0 ≤ δ := mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg p.1) _)
  have hslice := mem_regionIIBootXi_slice hcn hΛ hTilde hp
  have hJp : |J p| ≤ CJ * |p.1| ^ (2 - α) := hJ p hp
  have hJ_seg : ∀ t ∈ Icc p.1 s, |J (t, p.2)| ≤ CJ * |p.1| ^ (2 - α) := by
    intro t ht
    have htE : (t, p.2) ∈ regionIIBootXi c Λ uIn uTilde vTilde :=
      hslice ⟨hp.2.1.trans ht.1, ht.2⟩
    have ht_abs : |t| ≤ |p.1| := by
      rw [abs_of_neg (ht.2.trans_lt hs_neg), abs_of_neg hu_neg]
      linarith [ht.1]
    exact (hJ (t, p.2) htE).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) ht_abs hβ_pos.le) hCJ)
  let T1 : ℝ := (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
    Real.exp ((|s| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α))
  let g0 : ℝ → ℝ := fun t => (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
    Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α))
  have hT1_nn : 0 ≤ T1 := by dsimp [T1]; positivity
  have hg0_nn : ∀ t, 0 ≤ g0 t := fun t => by dsimp [g0]; positivity
  have hg0_cont : Continuous g0 := by
    refine (((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 1)).comp continuous_abs).div_const _).mul ?_
    exact (((((Real.continuous_rpow_const hβ_pos.le).comp continuous_abs).sub continuous_const).div_const _).rexp)
  have hJ_cont : ContinuousOn (fun t => J (t, p.2)) (Icc p.1 s) := by
    have hIslice : ContinuousOn (fun x => I (x, p.2)) (Icc uTilde s) :=
      hIcont.comp (continuousOn_id.prodMk continuousOn_const) hslice
    have he := RiiX2.errorPrimitive_continuousOn hIslice (hp.2.1.trans hu_le_s)
    refine (he.mono (Icc_subset_Icc hp.2.1 le_rfl)).congr (fun t _ => ?_)
    dsimp [RiiX2.errorPrimitive, J]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm t s, neg_neg]
  have hg0_int : IntervalIntegrable g0 volume p.1 s := hg0_cont.intervalIntegrable p.1 s
  have hgJ_cont : ContinuousOn (fun t => g0 t * Real.exp (J (t, p.2) - J p)) (Icc p.1 s) :=
    hg0_cont.continuousOn.mul ((hJ_cont.sub continuousOn_const).rexp)
  have hgJ_int : IntervalIntegrable (fun t => g0 t * Real.exp (J (t, p.2) - J p)) volume p.1 s :=
    hgJ_cont.intervalIntegrable_of_Icc hu_le_s
  have hexp_Jp : Real.exp (-δ) ≤ Real.exp (-J p) ∧ Real.exp (-J p) ≤ Real.exp δ := by
    have h1 : |-J p| ≤ δ := by
      rw [abs_neg]
      exact hJp.trans (by dsimp [δ]; nlinarith [Real.rpow_nonneg (abs_nonneg p.1) (2 - α)])
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp h1).1, Real.exp_le_exp.mpr (abs_le.mp h1).2⟩
  have hexp_diff : ∀ t ∈ Icc p.1 s,
      Real.exp (-δ) * g0 t ≤ g0 t * Real.exp (J (t, p.2) - J p) ∧
      g0 t * Real.exp (J (t, p.2) - J p) ≤ Real.exp δ * g0 t := by
    intro t ht
    have h1 : |J (t, p.2) - J p| ≤ δ := by
      calc
        |J (t, p.2) - J p| ≤ |J (t, p.2)| + |J p| := abs_sub _ _
        _ ≤ CJ * |p.1| ^ (2 - α) + CJ * |p.1| ^ (2 - α) := add_le_add (hJ_seg t ht) hJp
        _ = δ := by dsimp [δ]; ring
    have he1 : Real.exp (-δ) ≤ Real.exp (J (t, p.2) - J p) := Real.exp_le_exp.mpr (abs_le.mp h1).1
    have he2 : Real.exp (J (t, p.2) - J p) ≤ Real.exp δ := Real.exp_le_exp.mpr (abs_le.mp h1).2
    constructor
    · calc
        Real.exp (-δ) * g0 t = g0 t * Real.exp (-δ) := by ring
        _ ≤ g0 t * Real.exp (J (t, p.2) - J p) := mul_le_mul_of_nonneg_left he1 (hg0_nn t)
    · calc
        g0 t * Real.exp (J (t, p.2) - J p) ≤ g0 t * Real.exp δ :=
          mul_le_mul_of_nonneg_left he2 (hg0_nn t)
        _ = Real.exp δ * g0 t := by ring
  have hint_lo : Real.exp (-δ) * (∫ t in p.1..s, g0 t) ≤
      ∫ t in p.1..s, g0 t * Real.exp (J (t, p.2) - J p) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hu_le_s (hg0_int.const_mul _) hgJ_int
      (fun t ht => (hexp_diff t ht).1)
  have hint_hi : (∫ t in p.1..s, g0 t * Real.exp (J (t, p.2) - J p)) ≤
      Real.exp δ * (∫ t in p.1..s, g0 t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hu_le_s hgJ_int (hg0_int.const_mul _)
      (fun t ht => (hexp_diff t ht).2)
  have hForm' : (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ =
      T1 * Real.exp (-J p) + |Λ| / 4 * ∫ t in p.1..s, g0 t * Real.exp (J (t, p.2) - J p) := by
    have hForm_s : (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ =
        (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
          Real.exp ((|s| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) - J p) -
        |Λ| / 4 * ∫ t in s..p.1,
          (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) := hForm
    have hT1_eq : T1 * Real.exp (-J p) = (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
        Real.exp ((|s| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) - J p) := by
      dsimp [T1]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
    have hg_eq : (∫ t in p.1..s, g0 t * Real.exp (J (t, p.2) - J p)) =
        ∫ t in p.1..s, (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
          Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      dsimp [g0]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hForm_s, intervalIntegral.integral_symm p.1 s, ← hT1_eq, ← hg_eq]
    ring
  have hga_inv : (CriticalCollapse.gammaA c Λ p)⁻¹ = T1 + |Λ| / 4 * ∫ t in p.1..s, g0 t := by
    unfold CriticalCollapse.gammaA
    rw [inv_inv, intervalIntegral.integral_symm p.1 s]
    dsimp [T1, g0, s, α]
    ring
  have hsand_lo : Real.exp (-δ) * (CriticalCollapse.gammaA c Λ p)⁻¹ ≤
      (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ := by
    rw [hga_inv, hForm']
    have h1 := mul_le_mul_of_nonneg_left hexp_Jp.1 hT1_nn
    have h2 := mul_le_mul_of_nonneg_left hint_lo (show 0 ≤ |Λ| / 4 by positivity)
    linarith
  have hsand_hi : (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ ≤
      Real.exp δ * (CriticalCollapse.gammaA c Λ p)⁻¹ := by
    rw [hga_inv, hForm']
    have h1 := mul_le_mul_of_nonneg_left hexp_Jp.2 hT1_nn
    have h2 := mul_le_mul_of_nonneg_left hint_hi (show 0 ≤ |Λ| / 4 by positivity)
    linarith
  let rC := γC p.1 / RiiX2.curveGamma |Λ| α p.1
  have hrC_pos : 0 < rC := div_pos hγCp hγCa_pos
  have hrC_lo : Real.exp (-(A * |p.1| ^ (2 - α))) ≤ rC := by
    have h1 := Real.exp_le_exp.mpr (abs_le.mp hlog_diff).1
    rwa [Real.exp_log hrC_pos] at h1
  have hrC_hi : rC ≤ Real.exp (A * |p.1| ^ (2 - α)) := by
    have h1 := Real.exp_le_exp.mpr (abs_le.mp hlog_diff).2
    rwa [Real.exp_log hrC_pos] at h1
  have hξ_id : (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ = rC * (γ p)⁻¹ := by
    dsimp [ξ, rC]
    field_simp [hγp.ne', hγCp.ne', hγCa_pos.ne']
  rw [hξ_id] at hsand_lo hsand_hi
  have hγ_ratio_lo : Real.exp (-(M * |p.1| ^ (2 - α))) ≤ γ p / CriticalCollapse.gammaA c Λ p := by
    have he : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
    have h' := mul_le_mul_of_nonneg_right hsand_hi (mul_pos (Real.exp_pos (-δ)) hγp).le
    have hstep1 : Real.exp (-δ) * rC ≤ γ p / CriticalCollapse.gammaA c Λ p := by
      calc
        Real.exp (-δ) * rC = (rC * (γ p)⁻¹) * (Real.exp (-δ) * γ p) := by field_simp [hγp.ne']
        _ ≤ (Real.exp δ * (CriticalCollapse.gammaA c Λ p)⁻¹) * (Real.exp (-δ) * γ p) := h'
        _ = (Real.exp (-δ) * Real.exp δ) * (γ p / CriticalCollapse.gammaA c Λ p) := by ring
        _ = γ p / CriticalCollapse.gammaA c Λ p := by rw [he, one_mul]
    have hexp : Real.exp (-(M * |p.1| ^ (2 - α))) = Real.exp (-δ) * Real.exp (-(A * |p.1| ^ (2 - α))) := by
      rw [← Real.exp_add]; congr 1; dsimp [M, δ]; ring
    rw [hexp]
    exact (mul_le_mul_of_nonneg_left hrC_lo (Real.exp_pos _).le).trans hstep1
  have hγ_ratio_hi : γ p / CriticalCollapse.gammaA c Λ p ≤ Real.exp (M * |p.1| ^ (2 - α)) := by
    have he : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
    have h' := mul_le_mul_of_nonneg_right hsand_lo (mul_pos (Real.exp_pos δ) hγp).le
    have hstep1 : γ p / CriticalCollapse.gammaA c Λ p ≤ Real.exp δ * rC := by
      calc
        γ p / CriticalCollapse.gammaA c Λ p =
            (Real.exp (-δ) * (CriticalCollapse.gammaA c Λ p)⁻¹) * (Real.exp δ * γ p) := by
          rw [show (Real.exp (-δ) * (CriticalCollapse.gammaA c Λ p)⁻¹) * (Real.exp δ * γ p) =
            (Real.exp δ * Real.exp (-δ)) * (γ p / CriticalCollapse.gammaA c Λ p) by ring, he, one_mul]
        _ ≤ (rC * (γ p)⁻¹) * (Real.exp δ * γ p) := h'
        _ = Real.exp δ * rC := by field_simp [hγp.ne']
    have hexp : Real.exp (M * |p.1| ^ (2 - α)) = Real.exp δ * Real.exp (A * |p.1| ^ (2 - α)) := by
      rw [← Real.exp_add]; congr 1; dsimp [M, δ]; ring
    rw [hexp]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hrC_hi (Real.exp_pos _).le)
  have h_e2_abs : |γ p / CriticalCollapse.gammaA c Λ p - 1| ≤ (2 * M) * |p.1| ^ (2 - α) := by
    have hM_nn : 0 ≤ M * |p.1| ^ (2 - α) := mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg p.1) _)
    have h_hi_b := abs_exp_sub_one_le_two_mul (by rw [abs_of_nonneg hM_nn]) hsmallM
    have h_lo_b := abs_exp_sub_one_le_two_mul (by rw [abs_neg, abs_of_nonneg hM_nn]) hsmallM
    have h1 := (abs_le.mp h_lo_b).1
    have h2 := (abs_le.mp h_hi_b).2
    rw [abs_le]
    constructor <;> linarith
  let e₂ := γ p / CriticalCollapse.gammaA c Λ p - 1
  have he2_eq : γ p = CriticalCollapse.gammaA c Λ p * (1 + e₂) := by
    dsimp [e₂]; field_simp [hga_pos.ne']; ring
  let B := Rii153.gammaLeadingDenom |Λ| (c ^ 2) p.1 p.2
  have hB_eq : B = (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
      |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by
    dsimp [B, Rii153.gammaLeadingDenom]
    rw [div_eq_mul_inv, Real.rpow_neg (abs_nonneg p.1)]
  have hB_pos : 0 < B := by
    rw [hB_eq]
    have hX : 0 < |p.1| := abs_pos.mpr hu_neg.ne
    have hY : 0 < |p.2| := abs_pos.mpr hv_neg.ne
    positivity
  have h_pt := Rii153.approxGammaAEstimate_pointwise (u := p.1) (v := p.2) hL hq0 hq1 hv_neg
    (by rw [← uCurve_eq_curveU hq0 hΛ]; exact hu_le_s)
    (by simpa [RiiX2.regionAlpha, alphaC] using hsmall1)
  rw [← gammaA_eq_rii153 hq0 hΛ] at h_pt
  let e₀ := CriticalCollapse.gammaA c Λ p * B - 1
  have he0_abs : |e₀| ≤ C₀ * |p.1| ^ (2 - α) := by
    simpa [e₀, B, C₀, RiiX2.regionAlpha, alphaC, α] using h_pt
  have he0_le1 : |e₀| ≤ 1 := he0_abs.trans hsmall0
  have hga_eq : CriticalCollapse.gammaA c Λ p = B⁻¹ * (1 + e₀) := by
    dsimp [e₀]; field_simp [hB_pos.ne']; ring
  let e₁ := γ p * B - 1
  have he1_id : e₁ = e₀ + e₂ + e₂ * e₀ := by
    dsimp [e₁, e₀]; rw [he2_eq, hga_eq]; field_simp [hB_pos.ne']; ring
  have he1_abs : |e₁| ≤ (C₀ + 4 * M) * |p.1| ^ (2 - α) := by
    rw [he1_id]
    have hmul : |e₂ * e₀| ≤ |e₂| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg e₂) he0_le1)
    calc
      |e₀ + e₂ + e₂ * e₀| ≤ |e₀| + |e₂| + |e₂ * e₀| :=
        (abs_add_le (e₀ + e₂) _).trans (add_le_add (abs_add_le e₀ e₂) le_rfl)
      _ ≤ C₀ * |p.1| ^ (2 - α) + (2 * M) * |p.1| ^ (2 - α) + (2 * M) * |p.1| ^ (2 - α) :=
        add_le_add (add_le_add he0_abs h_e2_abs) (hmul.trans h_e2_abs)
      _ = (C₀ + 4 * M) * |p.1| ^ (2 - α) := by ring
  have he1_eq : γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
      |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e₁) := by
    rw [← hB_eq]; dsimp [e₁]; field_simp [hB_pos.ne']; ring
  refine ⟨⟨e₁, he1_abs, he1_eq⟩, ⟨e₂, h_e2_abs, he2_eq⟩, ?_⟩
  let W := (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹
  let k_min := min ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2)) (|Λ| / (4 * (c ^ 2 + 2)))
  have hk_min_pos : 0 < k_min := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  have hW_pos : 0 < W := by
    dsimp [W]
    have hX : 0 < |p.1| := abs_pos.mpr hu_neg.ne
    have hY : 0 < |p.2| := abs_pos.mpr hv_neg.ne
    positivity
  have hB_ge : k_min * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2) ≤ B := by
    rw [hB_eq, mul_add]
    have hk1 : k_min ≤ (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) := min_le_left _ _
    have hk2 : k_min ≤ |Λ| / (4 * (c ^ 2 + 2)) := min_le_right _ _
    have hkm1 : k_min * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2)) ≤
        (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk1 (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hkm2 : k_min * |p.1| ^ 2 ≤ |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 :=
      mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    exact add_le_add hkm1 hkm2
  have hBinv_le : B⁻¹ ≤ k_min⁻¹ * W := by
    have hpos : 0 < k_min * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2) := by
      dsimp [W] at hW_pos; exact mul_pos hk_min_pos (inv_pos.mp hW_pos)
    have h1 := inv_anti₀ hpos hB_ge
    dsimp [W]
    rwa [mul_inv] at h1
  have hga_le : CriticalCollapse.gammaA c Λ p ≤ 2 * k_min⁻¹ * W := by
    rw [hga_eq]
    have h1e : 1 + e₀ ≤ 2 := by linarith [(abs_le.mp he0_le1).2]
    calc
      B⁻¹ * (1 + e₀) ≤ B⁻¹ * 2 := mul_le_mul_of_nonneg_left h1e (inv_nonneg.mpr hB_pos.le)
      _ ≤ (k_min⁻¹ * W) * 2 := mul_le_mul_of_nonneg_right hBinv_le (by norm_num)
      _ = 2 * k_min⁻¹ * W := by ring
  have hsplit : |p.1| ^ (2 - α) = |p.1| ^ ((2 - α) / 2) * |p.1| ^ ((2 - α) / 2) := by
    rw [← Real.rpow_add (abs_pos.mpr hu_neg.ne)]; congr 1; ring
  have hdiff_eq : γ p - CriticalCollapse.gammaA c Λ p = CriticalCollapse.gammaA c Λ p * e₂ := by
    rw [he2_eq]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos hga_pos]
  calc
    CriticalCollapse.gammaA c Λ p * |e₂|
        ≤ (2 * k_min⁻¹ * W) * ((2 * M) * |p.1| ^ (2 - α)) :=
          mul_le_mul hga_le h_e2_abs (abs_nonneg e₂) (by positivity)
    _ = (4 * k_min⁻¹ * M * |p.1| ^ ((2 - α) / 2)) * (|p.1| ^ ((2 - α) / 2) * W) := by
          rw [hsplit]; ring
    _ ≤ (1 / 2) * (|p.1| ^ ((2 - α) / 2) * W) :=
          mul_le_mul_of_nonneg_right hsmallA3 (mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) _) hW_pos.le)
    _ = (1 / 2) * |p.1| ^ ((2 - α) / 2) * W := by ring

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1582–1611):
the exact integrated lapse identity and improved A3 estimate at every
real parameter in the audit range, using the full real Lemma J. -/
theorem l94Audit_realImproveA3 {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun p : ℝ × ℝ => (p.1,RiiX2.inverseVChart m p.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (RiiX2.inverseVChart m W)
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' Rii283.regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1,vCurve c Λ q.1)
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      let J : ℝ × ℝ → ℝ := fun q => ∫ t in uCurve c Λ q.2..q.1, -I (t, q.2)
      ∀ p ∈ E,
        (∃ eC : ℝ, |eC| ≤ C * |p.1| ^ (2 - α) ∧
          (1 + eC) / γ p = (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹) ∧
        (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ =
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|uCurve c Λ p.2| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) - J p) -
          |Λ| / 4 * ∫ t in uCurve c Λ p.2..p.1,
            (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) ∧
        (∃ e₁ : ℝ, |e₁| ≤ C * |p.1| ^ (2 - α) ∧
          γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
            |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e₁)) ∧
        (∃ e₂ : ℝ, |e₂| ≤ C * |p.1| ^ (2 - α) ∧
          γ p = CriticalCollapse.gammaA c Λ p * (1 + e₂)) ∧
        |γ p - CriticalCollapse.gammaA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - α) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ := by
  intro m
  have hq0 : 0 < c ^ 2 := by linarith
  have hcn : c ≠ 0 := by intro h; norm_num [h] at hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let q := c ^ 2
  let β := 2 - alphaC c
  have hβ : 0 < β := by
    dsimp [β, alphaC]
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  obtain ⟨UJ, hUJ, CJ, hCJ, HJ⟩ := l94Audit_realBoundOnJ hc hc1 hΛ A hA
  obtain ⟨UX, hUX, CI, hCI, HX⟩ := l94Audit_realXi hc hc1 hΛ A hA
  obtain ⟨UP, hUP, gl, hgl, gh, hgh, dl, hdl, dh, hdh, HP⟩ :=
    l94Audit_realPreliminaryComparisons hq0 hc1 hΛ
  obtain ⟨UC, hUC, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let UR := Riabc272.bootstrapThreshold Λ q (R1fu287.r1fK c |Λ|)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1
    (by simpa only [R1fu287.r1fK, Riid288.curveK] using Riid288.curveK_pos c hΛ)
  let M : ℝ := 2 * CJ + A
  let C₀ : ℝ := 2 / β + 3 / (q + 2)
  let k : ℝ := min ((4 : ℝ) ^ (2 * q - 1 / 2)) (|Λ| / (4 * (q + 2)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hk : 0 < k := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  let U₂ := (1 / (4 * A)) ^ (1 / β)
  let U₄ := β ^ (1 / β)
  let U₅ := (1 / M) ^ (1 / β)
  let U₆ := (1 / C₀) ^ (1 / β)
  let U₇ := (1 / (8 * k⁻¹ * M)) ^ (1 / (β / 2))
  have hU₂ : 0 < U₂ := by dsimp [U₂]; positivity
  have hU₄ : 0 < U₄ := by dsimp [U₄]; positivity
  have hU₅ : 0 < U₅ := by dsimp [U₅]; positivity
  have hU₆ : 0 < U₆ := by dsimp [U₆]; positivity
  have hU₇ : 0 < U₇ := by dsimp [U₇]; positivity
  let T := min (min UX UJ) (min UP (min UC UR))
  let Q := min (min U₂ U₄) (min U₅ (min U₆ U₇))
  let U := min T Q
  have hT : 0 < T := lt_min (lt_min hUX hUJ) (lt_min hUP (lt_min hUC hUR))
  have hQ : 0 < Q := lt_min (lt_min hU₂ hU₄) (lt_min hU₅ (lt_min hU₆ hU₇))
  let C := max (2 * A) (max (2 * M) (C₀ + 4 * M))
  refine ⟨U, lt_min hT hQ, C, lt_max_of_lt_left (by positivity), ?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hu {W : ℝ} (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨by linarith only [huIn.1,hW],huIn.2⟩
  have hTU : U ≤ T := min_le_left _ _
  have hQU : U ≤ Q := min_le_right _ _
  have hUx : U ≤ UX := hTU.trans ((min_le_left (min UX UJ) _).trans (min_le_left UX UJ))
  have hUj : U ≤ UJ := hTU.trans ((min_le_left (min UX UJ) _).trans (min_le_right UX UJ))
  have hUp : U ≤ UP := hTU.trans ((min_le_right (min UX UJ) _).trans (min_le_left UP _))
  have hUc : U ≤ UC := hTU.trans ((min_le_right (min UX UJ) _).trans
    ((min_le_right UP _).trans (min_le_left UC UR)))
  have hUr : U ≤ UR := hTU.trans ((min_le_right (min UX UJ) _).trans
    ((min_le_right UP _).trans (min_le_right UC UR)))
  have hU2 : U ≤ U₂ := hQU.trans ((min_le_left (min U₂ U₄) _).trans (min_le_left U₂ U₄))
  have hU4 : U ≤ U₄ := hQU.trans ((min_le_left (min U₂ U₄) _).trans (min_le_right U₂ U₄))
  have hU5 : U ≤ U₅ := hQU.trans ((min_le_right (min U₂ U₄) _).trans (min_le_left U₅ _))
  have hU6 : U ≤ U₆ := hQU.trans ((min_le_right (min U₂ U₄) _).trans
    ((min_le_right U₅ _).trans (min_le_left U₆ U₇)))
  have hU7 : U ≤ U₇ := hQU.trans ((min_le_right (min U₂ U₄) _).trans
    ((min_le_right U₅ _).trans (min_le_right U₆ U₇)))
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith only [huIn.1,hUr]
  have hgRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hcurve := HC uIn (hu hUc) Ω2 r φ hData
  have hDataD := Rii283.Xi.hasCurveCData_extension hSol hgRI subset_union_left (fun p hp => (hcurve p hp).1) hData
  have H := HX uIn (hu hUx) Ω2 r φ uTilde vTilde hTilde hSol hDataD hBoot
  have hJ := HJ uIn (hu hUj) Ω2 r φ uTilde vTilde hTilde hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hγ (p : ℝ × ℝ) (hp : p ∈ E) : 0 < Model2.renormLapse D Ω2 r p := by
    have h := HP uIn (hu hUp) D Ω2 r p hp.1
      (by simpa only [Real.rpow_two] using (hBoot p hp).1) (hBoot p hp).2
    have hX := abs_pos.mpr hp.1.2.1.ne
    have hY := abs_pos.mpr hp.1.2.2.2.ne
    exact (show 0 < gl * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹ by positivity).trans_le h.1.1
  have hmap : MapsTo (fun t => (t,vCurve c Λ t)) (Ico uIn 0) D :=
    fun t ht => Or.inl (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨ht,rfl⟩)).1
  have hpos (t : ℝ) (ht : t ∈ Ico uIn 0) : 0 < partialV D r (t,vCurve c Λ t) := by
    have htC : (t,vCurve c Λ t) ∈ curveC c Λ uIn := Riid288.mem_curveC_iff_vCurve.mpr ⟨ht,rfl⟩
    have hC := hcurve _ htC
    have hpD := hmap ht
    have hr := hSol.2.2.2.1.differentiableOn (by norm_num) _ hpD
    have heq := XiOde.partials_restrict subset_union_left (hgRI _ hC.1) hr
    exact heq.2 ▸ hC.2.2
  have HInt := realA3Integrate hΛ hA hq0 hc1 (hu hU2) hTilde hSol hDataD hmap hγ hpos
    (fun p hp => (H.1 p hp).2.2.2.1) H.2.1 H.2.2.2
  intro α γ ξ I J p hp
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith only [hp.1.1,huIn.1]
  have hsmall {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |p.1| ≤ a ^ (1 / b)) :
      |p.1| ^ b ≤ a := by
    have he : (a ^ (1 / b)) ^ b = a := by rw [one_div,Real.rpow_inv_rpow ha.le hb.ne']
    exact (Real.rpow_le_rpow (abs_nonneg _) h hb.le).trans_eq he
  have hS₁ := hsmall hβ hβ (hpU.trans hU4)
  have hS₂ : M * |p.1| ^ β ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hsmall (by positivity) hβ (hpU.trans hU5)) hM.le).trans_eq
      (by field_simp)
  have hS₃ : C₀ * |p.1| ^ β ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hsmall (by positivity) hβ (hpU.trans hU6)) hC₀.le).trans_eq
      (by field_simp)
  have hS₄ : 4 * k⁻¹ * M * |p.1| ^ (β / 2) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hsmall (by positivity) (by positivity : 0 < β / 2) (hpU.trans hU7))
      (by positivity)).trans_eq (by field_simp [hk.ne',hM.ne']; ring)
  obtain ⟨_, _, _, ⟨eC, heC, hCe⟩, hform⟩ := HInt p hp
  obtain ⟨⟨e₁,he₁,h₁⟩,⟨e₂,he₂,h₂⟩,h₃⟩ := realA3Compare hΛ hA hCJ.le hq0 hc1 hTilde hγ H.2.2.2
    (fun p hp => let ⟨a,b,c,_,d⟩ := HInt p hp; ⟨a,b,c,d⟩) hJ hp hS₁ hS₂ hS₃ hS₄
  refine ⟨⟨eC, heC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hCe⟩,
    hform,
    ⟨e₁, he₁.trans (mul_le_mul_of_nonneg_right ((le_max_right (2 * M) (C₀ + 4 * M)).trans (le_max_right _ _))
      (by positivity)), h₁⟩,
    ⟨e₂, he₂.trans (mul_le_mul_of_nonneg_right ((le_max_left (2 * M) (C₀ + 4 * M)).trans (le_max_right _ _))
      (by positivity)), h₂⟩,h₃⟩

end CriticalCollapse.NonColl
