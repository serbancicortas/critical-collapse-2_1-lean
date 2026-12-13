module

public import Mathlib
public import CriticalCollapse.Proofs.Rii283.XiSource
public import CriticalCollapse.Proofs.CompRem183.Slice3
public import CriticalCollapse.Proofs.Rii153.Estimate

@[expose] public section

namespace CriticalCollapse.A3g306

open Set MeasureTheory Filter Topology DoubleNull Riixi300

/-- Compatibility of `uCurve c Λ v` (`Section4.UCurve`) with `RiiX2.curveU |Λ| (c^2) v`. -/
lemma uCurve_eq_curveU {c Λ : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) (v : ℝ) :
    uCurve c Λ v = RiiX2.curveU |Λ| (c ^ 2) v := by
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hKeq : Riid288.curveK c Λ = RiiX2.curveK |Λ| (c ^ 2) := by
    unfold Riid288.curveK zC RiiX2.curveK
    rfl
  rw [Riid288.uCurve_eq hc hΛ, hKeq]
  unfold RiiX2.curveU
  have hK' : 0 < RiiX2.curveK |Λ| (c ^ 2) := hKeq ▸ hK
  rw [Real.div_rpow (abs_nonneg v) hK'.le, Real.rpow_neg hK'.le, div_eq_mul_inv, mul_comm,
    div_eq_mul_inv]

/-- Compatibility of `CriticalCollapse.gammaA c Λ p` (`Section4.GammaA`) with
`Rii153.gammaA |Λ| (c^2) p`. -/
lemma gammaA_eq_rii153 {c Λ : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) (p : ℝ × ℝ) :
    CriticalCollapse.gammaA c Λ p = Rii153.gammaA |Λ| (c ^ 2) p := by
  have huc : uCurve c Λ p.2 = RiiX2.curveU |Λ| (c ^ 2) p.2 := uCurve_eq_curveU hc hΛ p.2
  have hα : alphaC c = RiiX2.regionAlpha (c ^ 2) := rfl
  simp only [CriticalCollapse.gammaA, Rii153.gammaA, huc, hα]

/-- Every horizontal segment `[uTilde, uCurve c Λ p.2] × {p.2}` for `p ∈ regionIIBootXi`
stays inside `regionIIBootXi` (arXiv v1 L.1553–1554, RII-MAIN-GAPS §0). -/
lemma mem_regionIIBootXi_slice {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde) :
    MapsTo (fun t : ℝ => (t, p.2)) (Icc uTilde (uCurve c Λ p.2))
      (regionIIBootXi c Λ uIn uTilde vTilde) := by
  intro t ht
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have huC_p2_neg : uCurve c Λ p.2 < 0 := xi_uCurve_neg_of_neg hc hΛ hp.1.2.2.2
  have ht_neg : t < 0 := lt_of_le_of_lt ht.2 huC_p2_neg
  have hvc_le : vCurve c Λ t ≤ p.2 :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ ht_neg hp.1.2.2.2).2 ht.2
  have huC_le : uCurve c Λ p.2 ≤ uCurve c Λ vTilde :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ huC_p2_neg hTilde.2.2.2).1
      (by rw [Riid288.vCurve_uCurve hc0 hΛ hp.1.2.2.2]; exact hp.2.2.2)
  exact ⟨⟨le_trans hTilde.1 ht.1, ht_neg, hvc_le, hp.1.2.2.2⟩, ht.1, le_trans ht.2 huC_le, hp.2.2.2⟩

/-- Pointwise exponential perturbation bound: if `|x| ≤ δ ≤ 1`, then `|exp x - 1| ≤ 2 * δ`. -/
lemma abs_exp_sub_one_le_two_mul {x δ : ℝ} (hx : |x| ≤ δ) (hδ : δ ≤ 1) :
    |Real.exp x - 1| ≤ 2 * δ :=
  (Real.abs_exp_sub_one_le (hx.trans hδ)).trans (mul_le_mul_of_nonneg_left hx (by norm_num))

/-- Auxiliary algebraic identity matching the `xi`-ODE right-hand side to `RiiX2.gfCoefficient`. -/
private lemma gfCoeff_mul_eq {q α t ξ_val I_val : ℝ} (ht : t ≠ 0) :
    RiiX2.gfCoefficient q α (fun _ => I_val) (fun _ => ξ_val) t * ξ_val =
      |t|⁻¹ * ξ_val * ((ξ_val - 1) * |t| ^ (2 - α) - q - α - |t| * I_val) := by
  simp only [RiiX2.gfCoefficient]
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  ring

/-- Graph node `P:main-proposition-region-ii#improve-A3-gamma` (arXiv v1 L.1641–1649):
integrating the `ξ`-ODE via Remark 4.2 (`CompRem183.sliceFormulas`) on a fixed bootstrap
rectangle gives the exact general-solution identity for `1 / (ξ γ_{C,a})` and the
comparison `(1 + O(|u|^{2-α})) / γ = 1 / (ξ γ_{C,a})`. -/
theorem improveA3Gamma_integration {n : ℕ} (hn : 4 ≤ n) {Λ A c uIn uTilde vTilde : ℝ}
    (hΛ : Λ < 0) (hA : 0 < A) (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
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
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < c ^ 2 := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have hq1 : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by linarith)).2 (by linarith)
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
        gfCoeff_mul_eq htE.1.2.1.ne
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

/-- Graph node `P:main-proposition-region-ii#improve-A3-gamma` (arXiv v1 L.1666–1670):
pointwise comparison on a bootstrap rectangle `E` once the `|J| ≤ CJ |u|^{2-α}` bound holds
on `E` and `|u|` satisfies the parameter-only smallness thresholds. -/
theorem improveA3Gamma_on_rect {n : ℕ} (hn : 4 ≤ n) {Λ A CJ c uIn uTilde vTilde : ℝ}
    (hΛ : Λ < 0) (hA : 0 < A) (hCJ : 0 ≤ CJ)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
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
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < c ^ 2 := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have hq1 : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by linarith)).2 (by linarith)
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

/-- Graph node `P:main-proposition-region-ii#improve-A3-gamma` (arXiv v1 L.1641–1670):
conditional on the `P:bound-on-j-lemma` `SOURCE_CONCLUSION` (`hBoundOnJ`), consumes landed
`CompRem183.sliceFormulas`, `Rii153.approxGammaAEstimate_pointwise`, and
`Rii283.Xi.xiOdeAndIBound` to prove all clauses of `#improve-A3-gamma` including the
improved `(A3 II)` bound with factor `1 / 2`.

Remaining goal on the un-parameterized root `P:main-proposition-region-ii#improve-A3-gamma`:
`instantiate` `hBoundOnJ` once `P:bound-on-j-lemma` is exported. -/
theorem improveA3Gamma_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (UJ CJ : ℝ) (hUJ : 0 < UJ) (hCJ : 0 < CJ)
    (hBoundOnJ :
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-UJ) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤ CJ * |p.1| ^ (2 - α)) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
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
  obtain ⟨UX, hUX, CI, hCI, hXi⟩ := Rii283.Xi.xiOdeAndIBound n hn Λ hΛ A hA
  obtain ⟨UP, hUP, CP, hCP, hPrelim⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  let α₀ : ℝ := q * (q + 1)
  let β₀ : ℝ := 2 - α₀
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀, α₀]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let K₀ : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  let M : ℝ := 2 * CJ + A
  let C₀ : ℝ := 2 / β₀ + 3 / (q + 2)
  let k_min : ℝ := min ((4 : ℝ) ^ (2 * q - 1 / 2)) (|Λ| / (4 * (q + 2)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hk_min : 0 < k_min := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  let U₂ : ℝ := (1 / (4 * A)) ^ (1 / β₀)
  let U₃ : ℝ := (1 / (2 * K₀)) ^ (1 / (q + 1))
  let U₄ : ℝ := β₀ ^ (1 / β₀)
  let U₅ : ℝ := (1 / M) ^ (1 / β₀)
  let U₆ : ℝ := (1 / C₀) ^ (1 / β₀)
  let U₇ : ℝ := (1 / (8 * k_min⁻¹ * M)) ^ (2 / β₀)
  have hU₂ : 0 < U₂ := Real.rpow_pos_of_pos (by positivity) _
  have hU₃ : 0 < U₃ := Real.rpow_pos_of_pos (by positivity) _
  have hU₄ : 0 < U₄ := Real.rpow_pos_of_pos hβ₀ _
  have hU₅ : 0 < U₅ := Real.rpow_pos_of_pos (by positivity) _
  have hU₆ : 0 < U₆ := Real.rpow_pos_of_pos (by positivity) _
  have hU₇ : 0 < U₇ := Real.rpow_pos_of_pos (by positivity) _
  let U : ℝ := min (min UX UJ) (min UP (min U₂ (min U₃ (min U₄ (min U₅ (min U₆ U₇))))))
  have hU : 0 < U := lt_min (lt_min hUX hUJ)
    (lt_min hUP (lt_min hU₂ (lt_min hU₃ (lt_min hU₄ (lt_min hU₅ (lt_min hU₆ hU₇))))))
  let C : ℝ := max (2 * A) (max (2 * M) (C₀ + 4 * M))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hα_eq : alphaC c = α₀ := by dsimp [alphaC, α₀]; rw [hc]
  have hβ_eq : 2 - alphaC c = β₀ := by rw [hα_eq]
  have hK_eq : Riid288.curveK c Λ = K₀ := by unfold Riid288.curveK zC K₀; rw [hc]
  have hU_UX : U ≤ UX := (min_le_left (min UX UJ) _).trans (min_le_left UX UJ)
  have hU_UJ : U ≤ UJ := (min_le_left (min UX UJ) _).trans (min_le_right UX UJ)
  have hU_UP : U ≤ UP := (min_le_right (min UX UJ) _).trans (min_le_left UP _)
  have hU_U2 : U ≤ U₂ := (min_le_right (min UX UJ) _).trans
    ((min_le_right UP _).trans (min_le_left U₂ _))
  have hU_U3 : U ≤ U₃ := (min_le_right (min UX UJ) _).trans
    ((min_le_right UP _).trans ((min_le_right U₂ _).trans (min_le_left U₃ _)))
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, hU_UX], huIn.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith [huIn.1, hU_UJ], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, hU_UP], huIn.2⟩
  have hu2 : uIn ∈ Ico (-U₂) 0 := ⟨by linarith [huIn.1, hU_U2], huIn.2⟩
  have hu3 : uIn ∈ Ico (-U₃) 0 := ⟨by linarith [huIn.1, hU_U3], huIn.2⟩
  obtain ⟨hXi_eqs, hXi_deriv, _, hXi_Icont⟩ :=
    hXi c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  have hJ_bound := hBoundOnJ c hc uIn huJ Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  have hBootRect : ∀ p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde,
      |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    intro p hp
    simpa only [Real.rpow_two] using hBoot p hp
  have hPrelim_bounds := hPrelim c hc uIn huP D Ω2 r φ uTilde vTilde hTilde
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData hBootRect
  have hγ_pos : ∀ p ∈ E, 0 < Model2.renormLapse D Ω2 r p := by
    intro p hp
    have hp' : p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde := by
      rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp
    have hlo := (hPrelim_bounds p hp').1
    have hX : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
    have hY : 0 < |p.2| := abs_pos.mpr hp.1.2.2.2.ne
    have hpos : 0 < CP⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ := by positivity
    exact hpos.trans_le hlo
  have hCurveSub : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D := by
    intro t ht
    have hx : 0 < |t| := abs_pos.mpr ht.2.ne
    have htU : |t| ≤ U₃ := by
      rw [abs_of_neg ht.2]; linarith [ht.1, hu3.1]
    have he : U₃ ^ (q + 1) = 1 / (2 * K₀) := by
      dsimp [U₃]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : q + 1 ≠ 0), Real.rpow_one]
    have hb : K₀ * |t| ^ (q + 1) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hx.le htU (by positivity)).trans_eq he) hK₀.le).trans_eq
        (by field_simp [hK₀.ne'])
    have hb2 : K₀ * |t| ^ (q + 2) ≤ |t| / 2 := by
      rw [show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one, ← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right hb hx.le]
    have hvc : vCurve c Λ t = -(K₀ * |t| ^ (q + 2)) := by rw [Riid288.vCurve_eq hc0, hK_eq, hc]
    apply Or.inl
    refine ⟨ht.1, ht.2, ?_, le_rfl⟩
    change t ≤ vCurve c Λ t
    rw [hvc]
    rw [abs_of_neg ht.2] at hb2 ⊢
    linarith only [hb2, ht.2]
  have hdvr_C_pos : ∀ u ∈ Ico uIn 0, 0 < partialV D r (u, vCurve c Λ u) := by
    intro u hu
    have huU : |u| ≤ U₂ := by
      rw [abs_of_neg hu.2]; linarith [hu.1, hu2.1]
    have he : U₂ ^ β₀ = 1 / (4 * A) := by
      dsimp [U₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    have hb : A * |u| ^ β₀ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg u) huU hβ₀.le).trans_eq he) hA.le).trans_eq
        (by field_simp [hA.ne'])
    have hd := (hData (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).2.2.2.2.2.2.1
    rw [hβ_eq] at hd
    linarith [(abs_le.mp hd).1]
  have hInt := improveA3Gamma_integration hn hΛ hA hc (by simpa [U₂, hβ_eq] using hu2) hTilde
    hSol hData hCurveSub hγ_pos hdvr_C_pos (fun p hp => (hXi_eqs p hp).2.2.2.1) hXi_deriv hXi_Icont
  intro α γ γC ξ I J p hp
  obtain ⟨_, _, _, heC, hForm⟩ := hInt p hp
  have hX_pos : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hpU_le : |p.1| ≤ U := by
    rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1]
  have hpU₄ : |p.1| ≤ U₄ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hpU₅ : |p.1| ≤ U₅ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hpU₆ : |p.1| ≤ U₆ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hpU₇ : |p.1| ≤ U₇ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  have hsmall1 : |p.1| ^ (2 - alphaC c) ≤ 2 - alphaC c := by
    rw [hβ_eq]
    have he : U₄ ^ β₀ = β₀ := by
      dsimp [U₄]
      rw [← Real.rpow_mul hβ₀.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    exact (Real.rpow_le_rpow hX_pos.le hpU₄ hβ₀.le).trans_eq he
  have hsmallM : (2 * CJ + A) * |p.1| ^ (2 - alphaC c) ≤ 1 := by
    rw [hβ_eq]
    have he : U₅ ^ β₀ = 1 / M := by
      dsimp [U₅]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hX_pos.le hpU₅ hβ₀.le).trans_eq he)
      hM.le).trans_eq (by dsimp [M]; field_simp [hM.ne'])
  have hsmall0 : (2 / (2 - alphaC c) + 3 / (c ^ 2 + 2)) * |p.1| ^ (2 - alphaC c) ≤ 1 := by
    rw [hβ_eq, hc]
    have he : U₆ ^ β₀ = 1 / C₀ := by
      dsimp [U₆]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hX_pos.le hpU₆ hβ₀.le).trans_eq he)
      hC₀.le).trans_eq (by dsimp [C₀]; field_simp [hC₀.ne'])
  have hsmallA3 : 4 * (min ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2)) (|Λ| / (4 * (c ^ 2 + 2))))⁻¹ *
      (2 * CJ + A) * |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 2 := by
    rw [hβ_eq, hc]
    have he : U₇ ^ (β₀ / 2) = 1 / (8 * k_min⁻¹ * M) := by
      dsimp [U₇]
      rw [← Real.rpow_mul (by positivity),
        show 2 / β₀ * (β₀ / 2) = 1 by field_simp [hβ₀.ne'], Real.rpow_one]
    have hb := (Real.rpow_le_rpow hX_pos.le hpU₇ (by positivity : 0 ≤ β₀ / 2)).trans_eq he
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * k_min⁻¹ * M)
    refine hmul.trans_eq ?_
    dsimp [k_min, M]
    field_simp [hk_min.ne', hM.ne']
    ring
  obtain ⟨⟨e₁, he1_b, he1_eq⟩, ⟨e₂, he2_b, he2_eq⟩, hA3_imp⟩ :=
    improveA3Gamma_on_rect hn hΛ hA hCJ.le hc hTilde hγ_pos hXi_Icont
      (fun q hq => let ⟨a, b, c1, _, d⟩ := hInt q hq; ⟨a, b, c1, d⟩)
      hJ_bound hp hsmall1 hsmallM hsmall0 hsmallA3
  have hC1 : 2 * A ≤ C := le_max_left _ _
  have hC2 : 2 * M ≤ C := (le_max_left (2 * M) _).trans (le_max_right _ _)
  have hC3 : C₀ + 4 * M ≤ C := by
    have := (le_max_right (2 * M) (C₀ + 4 * M)).trans (le_max_right (2 * A) _)
    dsimp [C]; exact this
  obtain ⟨eC, heC_b, heC_eq⟩ := heC
  refine ⟨⟨eC, heC_b.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hX_pos.le _)), heC_eq⟩,
    hForm,
    ⟨e₁, he1_b.trans (mul_le_mul_of_nonneg_right (by simpa only [hβ_eq, hc] using hC3)
      (Real.rpow_nonneg hX_pos.le _)), he1_eq⟩,
    ⟨e₂, he2_b.trans (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hX_pos.le _)), he2_eq⟩,
    hA3_imp⟩

/-- Fixed Proposition 3.1 curve-data version of `improveA3Gamma_of_inputs`
(`CONSTANT_SCOPE: C(n, |Λ|)`): selects `A(n, |Λ|)` from `Rii283.uniformCurveCData`
before `c`, `uIn`, the solution fields, and the bootstrap corner.

Remaining goal on `P:main-proposition-region-ii#improve-A3-gamma`: `instantiate` `hBoundOnJ`
once `P:bound-on-j-lemma` is exported. -/
theorem improveA3Gamma_fixedCurveData_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (UJ CJ : ℝ) (hUJ : 0 < UJ) (hCJ : 0 < CJ)
    (hBoundOnJ :
      ∀ A > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-UJ) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤ CJ * |p.1| ^ (2 - α)) :
    ∃ A > 0, ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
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
  obtain ⟨_, _, A, hA, _⟩ := Rii283.uniformCurveCData n hn Λ hΛ
  obtain ⟨U, hU, C, hC, H⟩ := improveA3Gamma_of_inputs n hn Λ hΛ A hA UJ CJ hUJ hCJ (hBoundOnJ A hA)
  exact ⟨A, hA, U, hU, C, hC, H⟩

/-- Pure `C(n, |Λ|)` center-data consumer version of `improveA3Gamma_of_inputs`:
derives `HasCurveCData` on `regionI` from `HasCenterData` via
`Riid288.mainPropositionRegionII_dataOnCurveC_of_solution` and transports it to
`D := regionI ∪ E` via `Rii283.Xi.hasCurveCData_extension`.

Remaining goal on `P:main-proposition-region-ii#improve-A3-gamma`: `instantiate` `hBoundOnJ`
once `P:bound-on-j-lemma` is exported. -/
theorem improveA3Gamma_of_centerData_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (UJ CJ : ℝ) (hUJ : 0 < UJ) (hCJ : 0 < CJ)
    (hBoundOnJ :
      ∀ A > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-UJ) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤ CJ * |p.1| ^ (2 - α)) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let RI := regionI c Λ uIn
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ RI Ω2 r φ →
      HasCenterData RI (phiCenterLog c) Ω2 r φ →
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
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
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  have hq34 : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  let cPos := Real.sqrt q
  let cNeg := -Real.sqrt q
  have hcPos : cPos ^ 2 = q := Real.sq_sqrt hq0
  have hcNeg : cNeg ^ 2 = q := by dsimp [cNeg]; rw [neg_sq]; exact hcPos
  obtain ⟨U₁, hU₁, A₁, hA₁, hD₁⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ cPos (hcPos ▸ hq34) (hcPos ▸ hq1)
  obtain ⟨U₂, hU₂, A₂, hA₂, hD₂⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ cNeg (hcNeg ▸ hq34) (hcNeg ▸ hq1)
  let A := max A₁ A₂
  have hA : 0 < A := lt_max_of_lt_left hA₁
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨UM, hUM, C, hC, HM⟩ :=
    improveA3Gamma_of_inputs n hn Λ hΛ A hA UJ CJ hUJ hCJ (hBoundOnJ A hA)
  let U := min UM (min UC (min U₁ U₂))
  have hU : 0 < U := lt_min hUM (lt_min hUC (lt_min hU₁ hU₂))
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E RI D hSolRI hCenter hSolD hBoot
  have hU_UM : U ≤ UM := min_le_left _ _
  have hU_UC : U ≤ UC := (min_le_right _ _).trans (min_le_left _ _)
  have hU_U1 : U ≤ U₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU_U2 : U ≤ U₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huM : uIn ∈ Ico (-UM) 0 := ⟨by linarith [huIn.1, hU_UM], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, hU_UC], huIn.2⟩
  have hsign : c = cPos ∨ c = cNeg := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hc, hcPos])
  have hdataRI : HasCurveCData c Λ uIn RI A Ω2 r φ := by
    rcases hsign with rfl | rfl
    · have hu1 : uIn ∈ Ico (-U₁) 0 := ⟨by linarith [huIn.1, hU_U1], huIn.2⟩
      exact Rii283.hasCurveCData_mono (le_max_left A₁ A₂) (hD₁ uIn hu1 Ω2 r φ hSolRI hCenter)
    · have hu2 : uIn ∈ Ico (-U₂) 0 := ⟨by linarith [huIn.1, hU_U2], huIn.2⟩
      exact Rii283.hasCurveCData_mono (le_max_right A₁ A₂) (hD₂ uIn hu2 Ω2 r φ hSolRI hCenter)
  have hdataD : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSolD hSolRI.2.1 subset_union_left
      (fun p hp => (HC c hc uIn huC Ω2 r φ hdataRI p hp).1) hdataRI
  exact HM c hc uIn huM Ω2 r φ uTilde vTilde hTilde hSolD hdataD hBoot

end CriticalCollapse.A3g306
