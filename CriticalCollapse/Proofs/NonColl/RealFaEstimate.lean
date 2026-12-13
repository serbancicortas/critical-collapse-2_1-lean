module

public import CriticalCollapse.Proofs.NonColl.RealScalarLeading
public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.Faest305.FaEstimate

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Faest305 Duphia302 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1469–1472):
the first two forcing majorants are pointwise real-c computations.
All scalar-leading inputs retain their actual source-domain derivatives. -/
theorem l94Audit_realFaPointwise
    {c Λ uIn : ℝ} (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    (hΛ : Λ < 0)
    {R : Set (ℝ × ℝ)} {φa : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) (habs1 : |p.1| ≤ 1)
    {C_fc C_dv C_du : ℝ} (hC_fc : 0 ≤ C_fc) (hC_dv : 0 ≤ C_dv) (hC_du : 0 ≤ C_du)
    (hfc : |2 * partialU R (partialV R φa) p +
        (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
      C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|))
    (hdv : ∃ e₃ : ℝ, |e₃| ≤ C_dv * |p.1| ^ (2 - alphaC c) ∧
      partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + e₃))
    (hdu : ∃ e : ℝ, |e| ≤ C_du * |p.1| ^ (2 - alphaC c) ∧
      partialU R φa p = c / |p.1| * (1 + e)) :
    let Fa_p := 2 * partialU R (partialV R φa) p +
      (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p +
      (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p
    let C₁ := max C_fc 2
    let C₂ := max (C_fc * (1 + C_dv) + (1 + C_du) * Real.sqrt (Riid288.curveK c Λ))
      (2 * (1 + C_du) * |Λ|)
    |Fa_p| ≤ C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
        |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ∧
    |Fa_p| ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
        |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
  intro Fa_p C₁ C₂
  have hc0 : 0 < c ^ 2 := by linarith
  have hu_pos : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hdvR_pos : 0 < dvRA c Λ p := Phias301.dvRA_pos
  have hr_inv : |(-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p| =
      2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
    have h1 : (-p.1 / 2)⁻¹ = 2 * |p.1| ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, abs_of_neg hp.2.1]
      field_simp [hp.2.1.ne]
    rw [h1, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hdvR_pos]
    ring
  have hbd1_base : |Fa_p| ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
      2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
    dsimp [Fa_p]
    calc |2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p +
            (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p|
        ≤ |2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| +
            |(-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p| := abs_add_le _ _
      _ ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
          rw [hr_inv]
          exact add_le_add hfc le_rfl
  have hbd1 : |Fa_p| ≤ C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
      |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
    have ht1 : 0 ≤ |p.1| ^ (1 - alphaC c) * |partialV R φa p| := by positivity
    have ht2 : 0 ≤ |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p| := by positivity
    calc |Fa_p|
        ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := hbd1_base
      _ ≤ C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            C₁ * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ht2)
      _ = C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
            |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by ring
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc2) (show 0 < c ^ 2 + 2 by positivity)]
  have hw1 : |p.1| ^ (2 - alphaC c) ≤ 1 := Real.rpow_le_one (abs_nonneg _) habs1 hβ.le
  have hc_abs : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hc2.le).trans_eq Real.sqrt_one
  obtain ⟨e₃, he₃, hdv_eq⟩ := hdv
  have h1e₃ : |1 + e₃| ≤ 1 + C_dv := by
    have he₃' : |e₃| ≤ C_dv := he₃.trans (mul_le_of_le_one_right hC_dv hw1)
    calc |1 + e₃| ≤ |1| + |e₃| := abs_add_le 1 e₃
      _ ≤ 1 + C_dv := by norm_num; exact he₃'
  have hprod : p.1 * p.2 = |p.1| * |p.2| := by
    rw [abs_of_neg hp.2.1, abs_of_neg hp.2.2.2]; ring
  have hsqrt : Real.sqrt (p.1 * p.2) = |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) := by
    rw [hprod, Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hsqrt_pos : 0 < |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) := by positivity
  have hdv_bd : |partialV R φa p| ≤
      (1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    rw [hdv_eq, abs_mul, abs_div, hsqrt, abs_of_pos hsqrt_pos]
    have hfrac : |c| / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)) ≤
        |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
      have h1 : |c| / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)) ≤
          1 / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)) :=
        div_le_div_of_nonneg_right hc_abs hsqrt_pos.le
      refine h1.trans_eq ?_
      rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le, one_div, mul_inv_rev, mul_comm]
    calc (|c| / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ))) * |1 + e₃|
        ≤ (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) * (1 + C_dv) :=
          mul_le_mul hfrac h1e₃ (abs_nonneg _) (by positivity)
      _ = (1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
  have hterm1 : C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) ≤
      C_fc * (1 + C_dv) * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    have hpow_u : |p.1| ^ (1 - alphaC c) * |p.1| ^ (-(1 / 2 : ℝ)) = |p.1| ^ (1 / 2 - alphaC c) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      ring
    calc C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|)
        ≤ C_fc * (|p.1| ^ (1 - alphaC c) *
            ((1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))))) := by gcongr
      _ = C_fc * (1 + C_dv) *
            ((|p.1| ^ (1 - alphaC c) * |p.1| ^ (-(1 / 2 : ℝ))) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
      _ = C_fc * (1 + C_dv) * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) := by
          rw [hpow_u]
  obtain ⟨e, he, hdu_eq⟩ := hdu
  have h1e : |1 + e| ≤ 1 + C_du := by
    have he' : |e| ≤ C_du := he.trans (mul_le_of_le_one_right hC_du hw1)
    calc |1 + e| ≤ |1| + |e| := abs_add_le 1 e
      _ ≤ 1 + C_du := by norm_num; exact he'
  have hdu_bd : |partialU R φa p| ≤ (1 + C_du) * |p.1| ^ (-1 : ℝ) := by
    rw [hdu_eq, abs_mul, abs_div, abs_abs, Real.rpow_neg_one]
    calc |c| / |p.1| * |1 + e|
        ≤ 1 / |p.1| * (1 + C_du) := by gcongr
      _ = (1 + C_du) * |p.1|⁻¹ := by ring
  have hterm2 : 2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ≤
      (1 + C_du) * Real.sqrt (Riid288.curveK c Λ) *
          (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
        2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
    have hu_m2 : |p.1| ^ (-1 : ℝ) * |p.1| ^ (-1 : ℝ) = |p.1| ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      norm_num
    have hu_c2 : |p.1| ^ (-2 : ℝ) * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)) =
        |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) := by
      have hadd : |p.1| ^ (-2 : ℝ) * |p.1| ^ (c ^ 2 + 2) = |p.1| ^ (c ^ 2) := by
        rw [← Real.rpow_add hu_pos]
        congr 1
        ring
      calc |p.1| ^ (-2 : ℝ) * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2))
          = (|p.1| ^ (-2 : ℝ) * |p.1| ^ (c ^ 2 + 2)) * |p.2| ^ (-c ^ 2) := by ring
        _ = |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) := by rw [hadd]
    have hdvr_bd := dvRA_le_half_add (Λ := Λ) hc0 p
    have hu_cmp := abs_u_inv_sq_le_regionII hc1 hc2 hΛ hp habs1
    calc 2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|)
        ≤ 2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * ((1 + C_du) * |p.1| ^ (-1 : ℝ))) := by gcongr
      _ = 2 * (1 + C_du) * (|p.1| ^ (-2 : ℝ) * dvRA c Λ p) := by
          rw [← hu_m2]; ring
      _ ≤ 2 * (1 + C_du) *
            (|p.1| ^ (-2 : ℝ) * (1 / 2 + |Λ| * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)))) := by
          gcongr
      _ = (1 + C_du) * |p.1| ^ (-2 : ℝ) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (-2 : ℝ) * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2))) := by
          ring
      _ = (1 + C_du) * |p.1| ^ (-2 : ℝ) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by rw [hu_c2]
      _ ≤ (1 + C_du) * (Real.sqrt (Riid288.curveK c Λ) *
            (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)))) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by gcongr
      _ = (1 + C_du) * Real.sqrt (Riid288.curveK c Λ) *
            (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by ring
  have hbd2 : |Fa_p| ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
      |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
    have hA_nonneg : 0 ≤ |p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) := by positivity
    have hB_nonneg : 0 ≤ |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) := by positivity
    calc |Fa_p|
        ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := hbd1_base
      _ ≤ (C_fc * (1 + C_dv) + (1 + C_du) * Real.sqrt (Riid288.curveK c Λ)) *
              (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
            (2 * (1 + C_du) * |Λ|) * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
          linarith [hterm1, hterm2]
      _ ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
            C₂ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA_nonneg)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hB_nonneg)
      _ = C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
            |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by ring
  exact ⟨hbd1,hbd2⟩

/-- Source L.1428–1430: real approximate theta transport, with both signs of c. -/
private theorem realFaThetaTransport {c Λ uIn : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (θC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (thetaA c Λ θC) R ∧
    ∀ p ∈ R, partialU R (thetaA c Λ θC) p =
      -(Λ / 2) * (-p.1 / 2) * gammaA c Λ p * thetaA c Λ θC p := by
  have hV : vCurve |c| Λ = vCurve c Λ := Rii283.vCurve_abs_parameter c Λ
  have hR : regionII |c| Λ uIn = regionII c Λ uIn := Rii283.regionII_abs_parameter c Λ uIn
  have hA : thetaA |c| Λ θC = thetaA c Λ θC :=
    (Phia285.approximation_square_parameter (Λ := Λ) (uIn := uIn) (sq_abs c) θC (fun _ => 0)).2.2.2.1
  have hG : gammaA |c| Λ = gammaA c Λ := by
    funext p
    simp only [gammaA, alphaC, uCurve, zC, sq_abs]
  obtain ⟨hsm, _, heq⟩ := Rii295.thetaA_contDiffOn_and_transport_arbitraryC
    (abs_pos.mpr hc) (by simpa only [sq_abs] using hc1) hΛ θC
    (uIn := uIn) (by rwa [hV])
  rw [hR, hA] at hsm
  rw [hR, hA, hG] at heq
  exact ⟨hsm, heq⟩


/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1469–1472):
the actual scalar approximation supplies the unweighted and weighted Fa
majorants at every real parameter in the source range. The curve-data
constant A is standing before all cutoffs and comparison constants. -/
theorem l94Audit_realFaEstimate {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun p =>
        2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p +
          (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ R,
        |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
          |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        |(|l94VChart m p.2| ^ (2 * m - 1)) * Fa p| ≤
          C * (|p.1| ^ (1 / 2 - alphaC c) * |l94VChart m p.2| ^ (m - 1) + |p.1| ^ (c ^ 2)) := by
  intro m
  have hcn : c ≠ 0 := by intro h; norm_num [h] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨US,hUS,CS,hCS,HS⟩ := l94Audit_realScalarLeading hc hc1 hΛ A hA
  obtain ⟨UF,hUF,CF,hCF,HF⟩ := l94Audit_realScalarForcing hcn hc1 hΛ
  obtain ⟨UC,hUC,HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let U := min 1 (min US (min UF UC))
  let C := max (CF * (1 + CS) + (1 + CS) * Real.sqrt (Riid288.curveK c Λ))
    (2 * (1 + CS) * |Λ|)
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨U,lt_min one_pos (lt_min hUS (lt_min hUF hUC)),C,hC,?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa Fa hSol hData p hp
  have huS : uIn ∈ Ico (-US) 0 := ⟨by
    linarith only [huIn.1,(min_le_right 1 (min US (min UF UC))).trans (min_le_left US (min UF UC))],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by
    linarith only [huIn.1,(min_le_right 1 (min US (min UF UC))).trans
      ((min_le_right US (min UF UC)).trans (min_le_left UF UC))],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by
    linarith only [huIn.1,(min_le_right 1 (min US (min UF UC))).trans
      ((min_le_right US (min UF UC)).trans (min_le_right UF UC))],huIn.2⟩
  have hu1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith only [hp.1,huIn.1,min_le_left 1 (min US (min UF UC))]
  have hcurve := HC uIn huC Ω2 r φ hData
  obtain ⟨hθ,_⟩ := scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hSol hcurve
  have hmap : MapsTo (fun u : ℝ => (u,vCurve c Λ u)) (Ico uIn 0) RI :=
    fun u hu => (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩)).1
  have hφC := phiC_contDiffOn_two hcn RI φ hSol.2.2.2.2.1 hmap
  have hreg := l94Audit_realScalarRegularity hcn hc1 hΛ huIn.2 θC φC hθ (hφC.of_le (by norm_num))
  obtain ⟨hθsm,hθtr⟩ := realFaThetaTransport hcn hc1 hΛ θC (uIn := uIn) hθ
  have hcancel := (HF uIn huF θC φa hθsm hθtr hreg.2 p hp).2.2
  obtain ⟨_,hV,hU⟩ := HS uIn huS Ω2 r φ hSol hData p hp
  have hfa := (l94Audit_realFaPointwise hc hc1 hΛ hp hu1 hCF.le hCS.le hCS.le hcancel hV hU).2
  refine ⟨hfa,?_⟩
  let W := l94VChart m p.2
  have hW : 0 < |W| := abs_pos.mpr ((l94Audit_chartInverse hm).1 hp.2.2.2).ne
  have hvpow : |p.2| = |W| ^ (2 * m) := by
    have hv := (l94Audit_chartInverse hm).2.2.1 p.2 hp.2.2.2
    apply_fun abs at hv
    have hv' : |p.2| = abs (|W| ^ (2 * m)) := by
      simpa only [RiiX2.inverseVChart,abs_neg] using hv.symm
    rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg W) _)] at hv'
  have hrel : 2 * m * c ^ 2 = 2 * m - 1 := by
    dsimp [m]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
    ring
  have hp₁ : |W| ^ (2 * m - 1) * |p.2| ^ (-(1 / 2 : ℝ)) = |W| ^ (m - 1) := by
    rw [hvpow,← Real.rpow_mul hW.le,← Real.rpow_add hW]
    congr 1
    ring
  have hp₂ : |W| ^ (2 * m - 1) * |p.2| ^ (-c ^ 2) = 1 := by
    rw [hvpow,← Real.rpow_mul hW.le,← Real.rpow_add hW]
    rw [show 2 * m - 1 + 2 * m * (-c ^ 2) = 0 by nlinarith only [hrel],Real.rpow_zero]
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hW _)]
  refine (mul_le_mul_of_nonneg_left hfa (Real.rpow_nonneg hW.le _)).trans_eq ?_
  change |W| ^ (2 * m - 1) *
    (C * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
      |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2))) = _
  calc
    _ = C * (|p.1| ^ (1 / 2 - alphaC c) * (|W| ^ (2 * m - 1) * |p.2| ^ (-(1 / 2 : ℝ))) +
      |p.1| ^ (c ^ 2) * (|W| ^ (2 * m - 1) * |p.2| ^ (-c ^ 2))) := by ring
    _ = _ := by rw [hp₁,hp₂,mul_one]

end CriticalCollapse.NonColl
