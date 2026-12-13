module

public import CriticalCollapse.Proofs.Rij276.LapseFirst
public import CriticalCollapse.Proofs.Rij276.Constants
public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull

/-- Graph node RR-63A-C1, clause 6.7 (RR-63A-CLOSE L247–249):
a logarithmic derivative error bounded by C/T and its reference derivative
bounded by 1/T give the actual lapse derivative bound 3(1+C)X/T. -/
theorem lapseDerivative_bound {Ω dΩ ell bg err C T X : ℝ}
    (hΩ : 0 < Ω) (hX : 0 ≤ X) (hΩb : Ω ≤ 3*X) (_hT : 0 < T)
    (herr : |err| ≤ C/T) (hbg : |bg| ≤ 1/T)
    (he : err = ell-bg) (hl : ell = Ω⁻¹*dΩ) : |dΩ| ≤ 3*(1+C)*X/T := by
  have eell : ell = err+bg := by linarith only [he]
  have hlog : |ell| ≤ (1+C)/T := by
    rw [eell]
    have hh := (abs_add_le err bg).trans (add_le_add herr hbg)
    convert hh using 1; ring
  have hd : dΩ = Ω*ell := by
    rw [hl,← mul_assoc,mul_inv_cancel₀ hΩ.ne',one_mul]
  rw [hd,abs_mul,abs_of_pos hΩ]
  have hh := mul_le_mul hΩb hlog (abs_nonneg ell) (by positivity : 0 ≤ 3*X)
  convert hh using 1; ring

/-- Graph node RR-63A-C1, crude lapse derivatives in clause 6.7
(RR-63A-CLOSE L247–249; arXiv v1 L.1205): both actual derivatives have
uniform-weight form, with explicit constants 3(1+C_Lv) and 3(1+C_Lu).
The source lapse comparison has been rounded upwards to three. -/
theorem rr63aC1_crudeLapse {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      |partialV (regionK (c^2) K uIn) Ω p| ≤
        3*(1+lapseVConstant Λ (c^2) K)*(|p.1|/|p.2|)^(c^2)/|p.2| ∧
      |partialU (regionK (c^2) K uIn) Ω p| ≤
        3*(1+lapseUConstant Λ (c^2) K)*(|p.1|/|p.2|)^(c^2)/|p.1| := by
  let D := regionK (c^2) K uIn
  let δ := (1-c^2)*(3+2*c^2)/2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hD0 := regionK_subset_D0 (d := c^2) (uIn := uIn) hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG0 : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')
  have hlogG := hlogG0.mono hD0
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c],by nlinarith [sq_nonneg c]⟩
  obtain ⟨_,_,_,_,_,hLv0,hLu0⟩ := rr63aC1_constants_nonneg (Λ := Λ) hc hc1 hK
  have H := rr63aC1_lapseFirst hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have G := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  intro p hp hlt
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv := (hD0 hp).2
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hp.2.1,abs_of_neg hv]; linarith only [hlt]
  have hU1 := (G p hp).2.2.1
  have hV1 := hVU.trans hU1
  have hpow : |p.1|^δ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hU1 hδ
  have hTv : |p.1|^δ*Real.sqrt (|p.1|/|p.2|) ≤ |p.2|⁻¹ := by
    have hs : (Real.sqrt (|p.1|/|p.2|)*|p.2|)^2 = |p.1| * |p.2| := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ |p.1|/|p.2|)]
      field_simp
    have hprod : |p.1| * |p.2| ≤ 1 := by nlinarith [mul_le_mul hU1 hV1 hV.le zero_le_one]
    have hmul : Real.sqrt (|p.1|/|p.2|)*|p.2| ≤ 1 := by nlinarith only [hs,hprod]
    have hsqrt : Real.sqrt (|p.1|/|p.2|) ≤ |p.2|⁻¹ := by
      simpa only [one_div] using (le_div_iff₀ hV).2 hmul
    exact (mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hTu : |p.1|^δ ≤ |p.1|⁻¹ := hpow.trans ((one_le_inv₀ hU).2 hU1)
  have hLv : |partialV D (logLapseError Ω c) p| ≤ lapseVConstant Λ (c^2) K/|p.2| := by
    calc
      _ ≤ lapseVConstant Λ (c^2) K*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) := by
        have hh : |partialV D (logLapseError Ω c) p| ≤
            lapseVConstant Λ (c^2) K*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) := (H p hp hlt).1
        simpa only [mul_assoc] using hh
      _ ≤ lapseVConstant Λ (c^2) K*|p.2|⁻¹ := mul_le_mul_of_nonneg_left hTv hLv0
      _ = _ := by ring
  have hLu : |partialU D (logLapseError Ω c) p| ≤ lapseUConstant Λ (c^2) K/|p.1| := by
    have hh := mul_le_mul_of_nonneg_left hTu hLu0
    have hh' : |partialU D (logLapseError Ω c) p| ≤ lapseUConstant Λ (c^2) K*|p.1|^δ := (H p hp hlt).2
    exact hh'.trans (by simpa only [div_eq_mul_inv] using hh)
  have eGU := Model2.partialU_subset hD0 hs.2.1 hp (hlogG0.differentiableOn (by norm_num) p (hD0 hp))
  have eGV := Model2.partialV_subset hD0 hs.2.1 hp (hlogG0.differentiableOn (by norm_num) p (hD0 hp))
  have bgU : |partialU D (fun q => Real.log (lapse c q)) p| ≤ 1/|p.1| := by
    rw [eGU]
    have hh := GarfEight.garfEight_lapseU c (hD0 hp)
    rw [Real.rpow_neg_one] at hh
    have hm := mul_le_mul_of_nonneg_right hc1.le (inv_nonneg.mpr hU.le)
    simpa only [one_mul,one_div] using hh.trans hm
  have bgV : |partialV D (fun q => Real.log (lapse c q)) p| ≤ 1/|p.2| := by
    rw [eGV]
    have hh := (GarfEight.garfEight_sourceBounds c hcabs (hD0 hp)).2.2.2.2.2.2.1
    simpa only [Real.rpow_neg_one,one_div] using hh
  have eu := partialU_sub (hs.2.1 p hp) (hlog.differentiableOn (by norm_num) p hp) (hlogG.differentiableOn (by norm_num) p hp)
  have ev := partialV_sub (hs.2.1 p hp) (hlog.differentiableOn (by norm_num) p hp) (hlogG.differentiableOn (by norm_num) p hp)
  have lu := GT03.partialU_log (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp) (hs.2.2.2.2.2.1 p hp).ne'
  have lv := GT03.partialV_log (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp) (hs.2.2.2.2.2.1 p hp).ne'
  exact ⟨lapseDerivative_bound (hs.2.2.2.2.2.1 p hp) (by positivity) (G p hp).2.2.2.2.2.1 hV hLv bgV ev lv,
    lapseDerivative_bound (hs.2.2.2.2.2.1 p hp) (by positivity) (G p hp).2.2.2.2.2.1 hU hLu bgU eu lu⟩

end CriticalCollapse.Rij276
