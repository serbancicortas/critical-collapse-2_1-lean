module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundFields
public import CriticalCollapse.Proofs.Riabc272.SourceBounds

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211 Riabc272 Rij276 GarfExact

/-- Graph node BG-CEPS, Step 6: the source
absolute scalar error gives both the sharper absolute curve error and the
relative error, with fixed explicit coefficients. -/
theorem bgCeps_scalarPointwise {U v K c C0 Cv P : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < v) (hVU : v ≤ U)
    (hK : 0 < K) (hd : 0 ≤ c^2) (hC0 : 0 ≤ C0) (hCv : 0 ≤ Cv)
    (hc0 : c ≠ 0) (hstrip : K*U^(c^2+2) ≤ v)
    (hPhi : |P-c/(Real.sqrt (U*v)+v)| ≤
      2*C0*U*(U/v)^(c^2)+Cv*U^((1-c^2)*(3+2*c^2)/2)) :
    |P-c/(Real.sqrt (U*v)+v)| ≤ (2*C0*K^(-c^2)+Cv)*U^(1-c^2*(c^2+1)) ∧
    ∃ e : ℝ, P=(c/(Real.sqrt (U*v)+v))*(1+e) ∧
      |e| ≤ (2*(2*C0+Cv)/|c|)*(K^(-c^2)+1)*U^(2-c^2*(c^2+1)) := by
  have hδ : (1-c^2)*(3+2*c^2)/2=1+(c^2+1)/2-c^2*(c^2+1) := by ring
  rw [hδ] at hPhi
  have hmon := bgCepsB1p_stripMonomial hU hV hK hd hstrip
  have hmon1 : U*(U/v)^(c^2) ≤ K^(-c^2)*U^(1-c^2*(c^2+1)) := by
    have hh := (div_le_div_iff_of_pos_right hU).mpr hmon
    convert hh using 1
    · field_simp
    · rw [mul_div_assoc,← Real.rpow_sub_one hU.ne']
      congr 2
      ring
  have hother : U^(1+(c^2+1)/2-c^2*(c^2+1)) ≤ U^(1-c^2*(c^2+1)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by nlinarith only [hd])
  have hphiAbs : |P-c/(Real.sqrt (U*v)+v)| ≤ (2*C0*K^(-c^2)+Cv)*U^(1-c^2*(c^2+1)) := by
    have hm := mul_le_mul_of_nonneg_left hmon1 (show 0 ≤ 2*C0 by positivity)
    have ho := mul_le_mul_of_nonneg_left hother hCv
    nlinarith only [hPhi,hm,ho]
  have hpw : U*(U/v)^(c^2)=U^(c^2+1)*v^(-c^2) := by
    rw [Real.div_rpow hU.le hV.le,Real.rpow_neg hV.le,Real.rpow_add hU,Real.rpow_one]
    ring
  have hphiSrc : |P-c/(Real.sqrt (U*v)+v)| ≤
      (2*C0+Cv)*(U^(c^2+1)*v^(-c^2)+U^(1+(c^2+1)/2-c^2*(c^2+1))) := by
    rw [show 2*C0*U*(U/v)^(c^2)=(2*C0)*(U*(U/v)^(c^2)) by ring,hpw] at hPhi
    nlinarith only [hPhi,mul_nonneg hCv (show 0 ≤ U^(c^2+1)*v^(-c^2) by positivity),
      mul_nonneg (show 0 ≤ 2*C0 by positivity) (show 0 ≤ U^(1+(c^2+1)/2-c^2*(c^2+1)) by positivity)]
  have hrel := bgCepsB1p_scalarRelative hU hU1 hV hVU hK hd
    (show 0 ≤ 2*C0+Cv by positivity) hc0 hstrip hphiSrc
  have hphiG : c/(Real.sqrt (U*v)+v) ≠ 0 := div_ne_zero hc0 (by positivity)
  refine ⟨hphiAbs,P/(c/(Real.sqrt (U*v)+v))-1,?_,hrel⟩
  field_simp
  ring

/-- Graph node BG-CEPS, Steps 1,5,6:
the actual solution on a general K strip satisfies the log-lapse, radius
and scalar estimates at every point below the fixed monomial cap A.
All estimates are derived from the qualitative solution and centre data;
the constants precede the cone, fields, and evaluation point. -/
theorem bgCeps_solution_pointwise (c Λ K A : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hA : 0 ≤ A) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C > 0, ∀ uIn ∈ Ico (-U0) 0,
      let D := regionK (c^2) K uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ p ∈ D, |p.2| ≤ A*|p.1|^(c^2+2) →
        0 < renormLapse D Ω r p ∧
        |Real.log (renormLapse D Ω r p)-Real.log (gamma c p)| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        partialV D r p ∈ Icc (1/4) (3/4) ∧
        |r p-|p.1|/2| ≤ C*(|p.1|^3+|p.1|^(c^2+2)) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 ∧
        |partialV D φ p-c/(Real.sqrt (|p.1| *|p.2|)+|p.2|)| ≤ C*|p.1|^(1-c^2*(c^2+1)) ∧
        ∃ e : ℝ, partialV D φ p=(c/(Real.sqrt (|p.1| *|p.2|)+|p.2|))*(1+e) ∧
          |e| ≤ C*|p.1|^(2-c^2*(c^2+1)) := by
  let C0 := radiusConstant Λ (c^2)
  let Cv := scalarVConstant Λ (c^2) K
  let Cg := gammaConstant Λ (c^2) K
  let Cr := C0*K^(-(c^2))
  let Cp := 2*C0*K^(-(c^2))+Cv
  let Cs := 2*C0+Cv
  let Ce := (2*Cs/|c|)*(K^(-(c^2))+1)
  let C := Cg+Cr+C0+A+Cp+Ce+1
  have hC0 : 0 ≤ C0 := by dsimp [C0,radiusConstant]; positivity
  have hCv : 0 ≤ Cv := (rr63aC1_constants_nonneg hc hc1 hK).2.2.1
  have hCg : 0 ≤ Cg := (riaBc_constants_positive (Λ := Λ) (d := c^2) hK).2.2.le
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hgC : Cg ≤ C := by dsimp [C]; linarith
  have hrC : Cr ≤ C := by dsimp [C]; linarith
  have h0C : C0 ≤ C := by dsimp [C]; linarith
  have hAC : A/2 ≤ C := by dsimp [C]; linarith
  have hpC : Cp ≤ C := by dsimp [C]; linarith
  have heC : Ce ≤ C := by dsimp [C]; linarith
  let U0 := min 1 (bootstrapThreshold Λ (c^2) K)
  have hU0 : 0 < U0 := lt_min zero_lt_one (riaBc_threshold_positive hΛ hc hc1 hK)
  refine ⟨U0,hU0,min_le_left _ _,C,hC,?_⟩
  intro uIn huIn D Ω r φ hs hdata p hp hcap
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]
    have := min_le_right 1 (bootstrapThreshold Λ (c^2) K)
    linarith only [huIn.1,this]
  have hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q := by
    intro q hq hlt
    exact lt_of_le_of_ne (hdata.1 q hq).1
      (fun he => hlt.ne ((hdata.1 q hq).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ D → r (t,t)=0 ∧ partialV D r (t,t)=1/2 ∧
      Ω (t,t)=1 ∧ φ (t,t)=phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p hp
  have hLog := riaBc_global_gamma hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p hp
  have hPhi := (rr63aC1_scalarFirst hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p hp).2
  have hp0 : p ∈ D0 := regionK_subset_D0 hK hp
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := hp0.2
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hUU : |p.1| ≤ U0 := by rw [abs_of_neg hu]; linarith only [hp.1,huIn.1]
  have hU1 : |p.1| ≤ 1 := hUU.trans (min_le_left _ _)
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hu,abs_of_neg hv]
    linarith only [hp0.1]
  have hstrip : K*|p.1|^(c^2+2) ≤ |p.2| := by
    rw [abs_of_neg hv]
    linarith only [hp.2.2.2]
  have hr0 : 0 ≤ r p := (hdata.1 p hp).1
  have hru : r p ≤ |p.1| := by
    have hh := hRad.2.2.2.2.2.1
    rw [abs_of_neg hu]
    linarith only [hh,hv,hu]
  have hmon := bgCepsB1p_stripMonomial hU hV hK (sq_nonneg c) hstrip
  have hrmon : (r p)^2*(|p.1|/|p.2|)^(c^2) ≤ K^(-(c^2))*|p.1|^(2-c^2*(c^2+1)) := by
    calc
      _ ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) := by gcongr
      _ ≤ _ := hmon
  have hrv : |partialV D r p-1/2| ≤ Cr*|p.1|^(2-c^2*(c^2+1)) :=
    (hRad.2.2.2.2.2.2.1).trans (by dsimp [Cr]; nlinarith only [mul_le_mul_of_nonneg_left hrmon hC0])
  have hruErr : |partialU D r p+1/2| ≤ C0*|p.1|^2 := by
    have hh := hRad.2.2.2.2.2.2.2.1
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0)
    exact hh'.trans (by
      change C0*(r p*|p.1|) ≤ C0*|p.1|^2
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hru hU.le) hC0
      nlinarith only [hm])
  have hradErr : |r p-radius p| ≤ C0*|p.1|^3 := by
    have hh := hRad.2.2.2.2.2.2.2.2
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0)
    exact hh'.trans (by
      change C0*((r p)^2*|p.1|) ≤ C0*|p.1|^3
      have hr2 : (r p)^2 ≤ |p.1|^2 := pow_le_pow_left₀ hr0 hru 2
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2 hU.le) hC0
      nlinarith only [hm])
  have hrad : |r p-|p.1|/2| ≤ C*(|p.1|^3+|p.1|^(c^2+2)) := by
    have heq : r p-|p.1|/2=(r p-radius p)+p.2/2 := by
      dsimp only [radius]
      rw [abs_of_neg hu]
      ring
    rw [heq]
    have hvh : |p.2/2| ≤ A/2*|p.1|^(c^2+2) := by
      rw [abs_div]; norm_num
      linarith only [hcap]
    calc
      _ ≤ |r p-radius p|+|p.2/2| := abs_add_le _ _
      _ ≤ C0*|p.1|^3+A/2*|p.1|^(c^2+2) := add_le_add hradErr hvh
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h0C (show 0 ≤ |p.1|^3 by positivity),
        mul_le_mul_of_nonneg_right hAC (show 0 ≤ |p.1|^(c^2+2) by positivity)]
  have hGdiff : DifferentiableWithinAt ℝ (phi c) D p :=
    (garfExact_phi_jet c hp0).differentiableAt.differentiableWithinAt
  have heV : partialV D (phi c) p=c/(Real.sqrt (|p.1| *|p.2|)+|p.2|) := by
    have he := Model2.partialV_subset (regionK_subset_D0 hK) hs.2.1 hp
      ((garfExact_phi_jet c hp0).differentiableAt.differentiableWithinAt)
    rw [he,(garfExact_first c hp0).2.2.2.1]
    dsimp only [phiV,a,b]
    rw [abs_of_neg hu,abs_of_neg hv,Real.sqrt_mul (by linarith : 0 ≤ -p.1)]
    congr 1
    nlinarith only [Real.sq_sqrt (by linarith only [hv] : 0 ≤ -p.2)]
  rw [partialV_sub (hs.2.1 p hp)
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp) hGdiff,heV] at hPhi
  change _ ≤ 2*C0*|p.1| *(|p.1|/|p.2|)^(c^2)+Cv*|p.1|^((1-c^2)*(3+2*c^2)/2) at hPhi
  obtain ⟨hphiAbs,hrelative⟩ := bgCeps_scalarPointwise hU hU1 hV hVU hK
    (sq_nonneg c) hC0 hCv hc0 hstrip hPhi
  refine ⟨div_pos (hs.2.2.2.2.2.1 p hp) (by linarith only [hRad.1]),
    hLog.trans (by gcongr),hrv.trans (by gcongr),⟨hRad.1,hRad.2.1⟩,hrad,
    hruErr.trans (by gcongr),hphiAbs.trans (by gcongr),?_⟩
  obtain ⟨e,he,heb⟩ := hrelative
  exact ⟨e,he,heb.trans (by
    change Ce*|p.1|^(2-c^2*(c^2+1)) ≤ C*|p.1|^(2-c^2*(c^2+1))
    exact mul_le_mul_of_nonneg_right heC (by positivity))⟩

end CriticalCollapse.MiscBGA
