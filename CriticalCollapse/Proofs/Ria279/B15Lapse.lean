module

public import CriticalCollapse.Proofs.Ria279.B15Source
public import CriticalCollapse.Proofs.Ria279.B15Log
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node RIB-B15, Steps 4–5 (RI-GAPS-B L151–161):
the exact logarithmic lapse and squared-lapse difference weights,
including the uniform epsilon_K control, from H, U and P1 alone. -/
theorem ribB15_logLapse_source {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |logLapseError Ω c p| ≤ 4*L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ∧
      |logLapseError Ω c p| ≤ 4*L*epsilonK (c^2) K uIn ∧
      |Ω p-lapse c p| ≤ 4*L*C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) := by
  intro CG A B T L D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have H := ribB15_bulk_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hlogL : ContDiffOn ℝ 2 (logLapseError Ω c) D := hlog.sub hlogG
  intro p hpD
  have huv : p.1 ≤ p.2 := hpD.2.2.1
  have hv : p.2 < 0 := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have htri := riaEs_region_triangle (sq_nonneg c) hK hpD
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  have hr0 := (hdata.1 p hpD).1
  have hgeo := (E p hpD).1
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hgeo.2.2.2.2.2.1,hv,hpD.2.1]
  have hmon : ∀ t ∈ Icc p.1 p.2, r (p.1,t) ≤ r p := by
    by_cases he : p.1 = p.2
    · intro t ht
      have et : t = p.1 := by linarith only [ht.1,ht.2,he]
      rw [et]
      exact le_of_eq (congrArg r (show (p.1,p.1) = p from Prod.ext rfl he))
    have hlt := lt_of_le_of_ne huv he
    have hz := riaIe_source_centre hlt hs hdata hD0 htri
    have hm := improveA3_radius_monotonicity hs hΛ.le hlt htri
      (fun q hqT => (hdata.1 q (htri hqT)).1)
      (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
    exact fun t ht => hm.2.1 _ ⟨le_rfl,ht.1,ht.2⟩
  have hzero : logLapseError Ω c (p.1,p.1) = 0 := by
    have ht : (p.1,p.1) ∈ D := hseg p.1 ⟨le_rfl,huv⟩
    have hg := garfExact_centre c p.1 hpD.2.1
    dsimp only [logLapseError]
    rw [(hΓ p.1 ht).2.2.1,hg.2.2.2.2.2.2.1]
    simp only [Real.log_one,sub_self]
  have hmajor (t : ℝ) (ht : t ∈ Ioo p.1 p.2) :
      |partialV D (logLapseError Ω c) (p.1,t)| ≤
        L*r p*(|p.1|^(c^2+1/2)*|t|^(-c^2-1/2)) := by
    have hh := (H (p.1,t) (hseg t ⟨ht.1.le,ht.2.le⟩)).2.2.2
    change |partialV D (logLapseError Ω c) (p.1,t)| ≤ L*r (p.1,t)*(|p.1|^(c^2+1/2)*|t|^(-c^2-1/2)) at hh
    have hm := mul_le_mul_of_nonneg_left (hmon t ⟨ht.1.le,ht.2.le⟩)
      (show 0 ≤ L*(|p.1|^(c^2+1/2)*|t|^(-c^2-1/2)) by positivity)
    nlinarith only [hh,hm]
  have hk := ribB15_outgoing_integral huv hv hc
  have hint := outgoing_null_majorant huv
    (hlogL.continuousOn.comp (by fun_prop) hseg) hseg
    (fun t ht => hlogL.differentiableOn (by norm_num) _ (hseg t ⟨ht.1.le,ht.2.le⟩))
    hmajor (hk.1.const_mul (L*r p))
  rw [hzero,sub_zero,intervalIntegral.integral_const_mul] at hint
  have hm := mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ L*r p by positivity)
  have hlogbd : |logLapseError Ω c p| ≤
      4*L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) := by nlinarith only [hint,hm]
  refine ⟨hlogbd,?_,?_⟩
  · have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hv,abs_of_neg hpD.2.1]; linarith only [huv]
    obtain ⟨hUZ,_,hZV,_⟩ := ribB15_weights (d := c^2) hV hVU
    have heW : |p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2) =
        (|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2))*|p.2| := by
      rw [mul_assoc,← Real.rpow_add_one hV.ne']
      congr 2; ring
    have hweight : r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ≤
        |p.1|^2*(|p.1|/|p.2|)^(c^2) := by
      rw [heW,← hUZ]
      have h1 := mul_le_mul_of_nonneg_left hZV (show 0 ≤ r p*|p.1| by positivity)
      have h2 := mul_le_mul_of_nonneg_right hRU
        (show 0 ≤ |p.1| *(|p.1|/|p.2|)^(c^2) by positivity)
      nlinarith only [h1,h2]
    have hdpos : 0 ≤ 2-c^2*(c^2+1) := by
      nlinarith only [hc1,mul_nonneg (show 0 ≤ 1-c^2 by linarith only [hc1])
        (show 0 ≤ c^2+2 by positivity)]
    have hUi : |p.1| ≤ |uIn| := by rw [abs_of_neg hpD.2.1,abs_of_neg huIn]; linarith only [hpD.1]
    have hpoint0 := riaEs_region_weight (sq_nonneg c) hK hpD
    have hpoint1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hUi hdpos)
      (Real.rpow_nonneg hK.le (-(c^2)))
    have hpoint : |p.1|^2*(|p.1|/|p.2|)^(c^2) ≤ epsilonK (c^2) K uIn :=
      hpoint0.trans hpoint1
    have hm := mul_le_mul_of_nonneg_left (hweight.trans hpoint) (show 0 ≤ 4*L by positivity)
    nlinarith only [hlogbd,hm]
  · have hx := hs.2.2.2.2.2.1 p hpD
    have hy := hG.2.2.2.2.2.1 p hpD
    have hgb := (GarfEight.garfEight_lapseSize c (hD0 hpD)).2.2.1
    change lapse c p ≤ (|p.1|/|p.2|)^(c^2) at hgb
    have hgbC := mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (by positivity : 0 ≤ |p.1|/|p.2|) (c^2))
    have hh := ribB15_lapse_of_log hx hy (hΩ p hpD) (hgb.trans (by simpa using hgbC))
    have hm := mul_le_mul_of_nonneg_left hlogbd
      (show 0 ≤ C*(|p.1|/|p.2|)^(c^2) by positivity)
    have heW := ribB15_lapse_weight (d := c^2) hU hV
    change |Ω p-lapse c p| ≤ C*(|p.1|/|p.2|)^(c^2)*|logLapseError Ω c p| at hh
    calc
      _ ≤ C*(|p.1|/|p.2|)^(c^2)*(4*L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2))) := hh.trans hm
      _ = _ := by rw [show C*(|p.1|/|p.2|)^(c^2)*(4*L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2))) =
          4*L*C*r p*((|p.1|/|p.2|)^(c^2)*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2))) by ring,heW]

end CriticalCollapse.Ria279
