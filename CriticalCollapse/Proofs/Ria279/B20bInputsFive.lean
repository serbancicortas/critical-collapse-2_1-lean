module

public import CriticalCollapse.Proofs.Ria279.B20bTransfer
public import CriticalCollapse.Proofs.Ria279.B15Lapse

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2B, B15 input conversions (RI-GAPS-B L183–189):
the two improved lapse weights and the radius geometry in ratio form. -/
theorem ribLapse2B_B15_inputs5 {Λ c K C uIn : ℝ}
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
    let CB := L+4*L*C
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      0 ≤ r p ∧ r p ≤ |p.1| ∧
      |Ω p-lapse c p| ≤ CB*r p*|p.2| *(|p.1|/|p.2|)^(2*c^2+1/2) ∧
      |lapse c p| ≤ (|p.1|/|p.2|)^(c^2) ∧
      |partialV D (fun q => Real.log (Ω q)) p-partialV D (fun q => Real.log (lapse c q)) p| ≤
        CB*r p*(|p.1|/|p.2|)^(c^2+1/2) := by
  intro CG A B T L CB D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have B15 := ribB15_bulk_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have B15Ω := ribB15_logLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG0 : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')
  have hlogG := hlogG0.mono hD0
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩
  intro p hpD
  have hv : p.2 < 0 := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  let x := |p.1|/|p.2|
  have hx : 1 ≤ x := (one_le_div hV).2 (by
    rw [abs_of_neg hv,abs_of_neg hpD.2.1]; linarith only [hpD.2.2.1])
  have hgeo := (E p hpD).1
  have hr0 : 0 ≤ r p := by linarith only [hgeo.2.2.2.2.1,hpD.2.2.1]
  have hRU : r p ≤ |p.1| := by
    rw [abs_of_neg hpD.2.1]
    linarith only [hgeo.2.2.2.2.2.1,hv,hpD.2.1]
  have hΩdiff := (B15Ω p hpD).2.2
  change |Ω p-lapse c p| ≤ 4*L*C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) at hΩdiff
  have heW : |p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2) = |p.2| *x^(2*c^2+1/2) := by
    convert ribLapse2B_B15_weight (a := 2*c^2+1/2) hU hV using 1; ring
  rw [heW] at hΩdiff
  have hΩdiff' : |Ω p-lapse c p| ≤ CB*r p*|p.2| *x^(2*c^2+1/2) := by
    have hCoeff : 4*L*C ≤ CB := by
      change 4*L*C ≤ L+4*L*C
      exact le_add_of_nonneg_left hL
    have hWeight : 0 ≤ r p*|p.2| *x^(2*c^2+1/2) := by positivity
    have hm := mul_le_mul_of_nonneg_right hCoeff hWeight
    calc
      _ ≤ (4*L*C)*(r p*|p.2| *x^(2*c^2+1/2)) := by simpa only [mul_assoc] using hΩdiff
      _ ≤ CB*(r p*|p.2| *x^(2*c^2+1/2)) := hm
      _ = _ := by simp only [mul_assoc]
  have hΩG : |lapse c p| ≤ x^(c^2) := by
    rw [abs_of_pos (hG.2.2.2.2.2.1 p hpD)]
    exact (GarfEight.garfEight_lapseSize c (hD0 hpD)).2.2.1
  have hLerr := (B15 p hpD).2.2.2
  change |partialV D (logLapseError Ω c) p| ≤ L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) at hLerr
  have heLW : |p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2) = x^(c^2+1/2) := by
    have hVU : |p.2| ≤ |p.1| := by
      rw [abs_of_neg hv,abs_of_neg hpD.2.1]
      linarith only [hpD.2.2.1]
    have hw := (ribB15_weights (U := |p.1|) (V := |p.2|) (d := c^2+1/2) hV hVU).2.1
    have he : -c^2-1/2 = -(c^2+1/2) := by ring
    rw [he]
    exact hw
  rw [heLW] at hLerr
  have heL := partialV_sub (hs.2.1 p hpD) (hlog.differentiableOn (by norm_num) p hpD)
    (hlogG.differentiableOn (by norm_num) p hpD)
  change partialV D (logLapseError Ω c) p = _ at heL
  have hLerr' : |partialV D (fun q => Real.log (Ω q)) p-partialV D (fun q => Real.log (lapse c q)) p| ≤ CB*r p*x^(c^2+1/2) := by
    rw [← heL]
    have hLC : L ≤ CB := by
      change L ≤ L+4*L*C
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hL) hC0)
    have hw : 0 ≤ r p*x^(c^2+1/2) :=
      mul_nonneg hr0 (Real.rpow_nonneg (le_of_lt (div_pos hU hV)) _)
    have hm := mul_le_mul_of_nonneg_right hLC hw
    have hh : |partialV D (logLapseError Ω c) p| ≤ L*(r p*x^(c^2+1/2)) := by
      simpa only [mul_assoc] using hLerr
    simpa only [mul_assoc] using hh.trans hm
  exact ⟨hr0,hRU,hΩdiff',hΩG,hLerr'⟩

end CriticalCollapse.Ria279
