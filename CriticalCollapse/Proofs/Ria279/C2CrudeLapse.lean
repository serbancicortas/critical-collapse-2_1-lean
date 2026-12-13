module

public import CriticalCollapse.Proofs.Ria279.B15Source
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-L, E4(ii) (C2PHI-I L282–290): the crude
outgoing logarithmic and squared-lapse derivatives, under H, U and P1.
Only the independently proved E3-to-B15a integral is used. -/
theorem c2phiL_lapse_source {Λ c K C uIn : ℝ}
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
      |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/|p.2| ∧
      |partialV D Ω p| ≤ C*(1+L)*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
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
  intro p hpD
  have hv : p.2 < 0 := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hv,abs_of_neg hpD.2.1]; linarith only [hpD.2.2.1]
  have hgeo := (E p hpD).1
  have hr0 := (hdata.1 p hpD).1
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hgeo.2.2.2.2.2.1,hv,hpD.2.1]
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC
    (show 0 ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) by positivity)
  have hsmallp : |p.1|^2*(|p.1|/|p.2|)^(c^2) ≤ 1 := by nlinarith only [hmC,hsm]
  obtain ⟨hUZ,_,hZV,_⟩ := ribB15_weights (d := c^2) hV hVU
  have hweight : r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2))*|p.2| ≤ 1 := by
    rw [← hUZ]
    have h1 := mul_le_mul_of_nonneg_left hZV (show 0 ≤ r p*|p.1| by positivity)
    have h2 := mul_le_mul_of_nonneg_right hRU (show 0 ≤ |p.1| *(|p.1|/|p.2|)^(c^2) by positivity)
    nlinarith only [h1,h2,hsmallp]
  have herr := (H p hpD).2.2.2
  change |partialV D (logLapseError Ω c) p| ≤ L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) at herr
  have herrV : |partialV D (logLapseError Ω c) p| ≤ L/|p.2| := by
    apply (le_div_iff₀ hV).2
    have hh := mul_le_mul_of_nonneg_right herr hV.le
    have hm := mul_le_mul_of_nonneg_left hweight hL0
    nlinarith only [hh,hm]
  have egV := Model2.partialV_subset hD0 hs.2.1 hpD
    ((hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')).differentiableOn (by norm_num) p (hD0 hpD))
  have bgV : |partialV D (fun q => Real.log (lapse c q)) p| ≤ 1/|p.2| := by
    rw [egV]
    have hh := (GarfEight.garfEight_sourceBounds c (show |c| ≤ 1 from
      abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hpD)).2.2.2.2.2.2.1
    simpa only [Real.rpow_neg_one,one_div] using hh
  have ev := partialV_sub (hs.2.1 p hpD) (hlog.differentiableOn (by norm_num) p hpD)
    (hlogG.differentiableOn (by norm_num) p hpD)
  change partialV D (logLapseError Ω c) p = _ at ev
  have hell : |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/|p.2| := by
    have ee : partialV D (fun q => Real.log (Ω q)) p =
        partialV D (logLapseError Ω c) p+partialV D (fun q => Real.log (lapse c q)) p := by linarith only [ev]
    rw [ee]
    have hh := (abs_add_le _ _).trans (add_le_add herrV bgV)
    convert hh using 1; ring
  refine ⟨hell,?_⟩
  have hΩpos := hs.2.2.2.2.2.1 p hpD
  have lv := GT03.partialV_log (hs.2.1 p hpD)
    (hs.2.2.1.differentiableOn (by norm_num) p hpD) hΩpos.ne'
  have ed : partialV D Ω p = Ω p*partialV D (fun q => Real.log (Ω q)) p := by
    rw [lv,← mul_assoc,mul_inv_cancel₀ hΩpos.ne',one_mul]
  rw [ed,abs_mul,abs_of_pos hΩpos]
  have hh := mul_le_mul (hΩ p hpD) hell (abs_nonneg _)
    (show 0 ≤ C*(|p.1|/|p.2|)^(c^2) by positivity)
  apply hh.trans_eq
  have he : (|p.1|/|p.2|)^(c^2)/|p.2| = |p.1|^(c^2)*|p.2|^(-c^2-1) := by
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (|p.1|^(c^2)) (|p.2|^(c^2)),
      ← Real.rpow_neg hV.le,div_eq_mul_inv _ |p.2|,← Real.rpow_neg_one |p.2|,
      mul_assoc,← Real.rpow_add hV]
    congr 1
  calc
    _ = C*(1+L)*((|p.1|/|p.2|)^(c^2)/|p.2|) := by ring
    _ = _ := by rw [he]; ring

end CriticalCollapse.Ria279
