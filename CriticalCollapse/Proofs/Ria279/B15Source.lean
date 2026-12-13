module

public import CriticalCollapse.Proofs.Ria279.C2Source
public import CriticalCollapse.Proofs.Ria279.B15Majorant
public import CriticalCollapse.Proofs.Ria279.B15Pointwise

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node RIB-B15, Steps 1–3 (RI-GAPS-B L126–149):
the actual lapse wave difference is dominated on every incoming
subinterval by the explicit source majorant, with a uniform radius weight.
This source root assumes only H, P1 and U, and discharges the E3 inputs. -/
theorem ribB15_bulk_source {Λ c K C uIn : ℝ}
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
    let M := ribB15Majorant (c^2) Λ C T T r
    ∀ p ∈ D,
      IntervalIntegrable (fun s => M (s,p.2)) volume p.1 p.2 ∧
      (∀ a b, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω c)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, M (s,p.2)) ∧
      (∫ s in p.1..p.2, M (s,p.2)) ≤
        L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialV D (logLapseError Ω c) p| ≤
        L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) := by
  intro CG A B T L D M
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have H := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  let f := fun q => φ q-phi c q
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hL : ContDiffOn ℝ 2 (logLapseError Ω c) D := hlog.sub hlogG
  have hMc : ContinuousOn M D := by
    unfold M ribB15Majorant
    have cp (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) D :=
      continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (abs_pos.mpr hq.2.1.ne).ne')
    have cv (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.2|^e) D :=
      continuous_snd.abs.continuousOn.rpow_const (fun q hq => Or.inl (abs_pos.mpr (hD0 hq).2.ne).ne')
    have cx : ContinuousOn (fun q : ℝ × ℝ => (|q.1|/|q.2|)^(c^2)) D :=
      (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn
        (fun q hqD => (abs_pos.mpr (hD0 hqD).2.ne).ne')).rpow_const
        (fun q hqD => Or.inl (div_pos (abs_pos.mpr hqD.2.1.ne)
          (abs_pos.mpr (hD0 hqD).2.ne)).ne')
    have cr := hs.2.2.2.1.continuousOn
    have c1 : ContinuousOn (fun q => T*r q*|q.1|^(c^2-1)*|q.2|^(-c^2)) D := by
      simpa only [Pi.mul_def] using ((cr.const_mul T).mul (cp (c^2-1))).mul (cv (-c^2))
    have c2 : ContinuousOn (fun q => T*(r q)^2*|q.1|^(c^2-3/2)*|q.2|^(-c^2-1/2)) D := by
      simpa only [Pi.mul_def,Pi.pow_apply] using (((cr.pow 2).const_mul T).mul (cp (c^2-3/2))).mul (cv (-c^2-1/2))
    have cz := (cp (c^2-1/2)).mul (cv (-c^2-1/2))
    have c3 : ContinuousOn (fun q => T*T*(r q)^3*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2))^2*|q.2|) D := by
      simpa only [Pi.mul_def,Pi.pow_apply] using
        (((cr.pow 3).const_mul (T*T)).mul (cz.pow 2)).mul continuous_snd.abs.continuousOn
    simpa only [Pi.add_def,Pi.mul_def] using ((c1.add c2).add c3).add (cx.const_mul ((|Λ|/2)*C))
  have hQ (q : ℝ × ℝ) (hqD : q ∈ D) :
      |partialU D (partialV D (logLapseError Ω c)) q| ≤ M q := by
    have hg := riaEs_background_weights (show |c| ≤ 1 by
      exact abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hqD)
    have egU := Model2.partialU_subset hD0 hs.2.1 hqD
      (hG0.2.2.2.2.1.differentiableOn (by norm_num) q (hD0 hqD))
    have egV := Model2.partialV_subset hD0 hs.2.1 hqD
      (hG0.2.2.2.2.1.differentiableOn (by norm_num) q (hD0 hqD))
    have heU := partialU_sub (hs.2.1 q hqD)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) q hqD)
      (hG.2.2.2.2.1.differentiableOn (by norm_num) q hqD)
    have hb0 := (H q hqD).2.2.2.2.1
    have hb := hb0.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
    change |partialU D f q| ≤ T*(r q*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2))*|q.2|) at hb
    have hb' : |partialU D f q| ≤ T*r q*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2))*|q.2| := by convert hb using 1; ring
    have ha := (H q hqD).2.2.2.2.2.1
    have hw := rr63aC1_lapseWave (c := c) hs hD0 hqD
    have heQ : partialU D (partialV D (logLapseError Ω c)) q =
        -(partialU D (phi c) q*partialV D f q+
          partialU D f q*partialV D (phi c) q+partialV D f q*partialU D f q)+(Λ/2)*Ω q := by
      change partialU D f q = _ at heU
      change partialU D (partialV D (logLapseError Ω c)) q =
        -(partialU D φ q*partialV D f q+partialU D f q*partialV D (phi c) q)+(Λ/2)*Ω q at hw
      rw [hw]
      rw [show partialU D φ q = partialU D f q+partialU D (phi c) q by linarith only [heU]]
      ring
    have hgv : |partialV D (phi c) q| ≤ (|q.1| *|q.2|)^(-(1:ℝ)/2) := by
      rw [egV,← abs_mul]
      exact hg.2.1
    exact ribB15_pointwise (abs_pos.mpr hqD.2.1.ne) (abs_pos.mpr (hD0 hqD).2.ne)
      (hdata.1 q hqD).1 hC0 hT hT ha hb' (by simpa only [egU] using hg.1)
      hgv (hs.2.2.2.2.2.1 q hqD).le (hΩ q hqD) heQ
  have hzero (t : ℝ) (ht : (t,t) ∈ D) : partialV D (logLapseError Ω c) (t,t) = 0 := by
    obtain ⟨_,_,_,_,_,_,hg0,_,_,hgv⟩ := garfExact_centre c t ht.2.1
    have eV := Model2.partialV_subset hD0 hs.2.1 ht
      (hG0.2.2.1.differentiableOn (by norm_num) (t,t) (hD0 ht))
    rw [show partialV D (logLapseError Ω c) (t,t) = _ from
      partialV_sub (hs.2.1 _ ht) (hlog.differentiableOn (by norm_num) _ ht)
        (hlogG.differentiableOn (by norm_num) _ ht),
      GT03.partialV_log (hs.2.1 _ ht) (hs.2.2.1.differentiableOn (by norm_num) _ ht)
        (hs.2.2.2.2.2.1 _ ht).ne',
      GT03.partialV_log (hs.2.1 _ ht) (hG.2.2.1.differentiableOn (by norm_num) _ ht)
        (hG.2.2.2.2.2.1 _ ht).ne',
      (hΓ t ht).2.2.1,(hΓ t ht).2.2.2.1,eV,hg0,hgv]
    norm_num
  intro p hpD
  have htri := riaEs_region_triangle (sq_nonneg c) hK hpD
  have huv : p.1 ≤ p.2 := hpD.2.2.1
  have hv : p.2 < 0 := (hD0 hpD).2
  have hseg (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hiM := (hMc.comp (by fun_prop) hseg).intervalIntegrable_of_Icc (μ := volume) huv
  have hr0 := (hdata.1 p hpD).1
  have hbulk : (∫ s in p.1..p.2, M (s,p.2)) ≤
      L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) := by
    by_cases he : p.1 = p.2
    · rw [he,intervalIntegral.integral_same]
      dsimp only [L]; positivity
    have hlt := lt_of_le_of_ne huv he
    have hz := riaIe_source_centre hlt hs hdata hD0 htri
    have hmon := improveA3_radius_monotonicity hs hΛ.le hlt htri
      (fun q hqT => (hdata.1 q (htri hqT)).1)
      (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
    have hgeo := (H p hpD).1
    have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hgeo.2.2.2.2.2.1,hv,hpD.2.1]
    have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
    have hr2 : (r p)^2 ≤ |p.1|^2 := pow_le_pow_left₀ (hdata.1 p hpD).1 hRU 2
    have hm := mul_le_mul_of_nonneg_right hr2 (Real.rpow_nonneg (by positivity : 0 ≤ |p.1|/|p.2|) (c^2))
    have hmC := mul_le_mul_of_nonneg_right hC
      (show 0 ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) by positivity)
    have hsmp : (r p)^2*(|p.1|/|p.2|)^(c^2) ≤ 1 := by nlinarith only [hm,hmC,hsm]
    convert (ribB15_integral huv hv hc hC0 hT hT
      (hs.2.2.2.1.continuousOn.comp (by fun_prop) hseg)
      (fun s ht => ⟨(hdata.1 _ (hseg s ht)).1,hmon.2.1 _ ⟨ht.1,ht.2,le_rfl⟩⟩)
      (hdata.1 p hpD).1 hRU (by linarith only [hgeo.2.2.2.2.1]) hsmp).2 using 1
    dsimp only [M,L]
    ring
  have hfirst : |partialV D (logLapseError Ω c) p| ≤ ∫ s in p.1..p.2, M (s,p.2) := by
    have hh := incoming_null_majorant huv
      ((contDiffOn_partialV (n := 1) hL hs.2.1).continuousOn.comp (by fun_prop) hseg)
      hseg (fun s ht => differentiableWithinAt_partialV hL hs.2.1 (hseg s ⟨ht.1.le,ht.2.le⟩))
      (fun s ht => hQ _ (hseg s ⟨ht.1.le,ht.2.le⟩)) hiM
    rw [hzero p.2 (hseg p.2 ⟨huv,le_rfl⟩),sub_zero] at hh
    exact hh
  refine ⟨hiM,?_,hbulk,hfirst.trans hbulk⟩
  intro a b hua hab hbv
  have hsab (s : ℝ) (ht : s ∈ Icc a b) : (s,p.2) ∈ D :=
    hseg s ⟨hua.trans ht.1,ht.2.trans hbv⟩
  have hcQ : ContinuousOn (fun s => |partialU D (partialV D (logLapseError Ω c)) (s,p.2)|) (Icc a b) :=
    ((contDiffOn_partialU (n := 0) (contDiffOn_partialV (n := 1) hL hs.2.1) hs.2.1).continuousOn.abs).comp (by fun_prop) hsab
  have hiab := (hMc.comp (by fun_prop) hsab).intervalIntegrable_of_Icc (μ := volume) hab
  have hcomp := intervalIntegral.integral_mono_on hab (hcQ.intervalIntegrable_of_Icc (μ := volume) hab) hiab
    (fun s ht => hQ _ (hsab s ht))
  apply hcomp.trans
  exact intervalIntegral.integral_mono_interval hua hab hbv
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsI
      exact le_trans (abs_nonneg _) (hQ _ (hseg s ⟨hsI.1.le,hsI.2⟩))) hiM

end CriticalCollapse.Ria279
