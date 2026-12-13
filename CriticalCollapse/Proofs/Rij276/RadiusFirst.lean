module

public import CriticalCollapse.Proofs.Rij276.CrudeLapse
public import CriticalCollapse.Proofs.Rij276.RadiusIntegrals

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact DoubleNull CentreExt LocRi191

/-- Graph node RR-63A-C1, null weight regularity (RR-63A-CLOSE L195):
the source ratio power is continuous on D0 at every real exponent. -/
theorem ratioPower_continuous (e : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => (|q.1|/|q.2|)^e) D0 :=
  (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn
    (fun _q hq => (abs_pos.mpr hq.2.ne).ne')).rpow_const
    (fun _q hq => Or.inl (div_pos (abs_pos.mpr (hq.1.trans_lt hq.2).ne) (abs_pos.mpr hq.2.ne)).ne')

/-- Graph node RR-63A-C1, C1 radius weights in clause 6.8
(RR-63A-CLOSE L250–257; arXiv v1 L.1207–1209): the actual second pure
radius derivatives obey the displayed source powers with explicit
parameter-only constants. Both source null-segment majorants have
already been proved in rr63aC1_radiusIntegrals. -/
theorem rr63aC1_radiusFirst {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      |partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r) p| ≤
        6*|Λ| *(2+lapseVConstant Λ (c^2) K)*r p*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialU (regionK (c^2) K uIn) (partialU (regionK (c^2) K uIn) r) p| ≤
        ((3/2)*|Λ| *(2+lapseUConstant Λ (c^2) K)/(1-c^2))*|p.1| := by
  let D := regionK (c^2) K uIn
  let Lv := lapseVConstant Λ (c^2) K
  let Lu := lapseUConstant Λ (c^2) K
  have hD0 := regionK_subset_D0 (d := c^2) (uIn := uIn) hK
  obtain ⟨_,_,_,_,_,hLv,hLu⟩ := rr63aC1_constants_nonneg (Λ := Λ) hc hc1 hK
  have hgeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hcr := rr63aC1_crudeLapse hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hsource := rr63aC1_radiusIntegrals hΛ hc hc1 hK huIn hcut hs hcentre
  have hpoint (q : ℝ × ℝ) (hq : q ∈ D) :
      |r q*partialV D Ω q|+|Ω q*partialV D r q| ≤ 3*(2+Lv)*(|q.1|/|q.2|)^(c^2+1) ∧
      |r q*partialU D Ω q|+|Ω q*partialU D r q| ≤ 3*(2+Lu)*(|q.1|/|q.2|)^(c^2) := by
    obtain ⟨hr,hrU,hU1,hru,hrv,hΩ,_⟩ := hgeo q hq
    have hv := (hD0 hq).2
    have hU : 0 < |q.1| := abs_pos.mpr hq.2.1.ne
    have hV : 0 < |q.2| := abs_pos.mpr hv.ne
    have hX : 0 < |q.1|/|q.2| := div_pos hU hV
    have hXone : 1 ≤ |q.1|/|q.2| := (one_le_div hV).2 (by
      rw [abs_of_neg hq.2.1,abs_of_neg hv]; linarith only [hq.2.2.1])
    have hp : (|q.1|/|q.2|)^(c^2) ≤ (|q.1|/|q.2|)^(c^2+1) :=
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
    have hex : (|q.1|/|q.2|)^(c^2)*(|q.1|/|q.2|) = (|q.1|/|q.2|)^(c^2+1) := by
      rw [Real.rpow_add hX,Real.rpow_one]
    have hΩp := (hs.2.2.2.2.2.1 q hq).le
    have h2v : |Ω q*partialV D r q| ≤ 3*(|q.1|/|q.2|)^(c^2+1) := by
      rw [abs_mul,abs_of_nonneg hΩp]
      have hh := mul_le_mul hΩ hrv (abs_nonneg _) (by positivity : 0 ≤ 3*(|q.1|/|q.2|)^(c^2))
      have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤3)
      nlinarith only [hh,hm,Real.rpow_nonneg hX.le (c^2)]
    have h2u : |Ω q*partialU D r q| ≤ 3*(|q.1|/|q.2|)^(c^2) := by
      rw [abs_mul,abs_of_nonneg hΩp]
      have hh := mul_le_mul hΩ hru (abs_nonneg _) (by positivity : 0 ≤ 3*(|q.1|/|q.2|)^(c^2))
      nlinarith only [hh,Real.rpow_nonneg hX.le (c^2)]
    have h1v : |r q*partialV D Ω q| ≤ 3*(1+Lv)*(|q.1|/|q.2|)^(c^2+1) := by
      by_cases he : q.1 = q.2
      · rw [(hdata.1 q hq).2.2 he,zero_mul,abs_zero]
        positivity
      · have hd := (hcr q hq (lt_of_le_of_ne hq.2.2.1 he)).1
        rw [abs_mul,abs_of_nonneg hr]
        calc
          _ ≤ r q*(3*(1+Lv)*(|q.1|/|q.2|)^(c^2)/|q.2|) := mul_le_mul_of_nonneg_left hd hr
          _ = (3*(1+Lv)*(|q.1|/|q.2|)^(c^2))*(r q/|q.2|) := by ring
          _ ≤ (3*(1+Lv)*(|q.1|/|q.2|)^(c^2))*(|q.1|/|q.2|) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrU hV.le) (by positivity)
          _ = _ := by rw [mul_assoc,hex]
    have h1u : |r q*partialU D Ω q| ≤ 3*(1+Lu)*(|q.1|/|q.2|)^(c^2) := by
      by_cases he : q.1 = q.2
      · rw [(hdata.1 q hq).2.2 he,zero_mul,abs_zero]
        positivity
      · have hd := (hcr q hq (lt_of_le_of_ne hq.2.2.1 he)).2
        rw [abs_mul,abs_of_nonneg hr]
        have hm := mul_le_mul_of_nonneg_left ((div_le_one hU).2 hrU)
          (show 0 ≤ 3*(1+Lu)*(|q.1|/|q.2|)^(c^2) by positivity)
        calc
          _ ≤ r q*(3*(1+Lu)*(|q.1|/|q.2|)^(c^2)/|q.1|) := mul_le_mul_of_nonneg_left hd hr
          _ = (3*(1+Lu)*(|q.1|/|q.2|)^(c^2))*(r q/|q.1|) := by ring
          _ ≤ _ := by simpa only [mul_one] using hm
    constructor <;> nlinarith only [h1v,h2v,h1u,h2u]
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hΩv := (contDiffOn_partialV (n := 1) hs.2.2.1 hs.2.1).continuousOn
  have hΩu := (contDiffOn_partialU (n := 1) hs.2.2.1 hs.2.1).continuousOn
  have hrv := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hru := (contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn
  have hMv := (hr2.continuousOn.mul hΩv).abs.add (hs.2.2.1.continuousOn.mul hrv).abs
  have hMu := (hr2.continuousOn.mul hΩu).abs.add (hs.2.2.1.continuousOn.mul hru).abs
  intro p hp hlt
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hv := (hD0 hp).2
  have hsegU (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  have hcv := (ratioPower_continuous (c^2+1)).comp (by fun_prop) (fun s ht => hD0 (hsegU s ht))
  have hcu := (ratioPower_continuous (c^2)).comp (by fun_prop) (fun t ht => hD0 (hsegV t ht))
  have hIv := intervalIntegral.integral_mono_on hlt.le
    ((hMv.comp (by fun_prop) hsegU).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    ((hcv.const_mul (3*(2+Lv))).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    (fun s ht => (hpoint _ (hsegU s ht)).1)
  have hIu := intervalIntegral.integral_mono_on hlt.le
    ((hMu.comp (by fun_prop) hsegV).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    ((hcu.const_mul (3*(2+Lu))).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    (fun t ht => (hpoint _ (hsegV t ht)).2)
  simp only [Function.comp_def,Pi.add_def,Pi.mul_apply] at hIv hIu
  rw [intervalIntegral.integral_const_mul] at hIv hIu
  have hRv : (∫ s in p.1..p.2, (|s|/|p.2|)^(c^2+1)) ≤
      (p.2-p.1)*(|p.1|/|p.2|)^(c^2+1) := by
    have hpr (s : ℝ) (ht : s ∈ Icc p.1 p.2) :
        (|s|/|p.2|)^(c^2+1) ≤ (|p.1|/|p.2|)^(c^2+1) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity : 0 ≤ c^2+1)
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_neg (ht.2.trans_lt hv),abs_of_neg hp.2.1]
      linarith only [ht.1]
    have hm := intervalIntegral.integral_mono_on hlt.le
      (hcv.intervalIntegrable_of_Icc (μ := volume) hlt.le)
      (intervalIntegrable_const (c := (|p.1|/|p.2|)^(c^2+1))) hpr
    simpa only [Function.comp_def,intervalIntegral.integral_const,smul_eq_mul] using hm
  have hRu := improveA3_power_integral (d := c^2) hlt.le hv hc1
  have hgap : p.2-p.1 ≤ 4*r p := by
    linarith only [(riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp).2.2.2.2.1]
  obtain ⟨hsv,hsu⟩ := hsource p hp hlt
  have hmV := mul_le_mul_of_nonneg_left hIv (show 0 ≤ |Λ|/2 by positivity)
  have hmU := mul_le_mul_of_nonneg_left hIu (show 0 ≤ |Λ|/2 by positivity)
  have hRv' := mul_le_mul_of_nonneg_left hRv (show 0 ≤ (|Λ|/2)*(3*(2+Lv)) by positivity)
  have hRu' := mul_le_mul_of_nonneg_left hRu (show 0 ≤ (|Λ|/2)*(3*(2+Lu)) by positivity)
  have hgap' := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ (|Λ|/2)*(3*(2+Lv))*(|p.1|/|p.2|)^(c^2+1) by positivity)
  constructor
  · nlinarith only [hsv,hmV,hRv',hgap']
  · have hh := hsu.trans (hmU.trans (by convert hRu' using 1; ring))
    convert hh using 1; ring

end CriticalCollapse.Rij276
