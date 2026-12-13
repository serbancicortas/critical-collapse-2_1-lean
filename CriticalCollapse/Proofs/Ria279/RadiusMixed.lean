module

public import CriticalCollapse.Proofs.Rij276.RadiusFirst

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory Ri211 Riabc272 GarfExact DoubleNull CentreExt LocRi191 Rij276

/-- Graph node P:main-proposition-region-i#c1-lapse-and-r-estimates
(arXiv v1 L.1207–1209): differentiating the actual radius wave equation gives
both mixed third derivatives with the source weights. All coefficients
are fixed by c,K,|Lambda|, and the identities include Gamma. -/
theorem regionI_mixedRadius {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      |partialU (regionK (c^2) K uIn)
        (partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r)) p| ≤
        (3/2)*|Λ| *(2+lapseVConstant Λ (c^2) K)*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialU (regionK (c^2) K uIn)
        (partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r)) p| ≤
        (3/2)*|Λ| *(2+lapseUConstant Λ (c^2) K)*(|p.1|/|p.2|)^(c^2) := by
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
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hcl (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hq
    exact (closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle hab hqT)
  have hder := radiusWave_derivatives hs hcl
  have he : EqOn (partialU D (partialV D r)) (fun q => (Λ/2)*Ω q*r q) D := by
    intro q hq
    linear_combination (hs.2.2.2.2.2.2 q hq).2.1/2
  intro p hp
  have duΩ := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dur := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have hUUV : partialU D (partialU D (partialV D r)) p =
      (Λ/2)*(r p*partialU D Ω p+Ω p*partialU D r p) := by
    rw [partialU_congr he hp,partialU_mul (hs.2.1 p hp) (duΩ.const_mul (Λ/2)) dur,
      GT03.partialU_const_mul (Λ/2) (hs.2.1 p hp) duΩ]
    ring
  constructor
  · rw [(hder p hp).1,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := mul_le_mul_of_nonneg_left (abs_add_le (r p*partialV D Ω p) (Ω p*partialV D r p))
      (show 0 ≤ |Λ|/2 by positivity)
    have hm := mul_le_mul_of_nonneg_left (hpoint p hp).1 (show 0 ≤ |Λ|/2 by positivity)
    dsimp only [Lv] at hm
    nlinarith only [hh,hm]
  · rw [hUUV,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := mul_le_mul_of_nonneg_left (abs_add_le (r p*partialU D Ω p) (Ω p*partialU D r p))
      (show 0 ≤ |Λ|/2 by positivity)
    have hm := mul_le_mul_of_nonneg_left (hpoint p hp).2 (show 0 ≤ |Λ|/2 by positivity)
    dsimp only [Lu] at hm
    nlinarith only [hh,hm]

end CriticalCollapse.Ria279
