module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLowerKernel
public import CriticalCollapse.Proofs.RrChainA.AnomalyRadiusIntegral

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull NCData Rrx294

/-- Graph node RR-F1-H, H-low (RR-F1-DOWNSTREAM L19–20 L37–42): the actual background second radius
derivative has the sharp positive lower weight in the outer quarter.
The source solution and centre data are the only field premises. -/
theorem rrF1H_backgroundRadiusLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ b > 0, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn, |p.2| ≤ |p.1|/4 →
      b*|Λ| *|p.1|^(c^2+2)*|p.2|^(-c^2-1) ≤
        partialV (regionK (c^2) (curveCoeffEps c Λ 0) uIn)
          (partialV (regionK (c^2) (curveCoeffEps c Λ 0) uIn) r) p := by
  obtain ⟨C0,hC0,B,hB,U0,hU0,hU01,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UL,hUL,_hUL1,HL⟩ := rrF1H_backgroundLogLower hn hΛ
  obtain ⟨CI,hCI,UI,hUI,_hUI1,HI⟩ := rr63aU_inputs7 hn hΛ
  let U := min U0 (min UL UI)
  let b := B⁻¹/4096
  have hb : 0 < b := by dsimp only [b]; positivity
  have hU : 0 < U := lt_min hU0 (lt_min hUL hUI)
  refine ⟨b,hb,U,hU,(min_le_left _ _).trans hU01,?_⟩
  intro c uIn hc huIn hcut Ω r φ hs hd p hp hquarter
  let K := curveCoeffEps c Λ 0
  let D := regionK (c^2) K uIn
  let g := fun s => r (s,p.2)*partialV D Ω (s,p.2)+Ω (s,p.2)*partialV D r (s,p.2)
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hpar : (c^2,K) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have hcut0 : |uIn| ≤ U0 := hcut.trans (min_le_left _ _)
  have hcutL : |uIn| ≤ UL := hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcutI : |uIn| ≤ UI := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have H := HB c K uIn hpar huIn hcut0 Ω r φ hs hd
  have Hlog := HL c uIn hc huIn hcutL Ω r φ hs hd
  have hP1 := riaBc_threshold_p1 hΛ
    (show 3/4 ≤ c^2 by linarith only [(rrP_sourceParameterBounds hn hc).1])
    (rrP_sourceParameterBounds hn hc).2 hK huIn
    (hcutI.trans (HI c K uIn hpar huIn hcutI).1)
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := (regionK_subset_D0 hK hp).2
  have hUp : 0 < |p.1| := abs_pos.mpr hu.ne
  have hVp : 0 < |p.2| := abs_pos.mpr hv.ne
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hseg (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hΩv : ContDiffOn ℝ 1 (partialV D Ω) D := contDiffOn_partialV hs.2.2.1 hs.2.1
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hg : ContinuousOn g (Icc p.1 p.2) :=
    ((hs.2.2.2.1.continuousOn.mul hΩv.continuousOn).add
      (hs.2.2.1.continuousOn.mul hrv.continuousOn)).comp (by fun_prop) hseg
  have heq (q : ℝ × ℝ) (hq : q ∈ D) :
      partialV D Ω q = Ω q*partialV D (fun z => Real.log (Ω z)) q := by
    rw [GT03.partialV_log (hs.2.1 q hq)
      (hs.2.2.1.differentiableOn (by norm_num) q hq) (hs.2.2.2.2.2.1 q hq).ne']
    field_simp [(hs.2.2.2.2.2.1 q hq).ne']
    rfl
  have hpos (s : ℝ) (ht : s ∈ Icc p.1 p.2) : 0 ≤ g s := by
    have hq := hseg s ht
    have hl := Hlog (s,p.2) hq
    have hlog0 : 0 ≤ partialV D (fun z => Real.log (Ω z)) (s,p.2) :=
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hl
    have hr0 := (hd.1 _ hq).1
    have hO0 := (hs.2.2.2.2.2.1 _ hq).le
    have hdv : 0 ≤ partialV D r (s,p.2) := by
      have hh := ((H.2.2.1.1 _ hq).1).1
      linarith only [hh]
    dsimp only [g]
    rw [heq _ hq]
    positivity
  have hlo (s : ℝ) (ht : s ∈ Icc p.1 (p.1/2)) :
      (B⁻¹/1024)*|p.1| *(|p.1|/|p.2|)^(c^2)/|p.2| ≤ g s := by
    have hmv : p.1/2 ≤ p.2 := by
      rw [abs_of_neg hu,abs_of_neg hv] at hquarter
      linarith only [hquarter,hu]
    have hq := hseg s ⟨ht.1,ht.2.trans hmv⟩
    have hs0 : s < 0 := ht.2.trans_lt (by linarith only [hu])
    have hS : 0 < |s| := abs_pos.mpr hs0.ne
    have hSU : |p.1|/2 ≤ |s| := by
      rw [abs_of_neg hu,abs_of_neg hs0]
      linarith only [ht.2]
    have hUS : |s| ≤ |p.1| := by
      rw [abs_of_neg hu,abs_of_neg hs0]
      linarith only [ht.1]
    have hgap : |p.1|/4 ≤ p.2-s := by
      simp only [abs_of_neg hu,abs_of_neg hv] at hquarter ⊢
      linarith only [ht.2,hquarter]
    have hlog : 1/(32*|p.2|) ≤ partialV D (fun z => Real.log (Ω z)) (s,p.2) := by
      have hnum : (1/32 : ℝ) ≤ (p.2-s)/(8*|s|) := by
        apply (le_div_iff₀ (by positivity : 0 < 8*|s|)).2
        linarith only [hUS,hgap]
      have hh := div_le_div_of_nonneg_right hnum hVp.le
      have he1 : (1/32 : ℝ)/|p.2| = 1/(32*|p.2|) := by ring
      have he2 : ((p.2-s)/(8*|s|))/|p.2| = (1/8 : ℝ)*(p.2-s)/(|s| *|p.2|) := by ring
      rw [he1,he2] at hh
      exact hh.trans (Hlog (s,p.2) hq)
    have hrlo : |p.1|/16 ≤ r (s,p.2) := by
      have hh := ((H.2.2.1.1 _ hq).1).2.2.2.2.1
      linarith only [hh,hgap]
    have hΩlo : (B⁻¹/2)*(|p.1|/|p.2|)^(c^2) ≤ Ω (s,p.2) := by
      have hh := (H.1 _ hq).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hpw := rrF1H_halfPower hUp hVp (sq_nonneg c) (rrP_sourceParameterBounds hn hc).2.le hSU
      have hm := mul_le_mul_of_nonneg_left hpw (inv_nonneg.mpr hB.le)
      have hew : B⁻¹*((|p.1|/|p.2|)^(c^2)/2) = (B⁻¹/2)*(|p.1|/|p.2|)^(c^2) := by ring
      rw [hew] at hm
      exact hm.trans hh
    have hΩ0 := (hs.2.2.2.2.2.1 _ hq).le
    have hr0 := (hd.1 _ hq).1
    have hlog0 : 0 ≤ partialV D (fun z => Real.log (Ω z)) (s,p.2) := (by positivity : 0 ≤ 1/(32*|p.2|)).trans hlog
    have hdv : 0 ≤ partialV D r (s,p.2) := by
      have hh := ((H.2.2.1.1 _ hq).1).1
      linarith only [hh]
    have hm1 := mul_le_mul hrlo hΩlo (by positivity : 0 ≤ (B⁻¹/2)*(|p.1|/|p.2|)^(c^2)) hr0
    have hm2 := mul_le_mul hm1 hlog (by positivity : 0 ≤ 1/(32*|p.2|)) (mul_nonneg hr0 hΩ0)
    dsimp only [g]
    rw [heq _ hq]
    have hh0 := mul_nonneg hΩ0 hdv
    convert hm2.trans (le_add_of_nonneg_right hh0) using 1 <;> ring
  have hI := rrF1H_incomingIntegralLower hu hv hquarter hg hpos hlo
  have hrad := rrF1H_radiusSecondIntegral hΛ hK huIn hP1 hs hd hp
  change partialV D (partialV D r) p = (|Λ|/2)*∫ s in p.1..p.2, g s at hrad
  have hh := mul_le_mul_of_nonneg_left hI (show 0 ≤ |Λ|/2 by positivity)
  rw [← hrad] at hh
  have hew : (|p.1|/|p.2|)^(c^2) = |p.1|^(c^2)*|p.2|^(-c^2) := by
    rw [Real.div_rpow hUp.le hVp.le,Real.rpow_neg hVp.le]
    ring
  have hpow : |p.1| *(|p.1|/|p.2|)^(c^2)/|p.2| *(|p.1|/2) =
      |p.1|^(c^2+2)*|p.2|^(-c^2-1)/2 := by
    rw [hew,Real.rpow_sub_one hVp.ne',Real.rpow_add hUp]
    norm_num
    rw [← sq_abs p.1]
    ring
  change b*|Λ| *|p.1|^(c^2+2)*|p.2|^(-c^2-1) ≤ partialV D (partialV D r) p
  have hex : (|Λ|/2)*((B⁻¹/1024)*|p.1| *(|p.1|/|p.2|)^(c^2)/|p.2| *(|p.1|/2)) =
      b*|Λ| *|p.1|^(c^2+2)*|p.2|^(-c^2-1) := by
    dsimp only [b]
    calc
      _ = (|Λ|/2)*(B⁻¹/1024)*(|p.1| *(|p.1|/|p.2|)^(c^2)/|p.2| *(|p.1|/2)) := by ring
      _ = _ := by rw [hpow]; ring
  exact hex.symm.trans_le hh

/-- Graph node RR-F1-H, H-low (RR-F1-DOWNSTREAM L19–20): the exact
signed first anomaly has the strictly positive source lower weight. The
background second-radius lower estimate and outgoing derivative interval
are both derived from the actual source solution, without jet premises. -/
theorem rrF1H_lowerBound {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ b > 0, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      0 < eps → eps ≤ 1 → ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn, |p.2| ≤ |p.1|/4 →
      let D := regionK (c^2) (curveCoeffEps c Λ 0) uIn
      0 < b*eps*|Λ| *|p.1|^(c^2+2)*|p.2|^(-c^2-1) ∧
      b*eps*|Λ| *|p.1|^(c^2+2)*|p.2|^(-c^2-1) ≤
        eps*(2-eps)*(partialV D (partialV D r) p/partialV D r p) := by
  obtain ⟨b,hb,UL,hUL,hUL1,HL⟩ := rrF1H_backgroundRadiusLower hn hΛ
  obtain ⟨C0,hC0,B,hB,U0,hU0,_hU01,HB⟩ := rr63aU_estimates7 hn hΛ
  refine ⟨b,hb,min UL U0,lt_min hUL hU0,(min_le_left _ _).trans hUL1,?_⟩
  intro c uIn eps hc huIn hcut he0 he1 Ω r φ hs hd p hp hquarter D
  have hrad := HL c uIn hc huIn (hcut.trans (min_le_left _ _)) Ω r φ hs hd p hp hquarter
  have hpar : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have H := HB c (curveCoeffEps c Λ 0) uIn hpar huIn
    (hcut.trans (min_le_right _ _)) Ω r φ hs hd
  have hgeo := (H.2.2.1.1 p hp).1
  have hrv : 0 < partialV D r p := by linarith only [hgeo.1]
  have hrv1 : partialV D r p ≤ 1 := by linarith only [hgeo.2.1]
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr
    ((regionK_subset_D0 (rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ) hp).2.ne)
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hweight : 0 < b*|Λ| *|p.1|^(c^2+2)*|p.2|^(-c^2-1) := by positivity
  have hr20 : 0 ≤ partialV D (partialV D r) p := hweight.le.trans hrad
  have hquot : partialV D (partialV D r) p ≤ partialV D (partialV D r) p/partialV D r p := by
    apply (le_div_iff₀ hrv).2
    exact mul_le_of_le_one_right hr20 hrv1
  have hcoeff : eps ≤ eps*(2-eps) := by
    have hh := mul_nonneg he0.le (show 0 ≤ 1-eps by linarith only [he1])
    nlinarith only [hh]
  have hh := mul_le_mul hcoeff (hrad.trans hquot) hweight.le
    (mul_nonneg he0.le (by linarith only [he1]))
  constructor
  · have hz := mul_pos he0 hweight
    nlinarith only [hz]
  · convert hh using 1; ring

end CriticalCollapse.RrChainA
