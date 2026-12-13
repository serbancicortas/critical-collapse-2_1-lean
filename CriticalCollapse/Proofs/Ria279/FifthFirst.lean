module

public import CriticalCollapse.Proofs.Ria279.FifthWeighted
public import CriticalCollapse.Proofs.Ria279.FifthSegments
public import CriticalCollapse.Proofs.Rij276.ScalarFirst

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, E3a (C2PHI-I L244–257): integrate the actual
weighted mixed derivative from its continuous zero centre endpoints.
Both scalar first derivatives retain r^2*Z. Source C3 regularity and
scalar two-jets are explicit predecessor inputs to this intermediate. -/
theorem c2phiE_first_of_inputs {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ G)
    (hjets : ∀ t, (t,t) ∈ G →
      partialU G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (partialU G (fun q => φ q-phi c q)) (t,t) = 0 ∧
      partialV G (partialV G (fun q => φ q-phi c q)) (t,t) = 0)
    (hΩ : ∀ p ∈ G, Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let f := fun q => φ q-phi c q
    ∀ p ∈ G, p.1 < p.2 →
      |partialV G (weightedScalar r φ c) p| ≤
        4*CG*(r p)^2*Real.sqrt (r p)*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU G (weightedScalar r φ c) p| ≤
        4*CG*(r p)^2*Real.sqrt (r p)*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU G f p| ≤ (4*CG+16*C)*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialV G f p| ≤ (4*CG+16*C)*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  intro CG f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hCG : 0 ≤ CG := by dsimp [CG]; positivity
  have hD0 : G ⊆ D0 := hregion.trans (regionK_subset_D0 hK)
  have hr2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hfb := c2phiE_cubicScalar_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets
  have hwb := c2phiE_weightedBound_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets hΩ
  have hru (q : ℝ × ℝ) (hqG : q ∈ G) : |partialU G r q| ≤ 3/4 := abs_le.mpr
    ⟨by linarith only [(hGeo q hqG).2.2.2.1],by linarith only [(hGeo q hqG).2.2.1]⟩
  have hrv (q : ℝ × ℝ) (hqG : q ∈ G) : |partialV G r q| ≤ 3/4 := abs_le.mpr
    ⟨by linarith only [(hGeo q hqG).1],(hGeo q hqG).2.1⟩
  have hrpos (q : ℝ × ℝ) (hqG : q ∈ G) (hlt : q.1 < q.2) : 0 < r q :=
    lt_of_le_of_ne (hdata.1 q hqG).1 (fun he => hlt.ne ((hdata.1 q hqG).2.mp he.symm))
  intro p hpG hlt
  let R := r p
  let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  have hR : 0 < R := hrpos p hpG hlt
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hT := hpast p hpG
  have hz := riaIe_source_centre hlt hs hdata hD0 hT
  have hmon := improveA3_radius_monotonicity hs hΛ.le hlt hT
    (fun q hqT => (hdata.1 q (hT hqT)).1)
    (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
  have hker (q : ℝ × ℝ) (hqT : q ∈ centreTriangle p.1 p.2) :=
    (c2phiE_kernel_mono (hD0 hpG).2 (show 1/2 ≤ c^2 by linarith only [hc]) hqT).2
  have hrad (q : ℝ × ℝ) (hqT : q ∈ centreTriangle p.1 p.2) : 0 ≤ r q := (hdata.1 q (hT hqT)).1
  have hlin : ∀ q ∈ centreTriangle p.1 p.2, |f q| ≤ (32*C*R^2*Z)*r q := by
    intro q hqT
    have hRq := hrad q hqT
    have hm := mul_le_mul (pow_le_pow_left₀ (hrad q hqT) (hmon.2.1 q hqT) 2)
      (hker q hqT) (by positivity) (sq_nonneg R)
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 32*C*r q by positivity)
    have hh := hfb q (hT hqT)
    dsimp only [f]
    nlinarith only [hh,hm']
  have hsegU (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ G := hT ⟨ht.1,ht.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G := hT ⟨le_rfl,ht.1,ht.2⟩
  obtain ⟨hcv,hcu,hzv,hzu⟩ := c2phiE_weightedSegments hs.2.1 hr2 hf2 hT
    (show 0 ≤ 32*C*R^2*Z by positivity) (by norm_num : (0:ℝ) ≤ 3/4)
    hrad hlin (fun q hqT => hru q (hT hqT)) (fun q hqT => hrv q (hT hqT))
    (hz p.1 ⟨le_rfl,hlt.le⟩).1 (hz p.2 ⟨hlt.le,le_rfl⟩).1 hlt.le
  let W := weightedScalar r φ c
  let Q := CG*R*Real.sqrt R*Z
  have hqB (q : ℝ × ℝ) (hqT : q ∈ centreTriangle p.1 p.2) (hqlt : q.1 < q.2) :
      |partialU G (partialV G W) q| ≤ Q := by
    have hh := hwb q (hT hqT) hqlt
    have hm : CG*r q*Real.sqrt (r q)*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)) ≤ Q := by
      dsimp only [Q]
      gcongr
      · exact hmon.2.1 q hqT
      · exact hmon.2.1 q hqT
      · exact hker q hqT
    exact hh.trans hm
  have hBV (s : ℝ) (ht : s ∈ Ioo p.1 p.2) : |partialU G (partialV G W) (s,p.2)| ≤ Q :=
    hqB _ ⟨ht.1.le,ht.2.le,le_rfl⟩ ht.2
  have hBU (t : ℝ) (ht : t ∈ Ioo p.1 p.2) : |partialV G (partialU G W) (p.1,t)| ≤ Q := by
    have hqT : (p.1,t) ∈ centreTriangle p.1 p.2 := ⟨le_rfl,ht.1.le,ht.2.le⟩
    have hqG := hT hqT
    have hcomm := partialUV_comm_withinAt hs.2.1 hqG
      (((hr2 _ hqG).sqrt (hrpos _ hqG ht.1).ne').mul (hf2 _ hqG))
      ((closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle hlt hqT))
    change partialU G (partialV G W) (p.1,t) = partialV G (partialU G W) (p.1,t) at hcomm
    rw [← hcomm]
    exact hqB _ hqT ht.1
  have hdV (s : ℝ) (ht : s ∈ Ioo p.1 p.2) : DifferentiableWithinAt ℝ (partialV G W) G (s,p.2) :=
    (sqrtProduct_partials_differentiable hs.2.1 hr2 hf2 (hsegU s ⟨ht.1.le,ht.2.le⟩)
      (hrpos _ (hsegU s ⟨ht.1.le,ht.2.le⟩) ht.2)).2
  have hdU (t : ℝ) (ht : t ∈ Ioo p.1 p.2) : DifferentiableWithinAt ℝ (partialU G W) G (p.1,t) :=
    (sqrtProduct_partials_differentiable hs.2.1 hr2 hf2 (hsegV t ⟨ht.1.le,ht.2.le⟩)
      (hrpos _ (hsegV t ⟨ht.1.le,ht.2.le⟩) ht.1)).1
  have hvb := incoming_null_majorant hlt.le hcv hsegU hdV hBV intervalIntegrable_const
  have hub := outgoing_null_majorant hlt.le hcu hsegV hdU hBU intervalIntegrable_const
  rw [hzv,sub_zero,intervalIntegral.integral_const] at hvb
  rw [hzu,sub_zero,intervalIntegral.integral_const] at hub
  simp only [smul_eq_mul] at hvb hub
  have hgap : p.2-p.1 ≤ 4*R := by linarith only [(hGeo p hpG).2.2.2.2.1]
  have hqb : (p.2-p.1)*Q ≤ 4*CG*R^2*Real.sqrt R*Z := by
    have hh := mul_le_mul_of_nonneg_right hgap (show 0 ≤ Q by dsimp [Q]; positivity)
    dsimp only [Q] at hh
    nlinarith only [hh]
  have hvfinal := hvb.trans hqb
  have hufinal := hub.trans hqb
  change |partialV G W p| ≤ _ at hvfinal
  change |partialU G W p| ≤ _ at hufinal
  have hzero : r p = 0 → f p = 0 := by intro he; exact ((hrpos p hpG hlt).ne' he).elim
  have hwU := sqrtProduct_partialU hs.2.1 (hr2.of_le (by norm_num)) (hf2.of_le (by norm_num)) hpG hzero
  have hwV := sqrtProduct_partialV hs.2.1 (hr2.of_le (by norm_num)) (hf2.of_le (by norm_num)) hpG hzero
  have hfbd : |f p| ≤ 2*(16*C)*R*(R^2*Z) := by nlinarith only [hfb p hpG]
  have hwub : |partialU G W p| ≤ Real.sqrt R*(4*CG*R^2*Z) := by nlinarith only [hufinal]
  have hwvb : |partialV G W p| ≤ Real.sqrt R*(4*CG*R^2*Z) := by nlinarith only [hvfinal]
  have hu := weighted_to_scalar_bound (Real.sqrt_pos.mpr hR) (Real.sq_sqrt hR.le)
    (show 0 ≤ 16*C by positivity) (show 0 ≤ R^2*Z by positivity) (hru p hpG) hfbd hwU hwub
  have hv := weighted_to_scalar_bound (Real.sqrt_pos.mpr hR) (Real.sq_sqrt hR.le)
    (show 0 ≤ 16*C by positivity) (show 0 ≤ R^2*Z by positivity) (hrv p hpG) hfbd hwV hwvb
  refine ⟨hvfinal,hufinal,?_,?_⟩
  · nlinarith only [hu]
  · nlinarith only [hv]

end CriticalCollapse.Ria279
