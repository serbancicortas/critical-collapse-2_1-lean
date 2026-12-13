module

public import CriticalCollapse.Proofs.Ria279.FifthFirst
public import CriticalCollapse.Proofs.Ria279.FifthZIntegral

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, Step 2.4f (C2PHI-I L267–270): integrate the
actual outgoing weighted mixed derivative against Z, retaining |v| in
the second incoming weighted-derivative estimate. Only source inputs and
explicit scalar two-jet predecessor clauses are consumed. -/
theorem c2phiE_weightedU_second_of_inputs {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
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
    ∀ p ∈ G, p.1 < p.2 →
      |partialU G (weightedScalar r φ c) p| ≤
        4*CG*r p*Real.sqrt (r p)*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2| := by
  intro CG
  let f := fun q => φ q-phi c q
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

  have hBU (t : ℝ) (ht : t ∈ Ioo p.1 p.2) :
      |partialV G (partialU G W) (p.1,t)| ≤
        (CG*R*Real.sqrt R)*(|p.1|^(c^2-1/2)*|t|^(-c^2-1/2)) := by
    have hqT : (p.1,t) ∈ centreTriangle p.1 p.2 := ⟨le_rfl,ht.1.le,ht.2.le⟩
    have hqG := hT hqT
    have hcomm := partialUV_comm_withinAt hs.2.1 hqG
      (((hr2 _ hqG).sqrt (hrpos _ hqG ht.1).ne').mul (hf2 _ hqG))
      ((closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle hlt hqT))
    change partialU G (partialV G W) (p.1,t) = partialV G (partialU G W) (p.1,t) at hcomm
    rw [← hcomm]
    have hh := hwb (p.1,t) hqG ht.1
    apply hh.trans
    gcongr
    · exact hmon.2.1 _ hqT
    · exact hmon.2.1 _ hqT
  have hdU (t : ℝ) (ht : t ∈ Ioo p.1 p.2) : DifferentiableWithinAt ℝ (partialU G W) G (p.1,t) :=
    (sqrtProduct_partials_differentiable hs.2.1 hr2 hf2 (hsegV t ⟨ht.1.le,ht.2.le⟩)
      (hrpos _ (hsegV t ⟨ht.1.le,ht.2.le⟩) ht.1)).1
  have hk := c2phiE_Z_integral hlt.le (hD0 hpG).2 hc
  have hub := outgoing_null_majorant hlt.le hcu hsegV hdU hBU (hk.1.const_mul (CG*R*Real.sqrt R))
  rw [hzu,sub_zero,intervalIntegral.integral_const_mul] at hub
  have hm := mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ CG*R*Real.sqrt R by positivity)
  change |partialU G W p| ≤ _ at hub
  nlinarith only [hub,hm]

end CriticalCollapse.Ria279
