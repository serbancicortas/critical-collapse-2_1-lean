module

public import CriticalCollapse.Proofs.Riasm275.MetricLapseExpansion

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (RI-GAPS-A L135-L136):
all eight ordered third radius partials at the centre are fixed by the
source equations. Mixed derivatives commute within the solution domain. -/
theorem radius_third_full_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    ∀ i j k : Fin 3, coordinatePartial D i (coordinatePartial D j (coordinatePartial D k r))
      (t,t) = -2*Λ * coordinatePartial D i radialCoordinate (t,t) *
        coordinatePartial D j radialCoordinate (t,t) * coordinatePartial D k radialCoordinate (t,t) := by
  let D := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  obtain ⟨_,hUUU,hUUV,hUVV,hVVV⟩ := radius_third_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  obtain ⟨hVUV,hUVU,hVVU,hVUU⟩ := LocexRi184.third_commutations hs.2.1 hs.2.2.2.1 hp
    (region_subset_closure_interior (sq_nonneg c) hK huIn hP1 hp)
  dsimp only
  intro i j k
  rw [coordinatePartial_radial (hs.2.1 _ hp),coordinatePartial_radial (hs.2.1 _ hp),
    coordinatePartial_radial (hs.2.1 _ hp)]
  have hu0 (S : Set (ℝ × ℝ)) : partialU S (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext q
    simp [partialU]
  have hv0 (S : Set (ℝ × ℝ)) : partialV S (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext q
    simp [partialV]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [coordinatePartial,hUUU,hUUV,hUVV,hVVV,hVUV,hUVU,hVVU,hVUU,hu0,hv0] <;> ring


/-- Graph node RIA-SG, regular-chart bridge (RI-GAPS-A L135-L136):
ordered scalar partials are evaluations of the actual third source
Fréchet derivative, with its two derivative slots and field slot explicit. -/
theorem third_derivative_evaluation {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (e d v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => fderivWithin ℝ (fun z => fderivWithin ℝ f D z v) D q d) D p e =
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D p e d v := by
  have hdf := hf.fderivWithin hD (m := 2) (by norm_num)
  have hddf := hdf.fderivWithin hD (m := 1) (by norm_num)
  have heq : EqOn (fun q => fderivWithin ℝ (fun z => fderivWithin ℝ f D z v) D q d)
      (fun q => fderivWithin ℝ (fderivWithin ℝ f D) D q d v) D := by
    intro q hq
    dsimp only
    rw [fderivWithin_clm_apply (hD q hq) (hdf.differentiableOn (by norm_num) q hq)
      (differentiableWithinAt_const (c := v))]
    simp
  rw [fderivWithin_congr heq (heq hp)]
  rw [fderivWithin_clm_apply (hD p hp)
    ((hddf.clm_apply contDiffOn_const).differentiableOn one_ne_zero p hp)
    (differentiableWithinAt_const (c := v))]
  rw [fderivWithin_clm_apply (hD p hp) (hddf.differentiableOn one_ne_zero p hp)
    (differentiableWithinAt_const (c := d))]
  simp

/-- Graph node RIA-SG, regular-chart bridge (RI-GAPS-A L135-L136):
the full third radius differential is the radial cubic tensor, rather
than just its repeated radial evaluation. -/
theorem radius_third_tensor_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ r D) D) D (t,t) =
      (-2*Λ) • radialCovector.smulRight (radialCovector.smulRight radialCovector) := by
  let D := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hfull := radius_third_full_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hb (e d v : ℝ × ℝ) (i j k : Fin 3)
      (he : e = if i = 0 then (1,0) else (0,1))
      (hd : d = if j = 0 then (1,0) else (0,1))
      (hv : v = if k = 0 then (1,0) else (0,1))
      (hi : i ≠ 2) (hj : j ≠ 2) (hk : k ≠ 2) :
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ r D) D) D (t,t) e d v =
        (-2*Λ)*radialCovector e*radialCovector d*radialCovector v := by
    rw [← third_derivative_evaluation hs.2.1 hs.2.2.2.1 hp e d v]
    subst e d v
    have H := hfull i j k
    rw [coordinatePartial_radial (hs.2.1 _ hp),coordinatePartial_radial (hs.2.1 _ hp),
      coordinatePartial_radial (hs.2.1 _ hp)] at H
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | contradiction
      | (simp only [coordinatePartial, Fin.reduceFinMk, ↓reduceIte] at H
         try unfold partialU at H
         try unfold partialV at H
         convert H using 1 <;> simp [radialCovector] <;> ring)
  apply ContinuousLinearMap.ext
  rintro ⟨e₁,e₂⟩
  apply ContinuousLinearMap.ext
  rintro ⟨d₁,d₂⟩
  apply ContinuousLinearMap.ext
  rintro ⟨v₁,v₂⟩
  have he : ((e₁,e₂) : ℝ × ℝ) = e₁ • (1,0)+e₂ • (0,1) := by simp
  have hd : ((d₁,d₂) : ℝ × ℝ) = d₁ • (1,0)+d₂ • (0,1) := by simp
  have hv : ((v₁,v₂) : ℝ × ℝ) = v₁ • (1,0)+v₂ • (0,1) := by simp
  have h000 := hb (1,0) (1,0) (1,0) 0 0 0 rfl rfl rfl (by decide) (by decide) (by decide)
  have h001 := hb (1,0) (1,0) (0,1) 0 0 1 rfl rfl rfl (by decide) (by decide) (by decide)
  have h010 := hb (1,0) (0,1) (1,0) 0 1 0 rfl rfl rfl (by decide) (by decide) (by decide)
  have h011 := hb (1,0) (0,1) (0,1) 0 1 1 rfl rfl rfl (by decide) (by decide) (by decide)
  have h100 := hb (0,1) (1,0) (1,0) 1 0 0 rfl rfl rfl (by decide) (by decide) (by decide)
  have h101 := hb (0,1) (1,0) (0,1) 1 0 1 rfl rfl rfl (by decide) (by decide) (by decide)
  have h110 := hb (0,1) (0,1) (1,0) 1 1 0 rfl rfl rfl (by decide) (by decide) (by decide)
  have h111 := hb (0,1) (0,1) (0,1) 1 1 1 rfl rfl rfl (by decide) (by decide) (by decide)
  rw [he,hd,hv]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,ContinuousLinearMap.smulRight_apply]
  rw [h000,h001,h010,h011,h100,h101,h110,h111]
  ring

end CriticalCollapse.Riasm275.MetricBridge
