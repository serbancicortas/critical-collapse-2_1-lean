module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeRadiusLowerJets

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4

/-- Averaging a pointwise lower bound along the radial segments preserves it.
    This is the centre-inclusive part of CTX-PERS#step0. -/
theorem ctxPersStep0_avgI_lower {S : Set (ℝ × ℝ)}
    (hstar : RhoStar S) {g : ℝ × ℝ → ℝ} {L : ℝ}
    (hg : ContinuousOn g S) (hlo : ∀ p ∈ S, L ≤ g p) :
    ∀ p ∈ S, L ≤ avgI 0 g p := by
  intro p hp
  have hi : IntervalIntegrable (fun s : ℝ => g (scaleRho s p))
      MeasureTheory.volume 0 1 := by
    simpa only [pow_zero, one_mul] using intI hstar 0 hg hp
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    intervalIntegrable_const hi (fun s hs => hlo _ (hstar p hp s hs))
  simpa only [avgI, pow_zero, one_mul, intervalIntegral.integral_const,
    sub_zero, one_mul, one_smul] using hm

/-- The `(ρ,t)` image of a closed centre triangle contains every radial
    segment from a point to the centre axis. -/
theorem ctxPersStep0_rhoStar_centreTriangle (c b : ℝ) :
    RhoStar (rhoTDomain (centreTriangle c b)) := by
  intro p hp s hs
  rcases p with ⟨ρ,t⟩
  simp only [rhoTDomain, mem_preimage, rhoTInv, centreTriangle,
    mem_ofPred_eq, scaleRho] at hp ⊢
  rcases hp with ⟨hlo, hmid, hhi⟩
  rcases hs with ⟨hs0,hs1⟩
  have hρ : 0 ≤ ρ := by linarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs0) hρ,
      mul_nonneg (sub_nonneg.mpr hs1) hρ]
  constructor
  · nlinarith [mul_nonneg hs0 hρ]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hρ]

/-- The actual averaged radius in the local normalized gauge is bounded
    below on the full closed domain, including the centre. -/
theorem ctxPersStep0_normalizedAveragedRadius_lower
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f I
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
    let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
    let E := rhoTDomain Db
    ∀ q ∈ E, K⁻¹ ^ 2 ≤ avgI 0 (partialU E (pullbackRhoT rb)) q := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  let E := rhoTDomain Db
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨_hdif,_hfa,hfb,_hder,_hpos,htri,hnew,_hRC,_hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  have hDb : UniqueDiffOn ℝ Db := by
    change Db = centreTriangle c (f b) at htri
    exact htri ▸ uniqueDiffOn_centreTriangle hfb
  have hE : UniqueDiffOn ℝ E := by
    intro q hq
    exact uniqueDiffOn_rhoTDomain hDb q hq
  have hrho : ContDiffOn ℝ 2 (pullbackRhoT rb) E :=
    (contDiffOn_pullbackRhoT hnew.2.2.2.1).of_le (by norm_num)
  have hder : ContinuousOn (partialU E (pullbackRhoT rb)) E := by
    rw [partialU_eq_dirD]
    exact (contDiffOn_dirD (e := (1,0)) hE hrho).continuousOn
  have hstar : RhoStar E := by
    rw [show E = rhoTDomain (centreTriangle c (f b)) by rw [← htri]]
    exact ctxPersStep0_rhoStar_centreTriangle c (f b)
  exact ctxPersStep0_avgI_lower hstar hder
    (ctxPersStep0_normalizedRhoSlope_lower ha hdev hb hcb hsub)

/-- The zeroth-order quotient-radius bound in the actual normalized gauge. -/
theorem ctxPersStep0_normalizedQuotientRadius_value
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f I
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
    let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
    let E := rhoTDomain Db
    ∀ q ∈ E,
      |(avgI 0 (partialU E (pullbackRhoT rb)) q)⁻¹| ≤ K ^ 2 := by
  dsimp only
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  intro q hq
  have hlo := ctxPersStep0_normalizedAveragedRadius_lower ha hdev hb hcb hsub q hq
  have hKinv : 0 < K⁻¹ := inv_pos.mpr hK
  have hRpos : 0 < avgI 0
      (partialU (rhoTDomain ((fun p : ℝ × ℝ =>
        (C3Gauge.loc4GaugeMap (centreTriangle c b) r c p.1,
         C3Gauge.loc4GaugeMap (centreTriangle c b) r c p.2)) ''
        centreTriangle c b))
      (pullbackRhoT (fun p => r
        (Function.invFunOn (C3Gauge.loc4GaugeMap (centreTriangle c b) r c)
          (Icc c b) p.1,
         Function.invFunOn (C3Gauge.loc4GaugeMap (centreTriangle c b) r c)
          (Icc c b) p.2)))) q :=
    lt_of_lt_of_le (sq_pos_of_pos hKinv) hlo
  rw [abs_of_pos (inv_pos.mpr hRpos)]
  have hi := (one_div_le_one_div hRpos (by positivity : 0 < (K ^ 2)⁻¹)).mpr
    (by simpa only [inv_pow] using hlo)
  simpa only [one_div, inv_inv] using hi

end CriticalCollapse.CtxSmall2
