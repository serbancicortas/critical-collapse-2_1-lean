module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeQuotient

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b

/-- CTX-PERS#step0: the two normalized
null radius slopes retain a quantitative positive lower bound. -/
theorem ctxPersStep0_normalizedRadius_slopes_lower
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
    ∀ p ∈ Db, 1/(2*K^2) ≤ -partialU Db rb p ∧
      1/(2*K^2) ≤ partialV Db rb p := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif,_hfa,hfb,_hder,_hpos,htri,_hnew,_hRC,_hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  have hDb : UniqueDiffOn ℝ Db := by
    change Db = centreTriangle c (f b) at htri
    exact htri ▸ uniqueDiffOn_centreTriangle hfb
  have hbox : Q ⊆ I ×ˢ I := fun q hq =>
    ⟨⟨hq.1,hq.2.1.trans hq.2.2⟩,⟨hq.1.trans hq.2.1,hq.2.2⟩⟩
  have hcoord : ∀ p ∈ Db, p.1 ∈ J ∧ p.2 ∈ J := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨hdif.mapsTo (hbox hq).1,hdif.mapsTo (hbox hq).2⟩
  have hmap : MapsTo (fun p : ℝ × ℝ => (fi p.1,fi p.2)) Db Q := by
    rintro p ⟨q,hq,rfl⟩
    change (fi (f q.1),fi (f q.2)) ∈ Q
    have huinv : fi (f q.1) = q.1 := hdif.leftInvOn (hbox hq).1
    have hvinv : fi (f q.2) = q.2 := hdif.leftInvOn (hbox hq).2
    simpa only [huinv,hvinv] using hq
  have hfi : DifferentiableOn ℝ fi J :=
    hdif.contDiffOn_inv.differentiableOn (by norm_num)
  have hr : DifferentiableOn ℝ r Q :=
    hsQ.2.2.2.1.differentiableOn (by norm_num)
  have hrD : DifferentiableOn ℝ r D :=
    hs.2.2.2.1.differentiableOn (by norm_num)
  have hg := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  have hI : ∀ y ∈ J, 1/(2*K) ≤ derivWithin fi J y := by
    intro y hy
    have hx := hdif.mapsTo_inv hy
    have hfp := hdif.derivWithin_pos (by norm_num) hx
    have hhi := (hg.2.2.1 (fi y) hx).2.2
    rw [hdif.derivWithin_inv_eq (by norm_num) hy]
    simpa only [one_div] using (inv_anti₀ hfp hhi)
  intro p hp
  have hq : (fi p.1,fi p.2) ∈ Q := hmap hp
  have hsrcU : K⁻¹ ≤ -partialU Q r (fi p.1,fi p.2) := by
    rw [Model2.partialU_subset hQD hQ hq (hrD _ (hQD hq))]
    exact hb.radiusULower _ (hsub hq)
  have hsrcV : K⁻¹ ≤ partialV Q r (fi p.1,fi p.2) := by
    rw [Model2.partialV_subset hQD hQ hq (hrD _ (hQD hq))]
    exact hb.radiusVLower _ (hsub hq)
  have hcalc := partial_comp_reparam (hDb p hp)
    (fun q hq => (hcoord q hq).1) (fun q hq => (hcoord q hq).2)
    hmap (hfi p.1 (hcoord p hp).1).hasDerivWithinAt
    (hfi p.2 (hcoord p hp).2).hasDerivWithinAt (hr _ hq)
  have hIu := hI p.1 (hcoord p hp).1
  have hIv := hI p.2 (hcoord p hp).2
  have hprod : K⁻¹ * (1/(2*K)) = 1/(2*K^2) := by
    field_simp
  constructor
  · rw [hcalc.1]
    have hh := mul_le_mul hsrcU hIu (by positivity : 0 ≤ (1/(2*K)))
      (le_trans (by positivity : 0 ≤ K⁻¹) hsrcU)
    nlinarith [hh, hprod]
  · rw [hcalc.2]
    have hh := mul_le_mul hsrcV hIv (by positivity : 0 ≤ (1/(2*K)))
      (le_trans (by positivity : 0 ≤ K⁻¹) hsrcV)
    nlinarith [hh, hprod]

/-- The preceding two null bounds give the exact lower `ρ` slope
    in the barred `(ρ,t)` domain, including the centre. -/
theorem ctxPersStep0_normalizedRhoSlope_lower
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
    ∀ q ∈ rhoTDomain Db,
      K⁻¹ ^ 2 ≤ partialU (rhoTDomain Db) (pullbackRhoT rb) q := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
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
  have hDbR : DifferentiableOn ℝ rb Db :=
    hnew.2.2.2.1.differentiableOn (by norm_num)
  have hlo := ctxPersStep0_normalizedRadius_slopes_lower ha hdev hb hcb hsub
  intro q hq
  have hp : rhoTInv q ∈ Db := hq
  rw [partialU_pullbackRhoT (uniqueDiffOn_rhoTDomain hDb q hq)
    (hDbR _ hp)]
  have hh := hlo _ hp
  have hK : 0 < K := by
    have := ctxPersStep0_one_le_K hdev ha hb
    linarith
  have he : 2 * (1/(2*K^2)) = K⁻¹ ^ 2 := by
    field_simp
  nlinarith

end CriticalCollapse.CtxSmall2
