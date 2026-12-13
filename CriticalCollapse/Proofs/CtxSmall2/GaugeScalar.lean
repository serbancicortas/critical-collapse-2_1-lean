module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeInverse

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2

/-- Graph node CTX-PERS#step0: both
first scalar derivatives in each local centre-normalized gauge are
bounded by `K²/2`, uniformly in the restart triangle. Derivatives are
within the barred triangle, including its boundary. -/
theorem ctxPersStep0_normalizedScalar_first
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
    let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
    ∀ p ∈ Db, |partialU Db φb p| ≤ K ^ 2 / 2 ∧
      |partialV Db φb p| ≤ K ^ 2 / 2 := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 ≤ K := by linarith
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
  have hφ : DifferentiableOn ℝ φ Q :=
    hsQ.2.2.2.2.1.differentiableOn (by norm_num)
  have hφD : DifferentiableOn ℝ φ D :=
    hs.2.2.2.2.1.differentiableOn (by norm_num)
  have hInv := ctxPersStep0_inverseGauge_jets ha hdev hb hcb hsub
  intro p hp
  have hq : (fi p.1,fi p.2) ∈ Q := hmap hp
  have hsrc := hb.scalar _ (hsub hq)
  have hUQ : |partialU Q φ (fi p.1,fi p.2)| ≤ K := by
    rw [Model2.partialU_subset hQD hQ hq (hφD _ (hQD hq))]
    linarith [abs_nonneg (partialV D φ (fi p.1,fi p.2))]
  have hVQ : |partialV Q φ (fi p.1,fi p.2)| ≤ K := by
    rw [Model2.partialV_subset hQD hQ hq (hφD _ (hQD hq))]
    linarith [abs_nonneg (partialU D φ (fi p.1,fi p.2))]
  have hcalc := partial_comp_reparam (hDb p hp)
    (fun q hq => (hcoord q hq).1) (fun q hq => (hcoord q hq).2)
    hmap (hfi p.1 (hcoord p hp).1).hasDerivWithinAt
    (hfi p.2 (hcoord p hp).2).hasDerivWithinAt (hφ _ hq)
  have hIu := (hInv p.1 (hcoord p hp).1).1
  have hIv := (hInv p.2 (hcoord p hp).2).1
  constructor
  · rw [hcalc.1,abs_mul]
    exact (mul_le_mul hIu hUQ (abs_nonneg _) (by positivity)).trans (by nlinarith)
  · rw [hcalc.2,abs_mul]
    exact (mul_le_mul hIv hVQ (abs_nonneg _) (by positivity)).trans (by nlinarith)

/-- Graph node CTX-PERS#step0: both
first radius derivatives in each normalized gauge obey the same
uniform `K²/2` bound. -/
theorem ctxPersStep0_normalizedRadius_first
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
    ∀ p ∈ Db, |partialU Db rb p| ≤ K ^ 2 / 2 ∧
      |partialV Db rb p| ≤ K ^ 2 / 2 := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 ≤ K := by linarith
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
  have hInv := ctxPersStep0_inverseGauge_jets ha hdev hb hcb hsub
  intro p hp
  have hq : (fi p.1,fi p.2) ∈ Q := hmap hp
  have hsrc := ctxPersP1_radiusFirst_bounds hdev hb (hsub hq)
  have hUQ : |partialU Q r (fi p.1,fi p.2)| ≤ K := by
    rw [Model2.partialU_subset hQD hQ hq (hrD _ (hQD hq))]
    exact hsrc.1
  have hVQ : |partialV Q r (fi p.1,fi p.2)| ≤ K := by
    rw [Model2.partialV_subset hQD hQ hq (hrD _ (hQD hq))]
    exact hsrc.2
  have hcalc := partial_comp_reparam (hDb p hp)
    (fun q hq => (hcoord q hq).1) (fun q hq => (hcoord q hq).2)
    hmap (hfi p.1 (hcoord p hp).1).hasDerivWithinAt
    (hfi p.2 (hcoord p hp).2).hasDerivWithinAt (hr _ hq)
  have hIu := (hInv p.1 (hcoord p hp).1).1
  have hIv := (hInv p.2 (hcoord p hp).2).1
  constructor
  · rw [hcalc.1,abs_mul]
    exact (mul_le_mul hIu hUQ (abs_nonneg _) (by positivity)).trans (by nlinarith)
  · rw [hcalc.2,abs_mul]
    exact (mul_le_mul hIv hVQ (abs_nonneg _) (by positivity)).trans (by nlinarith)

end CriticalCollapse.CtxSmall2
