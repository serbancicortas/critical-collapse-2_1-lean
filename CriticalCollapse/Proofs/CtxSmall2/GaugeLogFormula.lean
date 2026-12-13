module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeLogLapseFirst

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2

/-- Graph node CTX-PERS#step0:
the actual barred log lapse equals the pullback of the model log lapse
plus the two log slopes of the inverse gauge, on the whole closed image
triangle. -/
theorem ctxPersStep0_normalizedLogLapse_formula
    {Λ R a c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let J := f '' I
    let fi := Function.invFunOn f I
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
    let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    ∀ p ∈ Db, Real.log (Ωb p) =
      Real.log (Ω (fi p.1,fi p.2)) +
      Real.log (derivWithin fi J p.1) + Real.log (derivWithin fi J p.2) := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
    (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  have hdif := (C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ).1
  have hbox : Q ⊆ I ×ˢ I := fun q hq =>
    ⟨⟨hq.1,hq.2.1.trans hq.2.2⟩,⟨hq.1.trans hq.2.1,hq.2.2⟩⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := hp
  have hu : q.1 ∈ I := (hbox hq).1
  have hv : q.2 ∈ I := (hbox hq).2
  have hfu : 0 < derivWithin f I q.1 := hdif.derivWithin_pos (by norm_num) hu
  have hfv : 0 < derivWithin f I q.2 := hdif.derivWithin_pos (by norm_num) hv
  have hΩ : 0 < Ω q := hs.2.2.2.2.2.1 q (hQD hq)
  have huinv : fi (f q.1) = q.1 := hdif.leftInvOn hu
  have hvinv : fi (f q.2) = q.2 := hdif.leftInvOn hv
  have hdu := hdif.derivWithin_inv_eq (by norm_num) (hdif.mapsTo hu)
  have hdv := hdif.derivWithin_inv_eq (by norm_num) (hdif.mapsTo hv)
  change Real.log (Ωb (f q.1,f q.2)) = _
  dsimp [Ωb]
  rw [huinv,hvinv]
  rw [Real.log_div hΩ.ne' (mul_ne_zero hfu.ne' hfv.ne'),
    Real.log_mul hfu.ne' hfv.ne']
  have hdu' : derivWithin fi J (f q.1) = (derivWithin f I q.1)⁻¹ := by
    change derivWithin fi J (f q.1) = (derivWithin f I (fi (f q.1)))⁻¹ at hdu
    rw [huinv] at hdu
    exact hdu
  have hdv' : derivWithin fi J (f q.2) = (derivWithin f I q.2)⁻¹ := by
    change derivWithin fi J (f q.2) = (derivWithin f I (fi (f q.2)))⁻¹ at hdv
    rw [hvinv] at hdv
    exact hdv
  rw [hdu',hdv',Real.log_inv,Real.log_inv]
  change Real.log (Ω q) -
    (Real.log (derivWithin f I q.1) + Real.log (derivWithin f I q.2)) =
    Real.log (Ω (fi (f q.1),fi (f q.2))) +
      -Real.log (derivWithin f I q.1) + -Real.log (derivWithin f I q.2)
  rw [huinv,hvinv]
  ring

end CriticalCollapse.CtxSmall2
