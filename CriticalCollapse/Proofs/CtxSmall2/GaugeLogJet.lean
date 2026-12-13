module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeLapse

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2

/-- Graph node CTX-PERS#step0,
one-dimensional logarithmic derivative bound for the inverse gauge
slope. The derivative is taken within the image interval. -/
theorem ctxPersStep0_logDerivative_bound {I : Set ℝ} {f : ℝ → ℝ}
    {L B : ℝ} (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 1 f I) (hL : 0 < L)
    (hpos : ∀ x ∈ I, L ≤ f x)
    (hder : ∀ x ∈ I, |derivWithin f I x| ≤ B)
    {x : ℝ} (hx : x ∈ I) :
    |derivWithin (fun y => Real.log (f y)) I x| ≤ B / L := by
  have hfx : 0 < f x := hL.trans_le (hpos x hx)
  rw [derivWithin.log (hf.differentiableOn (by norm_num) x hx) hfx.ne' (hI x hx),
    abs_div,abs_of_pos hfx]
  have hinv := inv_anti₀ hL (hpos x hx)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hder x hx)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul (hder x hx) hinv (inv_nonneg.mpr hfx.le)
    hB

/-- Graph node CTX-PERS#step0:
the local normalized inverse gauge's log slope has a first derivative
bounded solely by `K` and the P1 geometry bound, independently of the
restart vertex and triangle width. -/
theorem ctxPersStep0_inverseLogSlope_bound
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let J := f '' I
    let fi := Function.invFunOn f I
    ∀ y ∈ J,
      |derivWithin (fun z => Real.log (derivWithin fi J z)) J y| ≤
        |geometryBound K a (|Λ|)| * K ^ 4 / 2 := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let G := |geometryBound K a (|Λ|)|
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  have hdif := (C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ).1
  have hj := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  have hInv := ctxPersStep0_inverseGauge_jets ha hdev hb hcb hsub
  have hfiD : ContDiffOn ℝ 1 (derivWithin fi J) J :=
    hdif.contDiffOn_inv.derivWithin hdif.uniqueDiffOn' (by norm_num)
  have hlow : ∀ y ∈ J, 1/(2*K) ≤ derivWithin fi J y := by
    intro y hy
    have hx := hdif.mapsTo_inv hy
    have hfp := hdif.derivWithin_pos (by norm_num) hx
    have hupper := (hj.2.2.1 (fi y) hx).2.2
    have hanti := inv_anti₀ hfp hupper
    rw [← hdif.derivWithin_inv_eq (by norm_num) hy] at hanti
    simpa only [one_div] using hanti
  have hder : ∀ y ∈ J,
      |derivWithin (derivWithin fi J) J y| ≤ G*K^3/4 := by
    intro y hy
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
      using (hInv y hy).2
  intro y hy
  have hh := ctxPersStep0_logDerivative_bound hdif.uniqueDiffOn' hfiD
    (show 0 < 1/(2*K) by positivity) hlow hder hy
  have heq : (G*K^3/4)/(1/(2*K)) = G*K^4/2 := by
    field_simp
    ring
  simpa only [heq] using hh

end CriticalCollapse.CtxSmall2
