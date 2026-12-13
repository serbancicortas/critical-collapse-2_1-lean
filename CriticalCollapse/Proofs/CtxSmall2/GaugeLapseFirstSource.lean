module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeLogFormula

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b

/-- Graph node CTX-PERS#step0:
both first null derivatives of the actual normalized log lapse are
bounded uniformly by the source lower-order constants on each closed
local centre triangle. -/
theorem ctxPersStep0_normalizedLogLapse_first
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
    let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    ∀ b₁ : Bool, ∀ p ∈ Db,
      |pd Db b₁ (fun q => Real.log (Ωb q)) p| ≤
        |geometryBound K a (|Λ|)| * (K/2+K^4) := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
    (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
  let G := |geometryBound K a (|Λ|)|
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
  have hfi : ContDiffOn ℝ 1 fi J := hdif.contDiffOn_inv.of_le (by norm_num)
  have hfiD : ContDiffOn ℝ 1 (derivWithin fi J) J :=
    hdif.contDiffOn_inv.derivWithin hdif.uniqueDiffOn' (by norm_num)
  have hell : ContDiffOn ℝ 1 (fun y => Real.log (derivWithin fi J y)) J :=
    hfiD.log (fun y hy => (hdif.symm.derivWithin_pos (by norm_num) hy).ne')
  have hωD : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hω : ContDiffOn ℝ 1 (fun q => Real.log (Ω q)) Q :=
    (hωD.mono hQD).of_le (by norm_num)
  have hInv := ctxPersStep0_inverseGauge_jets ha hdev hb hcb hsub
  have hInv1 : ∀ y ∈ J, |derivWithin fi J y| ≤ K/2 :=
    fun y hy => (hInv y hy).1
  have hell1 : ∀ y ∈ J,
      |derivWithin (fun z => Real.log (derivWithin fi J z)) J y| ≤ G*K^4/2 :=
    ctxPersStep0_inverseLogSlope_bound ha hdev hb hcb hsub
  have hω1 : ∀ b₁ : Bool, ∀ q ∈ Q,
      |pd Q b₁ (fun q => Real.log (Ω q)) q| ≤ G := by
    intro b₁ q hq
    have hh := ctxPersP1_geometry hdev hb (hsub hq)
    have hG : geometryBound K a (|Λ|) ≤ G := le_abs_self _
    cases b₁
    · change |partialV Q (fun q => Real.log (Ω q)) q| ≤ G
      rw [Model2.partialV_subset hQD hQ hq
        (hωD.differentiableOn (by norm_num) _ (hQD hq))]
      linarith [abs_nonneg (partialU D (fun q => Real.log (Ω q)) q),
        abs_nonneg (partialU D (partialU D r) q),
        abs_nonneg (partialU D (partialV D r) q),
        abs_nonneg (partialV D (partialU D r) q),
        abs_nonneg (partialV D (partialV D r) q)]
    · change |partialU Q (fun q => Real.log (Ω q)) q| ≤ G
      rw [Model2.partialU_subset hQD hQ hq
        (hωD.differentiableOn (by norm_num) _ (hQD hq))]
      linarith [abs_nonneg (partialV D (fun q => Real.log (Ω q)) q),
        abs_nonneg (partialU D (partialU D r) q),
        abs_nonneg (partialU D (partialV D r) q),
        abs_nonneg (partialV D (partialU D r) q),
        abs_nonneg (partialV D (partialV D r) q)]
  have heq : EqOn (fun q => Real.log (Ωb q))
      (fun q => Real.log (Ω (fi q.1,fi q.2)) +
        Real.log (derivWithin fi J q.1) + Real.log (derivWithin fi J q.2)) Db :=
    ctxPersStep0_normalizedLogLapse_formula hdev hcb hsub
  intro b₁ p hp
  have hh := ctxPersStep0_logLapseFirst_of_transport hDb hcoord hmap
    hfi hell hω heq hK (abs_nonneg _) (by positivity : 0 ≤ G*K^4/2)
    hInv1 hell1 hω1 b₁ hp
  convert hh using 1
  ring

end CriticalCollapse.CtxSmall2
