module

public import CriticalCollapse.Proofs.CtxSmall2.Absorption
public import CriticalCollapse.Proofs.CextO2.InverseJets

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2

/-- Graph node CTX-PERS#step0, local
normalization ingredient: the inverse of every centre-normalizing gauge
has first and second within-interval derivatives bounded solely by the
source lower-order constants. This holds uniformly in the restart vertex. -/
theorem ctxPersStep0_inverseGauge_jets
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let I := Icc c b
    let J := f '' I
    let fi := Function.invFunOn f I
    ∀ y ∈ J, |derivWithin fi J y| ≤ K / 2 ∧
      |iteratedDerivWithin 2 fi J y| ≤
        |geometryBound K a (|Λ|)| * K ^ 3 / 4 := by
  dsimp only
  let Q := centreTriangle c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let I := Icc c b
  let J := f '' I
  let fi := Function.invFunOn f I
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  have hDiff : IsIncrDiffeoOn 3 f fi I J :=
    (C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ).1
  have hg := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  have hfirst : ∀ x ∈ I, 2/K ≤ derivWithin f I x :=
    fun x hx => (hg.2.2.1 x hx).2.1
  have hsecond : ∀ x ∈ I,
      |iteratedDerivWithin 2 f I x| ≤ 2*|geometryBound K a (|Λ|)| := by
    intro x hx
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
      using (hg.2.2.2 x hx).2
  exact inverseGauge_jets hDiff hK (abs_nonneg _) hfirst hsecond

/-- Graph node CTX-PERS#step0: the
pointwise barred radius ratio is at least `K⁻²` away from the centre.
The barred coordinate separation is the difference of the source
normalizing gauge values. -/
theorem ctxPersStep0_normalizedRadius_lower
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let f := C3Gauge.loc4GaugeMap Q r c
    ∀ p ∈ Q, p.1 < p.2 →
      1 / K ^ 2 ≤ 2 * r p / (f p.2 - f p.1) := by
  dsimp only
  let Q := centreTriangle c b
  let f := C3Gauge.loc4GaugeMap Q r c
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  have hDiff := (C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ).1
  intro p hp hlt
  have hu : p.1 ∈ Icc c b := ⟨hp.1,hp.2.1.trans hp.2.2⟩
  have hv : p.2 ∈ Icc c b := ⟨hp.1.trans hp.2.1,hp.2.2⟩
  have hgap : 0 < f p.2 - f p.1 := sub_pos.mpr
    (hDiff.strictMonoOn hu hv hlt)
  have hr := ctxPersStep0_localGauge_radius hdev hb hcb hsub p hp
  have hk2 : 0 < K ^ 2 := sq_pos_of_pos hK
  have hleft : (f p.2 - f p.1) / K ^ 2 ≤ 2 * r p :=
    (div_le_iff₀ hk2).mpr (by nlinarith [hr])
  apply (le_div_iff₀ hgap).mpr
  simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using hleft

end CriticalCollapse.CtxSmall2
