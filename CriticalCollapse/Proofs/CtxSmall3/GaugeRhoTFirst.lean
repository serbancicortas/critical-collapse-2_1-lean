module

public import CriticalCollapse.Proofs.CtxSmall3.GaugeAverageJets
public import CriticalCollapse.Proofs.CtxSmall2.GaugeLapseFirstSource

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4 CtxSmall2

/-- Graph node CTX-PERS#step0: the first scalar
and radius jets of the actual locally normalized solution, expressed in the
source `(ρ,t)` chart, are bounded on every closed centre triangle. -/
theorem ctxPersStep0_normalizedRhoTFirst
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
    let E := rhoTDomain Db
    let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
    let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
    (∀ j : Bool, ∀ q ∈ E, |pd E j (pullbackRhoT rb) q| ≤ K ^ 2) ∧
    (∀ j : Bool, ∀ q ∈ E, |pd E j (pullbackRhoT φb) q| ≤ K ^ 2) := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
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
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 ≤ K := by linarith
  constructor
  · have hh := ctxPersStep0_rhoT_first_bound hDb
      (hnew.2.2.2.1.differentiableOn (by norm_num))
      (B := K ^ 2 / 2) (by
        intro j p hp
        have hbnd := ctxPersStep0_normalizedRadius_first ha hdev hb hcb hsub p hp
        cases j <;> (dsimp [pd]; linarith [hbnd.1,hbnd.2]))
    intro j q hq
    convert hh j q hq using 1; ring
  · have hh := ctxPersStep0_rhoT_first_bound hDb
      (hnew.2.2.2.2.1.differentiableOn (by norm_num))
      (B := K ^ 2 / 2) (by
        intro j p hp
        have hbnd := ctxPersStep0_normalizedScalar_first ha hdev hb hcb hsub p hp
        cases j <;> (dsimp [pd]; linarith [hbnd.1,hbnd.2]))
    intro j q hq
    convert hh j q hq using 1; ring

/-- Graph node CTX-PERS#step0: the log-lapse
first derivatives in the source `(ρ,t)` chart are uniformly controlled by
the original `(K)` and P-1 bounds, on the closed triangle. -/
theorem ctxPersStep0_normalizedRhoTLogLapseFirst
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
    ∀ j : Bool, ∀ q ∈ rhoTDomain Db,
      |pd (rhoTDomain Db) j (pullbackRhoT (fun p => Real.log (Ωb p))) q| ≤
        2 * (|geometryBound K a (|Λ|)| * (K/2+K^4)) := by
  dsimp only
  let Q := centreTriangle c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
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
  apply ctxPersStep0_rhoT_first_bound hDb
    ((hnew.2.2.1.log (fun p hp => (hnew.2.2.2.2.2.1 p hp).ne')).differentiableOn
      (by norm_num))
  exact ctxPersStep0_normalizedLogLapse_first ha hdev hb hcb hsub

end CriticalCollapse.CtxSmall3
