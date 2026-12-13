module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeAveragedLower

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b

/-- CTX-PERS#step0: the second radial derivative of the actual
normalized radius, in the `(ρ,t)` coordinates of the source constant κ. -/
theorem ctxPersStep0_normalizedRhoSecond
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
      |partialU E (partialU E (pullbackRhoT rb)) q| ≤
        4 * (|geometryBound K a (|Λ|)| * K ^ 4) := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  let E := rhoTDomain Db
  let G := |geometryBound K a (|Λ|)| * K ^ 4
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
  have hrb : ContDiffOn ℝ 2 rb Db := hnew.2.2.2.1.of_le (by norm_num)
  have hh := ctxPersStep0_normalizedRadius_second ha hdev hb hcb hsub
  intro q hq
  have hp : rhoTInv q ∈ Db := hq
  have hVV : |partialV Db (partialV Db rb) (rhoTInv q)| ≤ G := by
    simpa [pd, G] using hh false false _ hp
  have hVU : |partialV Db (partialU Db rb) (rhoTInv q)| ≤ G := by
    simpa [pd, G] using hh false true _ hp
  have hUV : |partialU Db (partialV Db rb) (rhoTInv q)| ≤ G := by
    simpa [pd, G] using hh true false _ hp
  have hUU : |partialU Db (partialU Db rb) (rhoTInv q)| ≤ G := by
    simpa [pd, G] using hh true true _ hp
  rw [partialU_partialU_pullbackRhoT hDb hrb hq]
  exact abs_le.mpr (by
    constructor <;> linarith [abs_le.mp hVV, abs_le.mp hVU,
      abs_le.mp hUV, abs_le.mp hUU])

end CriticalCollapse.CtxSmall2
