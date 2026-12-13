module

public import CriticalCollapse.Proofs.CtxSmall3.CoordinateBounds
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4 CtxSmall2

/-- Graph node CTX-PERS#step0: every ordered
second radius derivative after both the local gauge and the `(ρ,t)` chart
has a uniform bound, including the previously missing mixed jet. -/
theorem ctxPersStep0_normalizedRhoTSecond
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
    ∀ b₁ b₂ : Bool, ∀ q ∈ E,
      |pd E b₁ (pd E b₂ (pullbackRhoT rb)) q| ≤
        4 * (|geometryBound K a (|Λ|)| * K ^ 4) := by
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
  exact ctxPersStep0_rhoT_second_bound hDb
    (hnew.2.2.2.1.of_le (by norm_num))
    (ctxPersStep0_normalizedRadius_second ha hdev hb hcb hsub)

/-- Graph node CTX-PERS#step0:
the actual averaged normalized radius is differentiable within the full
closed triangle and both its first partials obey the same uniform bound. -/
theorem ctxPersStep0_normalizedAveragedRadius_first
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
    let Rb := avgI 0 (partialU E (pullbackRhoT rb))
    DifferentiableOn ℝ Rb E ∧
      ∀ b₁ : Bool, ∀ q ∈ E,
        |pd E b₁ Rb q| ≤ 4 * (|geometryBound K a (|Λ|)| * K ^ 4) := by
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
  change Db = centreTriangle c (f b) at htri
  have hDb : UniqueDiffOn ℝ Db := htri ▸ uniqueDiffOn_centreTriangle hfb
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_rhoTDomain hDb
  have hcpt : IsCompact E := GC3.rhoTDomain_compact
    (htri ▸ LocPos.isCompact_centreTriangle c (f b))
  have hconv : Convex ℝ E := by
    change Convex ℝ (rhoTInvLinear ⁻¹' Db)
    exact (htri ▸ convex_centreTriangle c (f b)).linear_preimage rhoTInvLinear.toLinearMap
  have hstar : RhoStar E := by
    change RhoStar (rhoTDomain Db)
    rw [htri]
    exact ctxPersStep0_rhoStar_centreTriangle _ _
  have hrho : ContDiffOn ℝ 2 (pullbackRhoT rb) E :=
    (contDiffOn_pullbackRhoT hnew.2.2.2.1).of_le (by norm_num)
  have hder : ContDiffOn ℝ 1 (partialU E (pullbackRhoT rb)) E := by
    rw [partialU_eq_dirD]
    exact contDiffOn_dirD hE hrho
  have hh := ctxPersStep0_normalizedRhoTSecond ha hdev hb hcb hsub
  refine ⟨(contDiffOn_avgI hcpt hconv hstar hE 1 0 hder).differentiableOn
    (by norm_num), ?_⟩
  intro b₁ q hq
  cases b₁
  · change |partialV E (avgI 0 (partialU E (pullbackRhoT rb))) q| ≤ _
    rw [partialV_avgI hcpt hconv hstar hE 0 hder hq]
    exact abs_avgI_le hstar 0 (fun z hz => hh false true z hz) hq
  · change |partialU E (avgI 0 (partialU E (pullbackRhoT rb))) q| ≤ _
    rw [partialU_avgI hcpt hconv hstar hE 0 hder hq]
    exact abs_avgI_le hstar 1 (fun z hz => hh true true z hz) hq

/-- Graph node CTX-PERS#step0: the actual quotient
radius has uniformly bounded first derivatives, including the centre. -/
theorem ctxPersStep0_normalizedQuotientRadius_first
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
    let Rb := avgI 0 (partialU E (pullbackRhoT rb))
    (∀ q ∈ E, |(Rb q)⁻¹| ≤ K ^ 2) ∧
      ∀ b₁ : Bool, ∀ q ∈ E,
        |pd E b₁ (fun z => (Rb z)⁻¹) q| ≤
          K ^ 4 * (4 * (|geometryBound K a (|Λ|)| * K ^ 4)) := by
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
  obtain ⟨_hdif,_hfa,hfb,_hder,_hpos,htri,_hnew,_hRC,_hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  have hDb : UniqueDiffOn ℝ Db := by
    change Db = centreTriangle c (f b) at htri
    exact htri ▸ uniqueDiffOn_centreTriangle hfb
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hfirst := ctxPersStep0_normalizedAveragedRadius_first ha hdev hb hcb hsub
  exact ctxPersStep0_reciprocalR_bounds (uniqueDiffOn_rhoTDomain hDb) hfirst.1
    hK (by positivity) (ctxPersStep0_normalizedAveragedRadius_lower ha hdev hb hcb hsub)
    hfirst.2

end CriticalCollapse.CtxSmall3
