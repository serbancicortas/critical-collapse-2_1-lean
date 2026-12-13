module

public import CriticalCollapse.Proofs.CtxSmall3.KappaClosed
public import CriticalCollapse.Proofs.CextO2.LowerGeometry

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4 CtxSmall2 C3xK

/-- The unfrozen conclusion carrier for CTX-PERS#step0,
: P-1 geometry, integrated radius positivity, and
the source local gauge, averaged-radius and κ bounds on every centre
triangle in the region. The κ predicate is defined in `Kappa.lean` from
the ten source entries at. -/
def Step0On (Λ a K : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ lowerRegion a D,
    (p.2-p.1)/K ≤ r p ∧
    |partialV D (fun p => Real.log (Ω p)) p| +
    |partialU D (fun p => Real.log (Ω p)) p| +
    (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
      |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤
      geometryBound K a |Λ|) ∧
  (∀ c b : ℝ, c < b → centreTriangle c b ⊆ lowerRegion a D →
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f I
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
    let E := rhoTDomain Db
    let rb := pullbackRhoT (fun p : ℝ × ℝ => r (fi p.1,fi p.2))
    let φb := pullbackRhoT (fun p : ℝ × ℝ => φ (fi p.1,fi p.2))
    let Ωb := pullbackRhoT (fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2)))
    let Rb := avgI 0 (partialU E rb)
    (ContDiffOn ℝ 3 f I ∧ f c = c ∧
      (∀ t ∈ I, derivWithin f I t = 2*partialV D r (t,t) ∧
        2/K ≤ derivWithin f I t ∧ derivWithin f I t ≤ 2*K) ∧
      (∀ t ∈ I, derivWithin (derivWithin f I) I t =
        2*partialV D (partialV D r) (t,t) ∧
        |derivWithin (derivWithin f I) I t| ≤
          2*|geometryBound K a (|Λ|)|)) ∧
    (∀ q ∈ E, K⁻¹ ^ 2 ≤ Rb q) ∧
    LowerOrderSizeBound Λ
      (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) E Ωb rb φb Rb)

/-- Graph node CTX-PERS#step0: the full
lower-order step from the actual development and (K) on either the
punctured or closed carrier. All derivatives remain within their domains. -/
theorem ctxPersStep0_of_bounds
    {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ) :
    Step0On Λ a K D Ω r φ := by
  constructor
  · intro p hp
    exact ⟨ctxPersStep0_radius_lower hdev hb hp,
      ctxPersP1_geometry hdev hb hp⟩
  · intro c b hcb hsub
    exact ⟨ctxPersStep0_localGauge_jets hdev hb hcb hsub,
      ctxPersStep0_normalizedAveragedRadius_lower ha hdev hb hcb hsub,
      ctxPersStep0_normalizedKappaBound ha hdev hb hcb hsub⟩

/-- Graph node CTX-PERS#step0, P-open:
the punctured (K) hypothesis gives the complete lower-order conclusion,
including the uniform local κ bound. The excluded top vertex determines
exactly the source region on which the bounds are used. -/
theorem ctxPersStep0_open
    {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : (a,a) ∉ D)
    (_hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hK : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ) :
    Step0On Λ a K D Ω r φ := by
  have hsub : lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} := by
    intro p hp
    refine ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,?_⟩
    intro he
    have heq : p = (a,a) := he
    exact ho (heq ▸ hp.2.2.2)
  have hb : LowerBounds K (lowerRegion a D) D Ω r φ :=
    ⟨fun p hp => hK.scalar p (hsub hp),
      fun p hp => hK.lapseLower p (hsub hp),
      fun p hp => hK.lapseUpper p (hsub hp),
      fun p hp => hK.radiusVLower p (hsub hp),
      fun p hp => hK.radiusVUpper p (hsub hp),
      fun p hp => hK.radiusULower p (hsub hp),
      fun p hp => hK.radiusUUpper p (hsub hp)⟩
  exact ctxPersStep0_of_bounds ha.le hdev hb

/-- Graph node CTX-PERS#step0, P-closed: a
single compactness-chosen K gives the full step-0 conclusion, uniformly
over every local restart triangle in the closed development. -/
theorem ctxPersStep0_closed
    {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hΛ : Λ < 0) (hsub : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ K : ℝ, 1 ≤ K ∧ Step0On Λ a K D Ω r φ := by
  obtain ⟨K,hK⟩ := c3xK_compactBounds hdev hΛ hsub hv
  have hb : LowerBounds K (lowerRegion a D) D Ω r φ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro p hp
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.1.1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.1.2
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.1.1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.1.2
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.2.1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.2.2
  exact ⟨K,hK.1,ctxPersStep0_of_bounds ha.le hdev hb⟩

end CriticalCollapse.CtxSmall3
