module

public import CriticalCollapse.Proofs.CtxSmall3.Step0

@[expose] public section

namespace CriticalCollapse.Fix158

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4 CtxSmall2 C3xK
open CriticalCollapse.CtxSmall3 (kappaWitness LowerOrderSizeBound)

/-- Corrected conclusion carrier for CTX-PERS#step0,
per "Exact fix": identical to `CtxSmall3.Step0On` except that the
local gauge is only `ContDiffOn ℝ 2 f I` (the source asserts a C² gauge), and the
local-centre-triangle quantifier carries `hlen : b - c ≤ 1`, which is required
for the local-gauge, averaged-radius and κ conclusions. -/
def Step0On (Λ a K : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ lowerRegion a D,
    (p.2-p.1)/K ≤ r p ∧
    |partialV D (fun p => Real.log (Ω p)) p| +
    |partialU D (fun p => Real.log (Ω p)) p| +
    (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
      |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤
      geometryBound K a |Λ|) ∧
  (∀ c b : ℝ, c < b → ∀ _hlen : b - c ≤ 1, centreTriangle c b ⊆ lowerRegion a D →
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
    (ContDiffOn ℝ 2 f I ∧ f c = c ∧
      (∀ t ∈ I, derivWithin f I t = 2*partialV D r (t,t) ∧
        2/K ≤ derivWithin f I t ∧ derivWithin f I t ≤ 2*K) ∧
      (∀ t ∈ I, derivWithin (derivWithin f I) I t =
        2*partialV D (partialV D r) (t,t) ∧
        |derivWithin (derivWithin f I) I t| ≤
          2*|geometryBound K a (|Λ|)|)) ∧
    (∀ q ∈ E, K⁻¹ ^ 2 ≤ Rb q) ∧
    LowerOrderSizeBound Λ
      (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) E Ωb rb φb Rb)

/-- Passing from the original (all `c < b`, C³ gauge) carrier to the corrected one
(only `b - c ≤ 1`, C² gauge). -/
theorem step0On_of_original {Λ a K : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : CriticalCollapse.CtxSmall3.Step0On Λ a K D Ω r φ) :
    Step0On Λ a K D Ω r φ := by
  refine ⟨h.1, ?_⟩
  intro c b hcb _hlen hsub
  obtain ⟨h1, h2, h3⟩ := h.2 c b hcb hsub
  exact ⟨⟨h1.1.of_le (by norm_num), h1.2⟩, h2, h3⟩

/-- Graph node CTX-PERS#step0, conditional on (K): the
corrected step-0 conclusion with the length restriction `b - c ≤ 1`. -/
theorem ctxPersStep0_of_bounds
    {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ) :
    Step0On Λ a K D Ω r φ :=
  step0On_of_original (CriticalCollapse.CtxSmall3.ctxPersStep0_of_bounds ha hdev hb)

/-- Graph node CTX-PERS#step0, P-open: with the corrected
C² gauge and `b - c ≤ 1` local centre triangles. -/
theorem ctxPersStep0_open
    {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : (a,a) ∉ D)
    (_hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hK : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ) :
    Step0On Λ a K D Ω r φ :=
  step0On_of_original
    (CriticalCollapse.CtxSmall3.ctxPersStep0_open ha hdev ho _hfill hK)

/-- Graph node CTX-PERS#step0, P-closed: a single
compactness-chosen K, with the corrected C² gauge and `b - c ≤ 1` triangles. -/
theorem ctxPersStep0_closed
    {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hΛ : Λ < 0) (hsub : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ K : ℝ, 1 ≤ K ∧ Step0On Λ a K D Ω r φ := by
  obtain ⟨K, hK1, hK⟩ :=
    CriticalCollapse.CtxSmall3.ctxPersStep0_closed ha hdev hΛ hsub hv
  exact ⟨K, hK1, step0On_of_original hK⟩

end CriticalCollapse.Fix158
