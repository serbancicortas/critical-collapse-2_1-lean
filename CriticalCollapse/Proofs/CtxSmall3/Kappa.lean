module

public import CriticalCollapse.Proofs.CtxSmall3.GaugeRhoTFirst

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4 CtxSmall2

/-- The unfrozen lower-order size carrier of, expressed as
`κ(X,E) ≤ C`. Here `ω = log Ω²`, `Q = 1/R`, and all derivatives are within
the closed `(ρ,t)` domain E. The source's ten max entries are stated
pointwise so no convention for an empty-domain real supremum is needed. -/
def LowerOrderSizeBound (Λ C : ℝ) (E : Set (ℝ × ℝ))
    (Ω r φ R : ℝ × ℝ → ℝ) : Prop :=
  1 ≤ C ∧ |Λ| ≤ C ∧
  (∀ q ∈ E, |Real.log (Ω q)| ≤ C) ∧
  (∀ q ∈ E, Real.exp |Real.log (Ω q)| ≤ C) ∧
  (∀ j : Bool, ∀ q ∈ E, |pd E j r q| ≤ C) ∧
  (∀ j₁ j₂ : Bool, ∀ q ∈ E, |pd E j₁ (pd E j₂ r) q| ≤ C) ∧
  (∀ j : Bool, ∀ q ∈ E, |pd E j (fun z => Real.log (Ω z)) q| ≤ C) ∧
  (∀ j : Bool, ∀ q ∈ E, |pd E j φ q| ≤ C) ∧
  (∀ q ∈ E, |(R q)⁻¹| ≤ C) ∧
  (∀ j : Bool, ∀ q ∈ E, |pd E j (fun z => (R z)⁻¹) q| ≤ C)

/-- A single constant depending only on the original K, the P-1 geometry
constant, and Λ. It is uniform over all restart centres and lengths.
. -/
noncomputable def kappaWitness (K G L : ℝ) : ℝ :=
  max 1 (max L (max (K^2) (max (4*G*K^4)
    (max |Real.log (4*K^3)| (max (2*G*(K/2+K^4))
      (max (4*G*K^8) (4*K^3)))))))

/-- Graph node CTX-PERS#step0: on every closed
local centre triangle in the source region, the actual normalized solution
has the entire lower-order κ size bounded by a constant independent of the
restart centre. This includes the averaged and quotient radius at ρ=0. -/
theorem ctxPersStep0_normalizedKappaBound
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
    let rb := pullbackRhoT (fun p : ℝ × ℝ => r (fi p.1,fi p.2))
    let φb := pullbackRhoT (fun p : ℝ × ℝ => φ (fi p.1,fi p.2))
    let Ωb := pullbackRhoT (fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2)))
    let Rb := avgI 0 (partialU E rb)
    LowerOrderSizeBound Λ
      (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) E Ωb rb φb Rb := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let E := rhoTDomain Db
  let rb := pullbackRhoT (fun p : ℝ × ℝ => r (fi p.1,fi p.2))
  let φb := pullbackRhoT (fun p : ℝ × ℝ => φ (fi p.1,fi p.2))
  let Ωn := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
    (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
  let Ωb := pullbackRhoT Ωn
  let Rb := avgI 0 (partialU E rb)
  let G := |geometryBound K a (|Λ|)|
  let C := kappaWitness K G |Λ|
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hG : 0 ≤ G := abs_nonneg _
  have hK2 : 0 ≤ K^2 := sq_nonneg _
  have hK3 : 0 ≤ K^3 := pow_nonneg hK.le _
  have hK4 : 0 ≤ K^4 := pow_nonneg hK.le _
  have hK8 : 0 ≤ K^8 := pow_nonneg hK.le _
  have hL : 0 ≤ |Λ| := abs_nonneg _
  have hC1 : 1 ≤ C := by dsimp [C,kappaWitness]; exact le_max_left _ _
  have hCL : |Λ| ≤ C := by dsimp [C,kappaWitness]; exact le_max_of_le_right (le_max_left _ _)
  have hCK2 : K^2 ≤ C := by
    dsimp [C,kappaWitness]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hCsecond : 4*G*K^4 ≤ C := by
    dsimp [C,kappaWitness]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hClog : |Real.log (4*K^3)| ≤ C := by
    dsimp [C,kappaWitness]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hClogFirst : 2*G*(K/2+K^4) ≤ C := by
    dsimp [C,kappaWitness]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hCQfirst : 4*G*K^8 ≤ C := by
    dsimp [C,kappaWitness]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))))
  have hCexp : 4*K^3 ≤ C := by
    dsimp [C,kappaWitness]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))))
  have hfirst := ctxPersStep0_normalizedRhoTFirst ha hdev hb hcb hsub
  have hsecond := ctxPersStep0_normalizedRhoTSecond ha hdev hb hcb hsub
  have hlogFirst := ctxPersStep0_normalizedRhoTLogLapseFirst ha hdev hb hcb hsub
  have hquot := ctxPersStep0_normalizedQuotientRadius_first ha hdev hb hcb hsub
  have hlogValue : ∀ q ∈ E,
      |Real.log (Ωb q)| ≤ Real.log (4*K^3) := by
    intro q hq
    rcases (show rhoTInv q ∈ Db from hq) with ⟨p,hp,heq⟩
    have hh := ctxPersStep0_normalizedLogLapse_value ha hdev hb hcb hsub p hp
    change |Real.log (Ωn (f p.1,f p.2))| ≤ _ at hh
    change |Real.log (Ωn (rhoTInv q))| ≤ _
    rw [← heq]
    exact hh
  change 1 ≤ C ∧ |Λ| ≤ C ∧
    (∀ q ∈ E, |Real.log (Ωb q)| ≤ C) ∧
    (∀ q ∈ E, Real.exp |Real.log (Ωb q)| ≤ C) ∧
    (∀ j : Bool, ∀ q ∈ E, |pd E j rb q| ≤ C) ∧
    (∀ j₁ j₂ : Bool, ∀ q ∈ E, |pd E j₁ (pd E j₂ rb) q| ≤ C) ∧
    (∀ j : Bool, ∀ q ∈ E, |pd E j (fun z => Real.log (Ωb z)) q| ≤ C) ∧
    (∀ j : Bool, ∀ q ∈ E, |pd E j φb q| ≤ C) ∧
    (∀ q ∈ E, |(Rb q)⁻¹| ≤ C) ∧
    (∀ j : Bool, ∀ q ∈ E, |pd E j (fun z => (Rb z)⁻¹) q| ≤ C)
  refine ⟨hC1,hCL,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact (hlogValue q hq).trans (le_trans (le_abs_self _) hClog)
  · intro q hq
    have he : 0 < 4*K^3 := by positivity
    have hh := Real.exp_le_exp.mpr (hlogValue q hq)
    rw [Real.exp_log he] at hh
    exact hh.trans hCexp
  · intro j q hq
    exact (hfirst.1 j q hq).trans hCK2
  · intro j₁ j₂ q hq
    exact (hsecond j₁ j₂ q hq).trans (by convert hCsecond using 1; ring)
  · intro j q hq
    have hh := hlogFirst j q hq
    change |pd E j (fun z => Real.log (Ωb z)) q| ≤ _ at hh
    exact hh.trans (by nlinarith)
  · intro j q hq
    exact (hfirst.2 j q hq).trans hCK2
  · intro q hq
    exact (hquot.1 q hq).trans hCK2
  · intro j q hq
    have hh := hquot.2 j q hq
    change |pd E j (fun z => (Rb z)⁻¹) q| ≤ _ at hh
    exact hh.trans (by ring_nf at hCQfirst ⊢; nlinarith)

end CriticalCollapse.CtxSmall3
