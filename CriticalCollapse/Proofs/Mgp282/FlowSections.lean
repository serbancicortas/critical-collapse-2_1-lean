module

public import CriticalCollapse.Proofs.Mgp282.NormalizedRectangle
public import CriticalCollapse.Proofs.Mgp282.SmoothFlow

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210

/-- MASS-GAP L304 and L628: incoming generators are double-null lines
v = const, expressed in normalized Bondi time by the straightening chart. -/
noncomputable def incomingCurve (D P : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (v : ℝ) :
    ℝ → ℝ × ℝ := fun s => flowMap (straighteningRadius D P r) (s,v)

/-- MASS-GAP L304, L628 and L636: the full parameter interval of an
incoming generator in the off-centre source past set, including its initial cone. -/
noncomputable def incomingTimes (D P : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (v : ℝ) : Set ℝ :=
  {s | (s,v) ∈ timeLabelMap D r '' (P \ centerLine)}

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): every incoming
parameter section starts at zero and is closed under earlier nonnegative
times. This includes generators lying on the source label boundaries. -/
lemma incomingTimes_downclosed {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) (v : ℝ) :
    ∀ s ∈ incomingTimes D P r v, 0 ≤ s ∧ Icc 0 s ⊆ incomingTimes D P r v := by
  rintro s ⟨p,hp,he⟩
  have he1 : uB D r p.1 = s := congrArg Prod.fst he
  have he2 : p.2 = v := congrArg Prod.snd he
  have hpT := h.2.1 (hP hp.1)
  have hpv : p.1 < p.2 := lt_of_le_of_ne hpT.2.1 (fun he => hp.2 he)
  let c := (p.1 + p.2) / 2
  have hc1 : p.1 < c := by dsimp [c]; linarith
  have hc2 : c < p.2 := by dsimp [c]; linarith
  have hrect := (normalized_generator_rectangle hΛ h hP hpast hv hSU hp hc1 hc2).1
  have hdiag := diagonal_mem h hP hpast hp.1
  have h0 : ((0 : ℝ),0) ∈ P := hpast p hp.1 (0,0)
    ⟨le_rfl,le_rfl,hpT.1.trans (hpT.2.1.trans hpT.2.2)⟩ hpT.1 (hpT.1.trans hpT.2.1)
  have hz : uB D r 0 = 0 := by simp [uB]
  have hnonneg : 0 ≤ s := by
    rw [← he1,← hz]
    exact (normalizedTime_regular h hP hpast hv).1.monotoneOn h0 hdiag hpT.1
  refine ⟨hnonneg,?_⟩
  intro t ht
  apply hrect
  constructor
  · rwa [hz,he1]
  · rw [← he2]
    exact ⟨hc2.le,le_rfl⟩

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628): the constructed
incoming generators have precisely the source null tangent, including
within-domain derivatives at parameter endpoints. -/
lemma incomingCurve_tangent {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) (v : ℝ) :
    ∀ s ∈ incomingTimes D P r v, HasDerivWithinAt (incomingCurve D P r v)
      (1,-(bondiGamBar D r (P \ centerLine) (incomingCurve D P r v s)) / 2)
      (incomingTimes D P r v) s := by
  let V := timeLabelMap D r '' (P \ centerLine)
  let ρ := straighteningRadius D P r
  obtain ⟨-,-,-,hc,-⟩ := straightening_regular hΛ h hP hpast hv
  have hρ : ContDiffOn ℝ 2 ρ V := hc.snd
  intro s hs
  have hm : MapsTo (fun t => (t,v)) (incomingTimes D P r v) V := fun t ht => ht
  have hd := (hρ.differentiableOn (by norm_num) (s,v) hs).hasFDerivWithinAt.comp_hasDerivWithinAt s
    ((hasDerivWithinAt_id s (incomingTimes D P r v)).prodMk
      (hasDerivWithinAt_const s (incomingTimes D P r v) v)) hm
  have hpair := (hasDerivWithinAt_id s (incomingTimes D P r v)).prodMk hd
  have he := (straightening_partials hΛ h hP hpast hv hSU (s,v) hs).1
  change HasDerivWithinAt (incomingCurve D P r v) (1,partialU V ρ (s,v)) (incomingTimes D P r v) s at hpair
  rwa [he] at hpair

end CriticalCollapse.Mgp282
