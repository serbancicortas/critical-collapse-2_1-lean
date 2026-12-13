module

public import CriticalCollapse.Proofs.Alg30.RR63DC2J0

@[expose] public section

namespace CriticalCollapse.J0c

open Set

/-- Source carrier for RR-63-DC2-J0,: a nondegenerate
closed centre interval, its outward tube, C² fields, the two wave equations and centre gauge.
The lapse is the source's Ω² and Λ is unrestricted. Unique differentiation states the
frozen within-domain calculus convention. This minimal carrier retains the assumptions used
by the proof: the source's lapse bound is unnecessary for its undivided centre equations.
The interval and tube recheck the unaudited carrier without importing it. -/
structure RegularCentre where
  D : Set (ℝ × ℝ)
  a : ℝ
  b : ℝ
  h : ℝ
  Λ : ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  lapse : ℝ × ℝ → ℝ
  hab : a < b
  hb : b < 0
  hh : 0 < h
  unique : UniqueDiffOn ℝ D
  radiusC2 : ContDiffOn ℝ 2 radius D
  scalarC2 : ContDiffOn ℝ 2 scalar D
  segment : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s, s + t) ∈ D
  radiusZero : ∀ s ∈ Icc a b, radius (s, s) = 0
  radiusV : ∀ s ∈ Icc a b, partialV D radius (s, s) = 1 / 2
  waveScalar : ∀ p ∈ D, 2 * radius p * partialU D (partialV D scalar) p =
    -(partialU D radius p * partialV D scalar p) -
      partialV D radius p * partialU D scalar p
  waveRadius : ∀ p ∈ D, 2 * partialU D (partialV D radius) p = Λ * lapse p * radius p

/-- Centre scalar datum g(s) = φ(s,s),. -/
def RegularCentre.trace (C : RegularCentre) (s : ℝ) : ℝ := C.scalar (s, s)

/-- Graph node RR-63-DC2-J0: the tube contains its centre. -/
theorem RegularCentre.diagonal (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    (s, s) ∈ C.D := by
  simpa using C.segment s hs 0 ⟨le_rfl, C.hh.le⟩

/-- Graph node RR-63-DC2-J0: every centre point, including
both endpoints, is accumulated by interior points of the outward tube. -/
theorem RegularCentre.closureInterior (C : RegularCentre) {s : ℝ}
    (hs : s ∈ Icc C.a C.b) : (s, s) ∈ closure (interior C.D) := by
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc C.a C.b ∧ p.2 - p.1 ∈ Icc 0 C.h}
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo C.a C.b ∧ p.2 - p.1 ∈ Ioo 0 C.h}
  have hTD : T ⊆ C.D := by
    intro p hp
    have hh := C.segment p.1 hp.1 (p.2 - p.1) hp.2
    simpa using hh
  have hcv : Convex ℝ T :=
    ((convex_Icc C.a C.b).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      ((convex_Icc 0 C.h).linear_preimage
        ((LinearMap.snd ℝ ℝ ℝ) - (LinearMap.fst ℝ ℝ ℝ)))
  have ho : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_snd.sub continuous_fst))
  have hUT : U ⊆ T := fun _ hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hne : (interior T).Nonempty := by
    refine ⟨((C.a + C.b) / 2, (C.a + C.b) / 2 + C.h / 2),
      (interior_maximal hUT ho) ?_⟩
    dsimp [U]
    constructor <;> constructor <;> linarith [C.hab, C.hh]
  apply closure_mono (interior_mono hTD)
  rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
  apply subset_closure
  exact ⟨hs, by simpa using (show (0 : ℝ) ∈ Icc 0 C.h from ⟨le_rfl, C.hh.le⟩)⟩

end CriticalCollapse.J0c
