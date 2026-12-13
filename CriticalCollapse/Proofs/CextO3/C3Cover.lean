module

public import CriticalCollapse.Proofs.CextO3.Geometry

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt Filter Topology

/-- Graph node C3-UPG#cover, far rectangle of the fixed-size restart
, with `u₁ = τ-η`. -/
def c3RestartFar (a τ η l0 : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (τ-η+η/4) ×ˢ Icc (τ-η/2) (min a (τ-η+2*l0))

/-- Graph node C3-UPG#cover, source correction R'_k = R_k ∩ Δ(0,τₖ₊₁)
( S3). -/
def c3RestartFarCap (a τ η l0 : ℝ) : Set (ℝ × ℝ) :=
  c3RestartFar a τ η l0 ∩ centreTriangle 0 (min a (τ+3*l0/4))

/-- Graph node C3-UPG#cover, the corrected far cap is a shorter
rectangle inside the new triangle. -/
theorem c3RestartFarCap_eq_rectangle {a τ η l0 : ℝ}
    (hη : 0 ≤ η) (hstep : η = l0/4) :
    c3RestartFarCap a τ η l0 =
      Icc 0 (τ-η+η/4) ×ˢ Icc (τ-η/2) (min a (τ+3*l0/4)) := by
  have hupper : min a (τ+3*l0/4) ≤ min a (τ-η+2*l0) := by
    apply min_le_min_left
    rw [hstep]
    linarith
  ext p
  constructor
  · intro hp
    exact ⟨hp.1.1,⟨hp.1.2.1,hp.2.2.2⟩⟩
  · intro hp
    refine ⟨⟨hp.1,⟨hp.2.1,hp.2.2.trans hupper⟩⟩,?_⟩
    exact ⟨hp.1.1,by linarith [hp.1.2,hp.2.1,hη],hp.2.2⟩

/-- Graph node C3-UPG#far-rectangle, the restart rectangle stays at
null-coordinate distance at least η/4 from the centre
. -/
theorem c3RestartFar_separation {a τ η l0 : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ c3RestartFar a τ η l0) : η/4 ≤ p.2-p.1 := by
  have hu := hp.1.2
  have hv := hp.2.1
  linarith

/-- Graph node C3-UPG#far-rectangle, the entire far rectangle is inside
the given closed centre triangle and hence the development
. -/
theorem c3RestartFar_subset_development {a τ η l0 : ℝ}
    {D : Set (ℝ × ℝ)} (hD : centreTriangle 0 a ⊆ D)
    (hη : 0 ≤ η) : c3RestartFar a τ η l0 ⊆ D := by
  intro p hp
  apply hD
  exact ⟨hp.1.1,by linarith [c3RestartFar_separation hp],
    hp.2.2.trans (min_le_left _ _)⟩

/-- Graph node C3-UPG#cover, exact three-piece covering identity
: the far rectangle is intersected with the new
triangle, so every piece is contained in the target closed triangle. -/
theorem c3Upg_coverGeometry {a τ η l0 : ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ) :
    centreTriangle 0 (min a (τ+3*l0/4)) =
      centreTriangle 0 τ ∪ c3RestartFarCap a τ η l0 ∪
        centreTriangle (τ-η) (min a (τ+3*l0/4)) := by
  have hl0 : 0 < l0 := by rw [hstep] at hη; linarith
  have hτnext : τ ≤ min a (τ+3*l0/4) := le_min (le_of_lt ha) (by linarith)
  have hupper : min a (τ+3*l0/4) ≤ min a (τ-η+2*l0) := by
    apply min_le_min_left
    rw [hstep]
    linarith
  ext p
  constructor
  · intro hp
    by_cases hv : p.2 ≤ τ
    · exact Or.inl (Or.inl ⟨hp.1,hp.2.1,hv⟩)
    · by_cases hu : τ-η ≤ p.1
      · exact Or.inr ⟨hu,hp.2.1,hp.2.2⟩
      · apply Or.inl ∘ Or.inr
        refine ⟨⟨⟨hp.1,by linarith⟩,⟨by linarith,hp.2.2.trans hupper⟩⟩,hp⟩
  · rintro ((hp | hp) | hp)
    · exact ⟨hp.1,hp.2.1,hp.2.2.trans hτnext⟩
    · exact hp.2
    · exact ⟨by linarith [hp.1,hτ],hp.2.1,hp.2.2⟩

/-- Graph node C3-UPG#cover, all source pieces are closed and convex
, including the corrected far cap. -/
theorem c3Upg_coverPieces (a τ η l0 : ℝ) :
    IsClosed (centreTriangle 0 τ) ∧
    IsClosed (c3RestartFarCap a τ η l0) ∧
    IsClosed (centreTriangle (τ-η) (min a (τ+3*l0/4))) ∧
    Convex ℝ (centreTriangle 0 τ) ∧
    Convex ℝ (c3RestartFarCap a τ η l0) ∧
    Convex ℝ (centreTriangle (τ-η) (min a (τ+3*l0/4))) := by
  refine ⟨centreTriangle_isClosed _ _, ?_, centreTriangle_isClosed _ _,
    convex_centreTriangle _ _, ?_, convex_centreTriangle _ _⟩
  · dsimp [c3RestartFarCap,c3RestartFar]
    exact (isClosed_Icc.prod isClosed_Icc).inter (centreTriangle_isClosed _ _)
  · dsimp [c3RestartFarCap,c3RestartFar]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_centreTriangle _ _)

/-- Graph node C3-UPG#cover, every point of the new closed triangle
has a relative neighbourhood in one of the old, far, or restart
pieces (LOC4-SMOOTH#pasting). -/
theorem c3Upg_relativeNeighbourhoodCover {a τ η l0 : ℝ}
    (hη : 0 < η) (hstep : η = l0/4)
    {p : ℝ × ℝ} (_hp : p ∈ centreTriangle 0 (min a (τ+3*l0/4))) :
    centreTriangle 0 τ ∈ 𝓝[centreTriangle 0 (min a (τ+3*l0/4))] p ∨
    c3RestartFarCap a τ η l0 ∈ 𝓝[centreTriangle 0 (min a (τ+3*l0/4))] p ∨
    centreTriangle (τ-η) (min a (τ+3*l0/4)) ∈
      𝓝[centreTriangle 0 (min a (τ+3*l0/4))] p := by
  let K := centreTriangle 0 (min a (τ+3*l0/4))
  by_cases hv : p.2 < τ
  · apply Or.inl
    let O : Set (ℝ × ℝ) := {q | q.2 < τ}
    have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨O,hO.mem_nhds hv,?_⟩
    intro q hq
    exact ⟨hq.2.1,hq.2.2.1,hq.1.le⟩
  by_cases hu : τ-η < p.1
  · apply Or.inr ∘ Or.inr
    let O : Set (ℝ × ℝ) := {q | τ-η < q.1}
    have hO : IsOpen O := isOpen_lt continuous_const continuous_fst
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨O,hO.mem_nhds hu,?_⟩
    intro q hq
    exact ⟨hq.1.le,hq.2.2.1,hq.2.2.2⟩
  · apply Or.inr ∘ Or.inl
    let O : Set (ℝ × ℝ) := {q | q.1 < τ-η+η/4 ∧ τ-η/2 < q.2}
    have hO : IsOpen O :=
      (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    have hpO : p ∈ O := ⟨by linarith [le_of_not_gt hu],by linarith [le_of_not_gt hv]⟩
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨O,hO.mem_nhds hpO,?_⟩
    intro q hq
    rw [c3RestartFarCap_eq_rectangle hη.le hstep]
    exact ⟨⟨hq.2.1, hq.1.1.le⟩,⟨hq.1.2.le,hq.2.2.2⟩⟩

end CriticalCollapse.CextO3
