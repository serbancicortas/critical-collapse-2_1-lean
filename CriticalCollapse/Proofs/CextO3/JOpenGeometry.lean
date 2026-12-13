module

public import CriticalCollapse.Proofs.CextO3.Geometry

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO2

/-- Graph node GT-CT-PERS-L#J-open, far rectangle R' for the
restart-closer argument, with `u₁ = τ-η`. -/
def jOpenFar (τ η ε' : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (τ-η+η/4) ×ˢ Icc (τ-η/2) (τ+ε')

/-- Graph node GT-CT-PERS-L#J-open, the far rectangle restricted to the
new triangle before GLUE. -/
def jOpenFarCap (τ η ε ε' : ℝ) : Set (ℝ × ℝ) :=
  jOpenFar τ η ε' ∩ centreTriangle 0 (τ+ε)

/-- Graph node GT-CT-PERS-L#J-open, the capped rectangle is exactly the
shorter rectangle when the restart stays within the proposed extension
. -/
theorem jOpenFarCap_eq_rectangle {τ η ε ε' : ℝ}
    (hη : 0 ≤ η) (hε : ε ≤ ε') :
    jOpenFarCap τ η ε ε' =
      Icc 0 (τ-η+η/4) ×ˢ Icc (τ-η/2) (τ+ε) := by
  ext p
  constructor
  · intro hp
    exact ⟨hp.1.1,⟨hp.1.2.1,hp.2.2.2⟩⟩
  · intro hp
    refine ⟨⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩,?_⟩
    exact ⟨hp.1.1,by linarith [hp.1.2,hp.2.1,hη],hp.2.2⟩

/-- Graph node GT-CT-PERS-L#J-open, unique within derivatives on the
actual capped far rectangle. -/
theorem jOpenFarCap_uniqueDiff {τ η ε ε' : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hητ : η ≤ τ)
    (hε : 0 ≤ ε) (hε' : ε ≤ ε') :
    UniqueDiffOn ℝ (jOpenFarCap τ η ε ε') := by
  rw [jOpenFarCap_eq_rectangle hη.le hε']
  exact (uniqueDiffOn_Icc (by linarith)).prod
    (uniqueDiffOn_Icc (by linarith))

/-- Graph node GT-CT-PERS-L#J-open, the far rectangle is separated from
the centre by at least η/4. -/
theorem jOpenFar_separation {τ η ε' : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ jOpenFar τ η ε') : η/4 ≤ p.2-p.1 := by
  have hu := hp.1.2
  have hv := hp.2.1
  linarith

/-- Graph node GT-CT-PERS-L#J-open, the far restart rectangle lies
inside its new closed triangle. -/
theorem jOpenFar_subset_triangle {τ η ε' : ℝ} (hη : 0 ≤ η) :
    jOpenFar τ η ε' ⊆ centreTriangle 0 (τ+ε') := by
  intro p hp
  exact ⟨hp.1.1,by linarith [jOpenFar_separation hp],hp.2.2⟩

/-- Graph node GT-CT-PERS-L#J-open, the far rectangle is in the given
punctured development when the extension stays below `a`
. -/
theorem jOpenFar_subset_development {a τ η ε' : ℝ}
    {D : Set (ℝ × ℝ)}
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hη : 0 ≤ η) (hend : τ+ε' < a) : jOpenFar τ η ε' ⊆ D := by
  intro p hp
  have htri := jOpenFar_subset_triangle hη hp
  have hpT : p ∈ centreTriangle 0 a :=
    ⟨htri.1,htri.2.1,htri.2.2.trans hend.le⟩
  have hpne : p ∉ ({(a,a)} : Set (ℝ × ℝ)) := by
    intro he
    have heq : p = (a,a) := he
    rw [heq] at htri
    dsimp [centreTriangle] at htri
    linarith [htri.2.2]
  exact hfill ⟨hpT,hpne⟩

/-- Graph node GT-CT-PERS-L#J-open, exact old/far/restart cover
. The cap keeps each piece inside the target
closed triangle even when the chosen restart length is below ε'. -/
theorem jOpen_threePieceCover {τ η ε ε' : ℝ}
    (_hτ : 0 < τ) (hη : 0 < η) (hητ : η ≤ τ)
    (hε : 0 ≤ ε) (hε' : ε ≤ ε') :
    centreTriangle 0 (τ+ε) =
      centreTriangle 0 τ ∪ jOpenFarCap τ η ε ε' ∪
        centreTriangle (τ-η) (τ+ε) := by
  ext p
  constructor
  · intro hp
    by_cases hv : p.2 ≤ τ
    · exact Or.inl (Or.inl ⟨hp.1,hp.2.1,hv⟩)
    · by_cases hu : τ-η ≤ p.1
      · exact Or.inr ⟨hu,hp.2.1,hp.2.2⟩
      · apply Or.inl ∘ Or.inr
        refine ⟨⟨⟨hp.1,by linarith⟩,⟨by linarith,by linarith [hp.2.2]⟩⟩,hp⟩
  · rintro ((hp | hp) | hp)
    · exact ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
    · exact hp.2
    · exact ⟨by linarith [hp.1,hητ],hp.2.1,hp.2.2⟩

/-- Graph node GT-CT-PERS-L#J-open, all three source pieces are closed
and convex, so C3X-Z4 applies after the analytic restart
. -/
theorem jOpen_threePieceClosedConvex (τ η ε ε' : ℝ) :
    IsClosed (centreTriangle 0 τ) ∧
    IsClosed (jOpenFarCap τ η ε ε') ∧
    IsClosed (centreTriangle (τ-η) (τ+ε)) ∧
    Convex ℝ (centreTriangle 0 τ) ∧
    Convex ℝ (jOpenFarCap τ η ε ε') ∧
    Convex ℝ (centreTriangle (τ-η) (τ+ε)) := by
  refine ⟨centreTriangle_isClosed _ _, ?_, centreTriangle_isClosed _ _,
    convex_centreTriangle _ _, ?_, convex_centreTriangle _ _⟩
  · dsimp [jOpenFarCap,jOpenFar]
    exact (isClosed_Icc.prod isClosed_Icc).inter (centreTriangle_isClosed _ _)
  · dsimp [jOpenFarCap,jOpenFar]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_centreTriangle _ _)

end CriticalCollapse.CextO3
