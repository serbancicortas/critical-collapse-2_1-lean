module

public import CriticalCollapse.Proofs.BnChainE.NearCentreLower
public import CriticalCollapse.Proofs.BnChainD.UnshiftedConvergence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set BnChainD

/-- The translated carrier W-hat of : the left centre strip together with
the closed corner square. -/
def bndNcWindow (d δ η : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
    (Icc 0 η ×ˢ Icc 0 η)

/-- Graph node BND-NC, exact corner carrier geometry
. The source union is compact
and has unique within-domain derivatives on both closed pieces,
including the seam and the vertex. -/
theorem bndNc_window_calculus {d δ η : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hη : 0 < η) :
    IsCompact (bndNcWindow d δ η) ∧ UniqueDiffOn ℝ (bndNcWindow d δ η) := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d}
  let T : Set (ℝ × ℝ) := Icc 0 η ×ˢ Icc 0 η
  have hSc : IsClosed S := (isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_fst continuous_const)))
  have hSb : S ⊆ Icc (0:ℝ) d ×ˢ Icc (-d) 0 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1,hp.2.1],hp.2.2.2⟩,
      ⟨by linarith [hp.2.1,hp.2.2.2],hp.1⟩⟩
  have hSk : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSc hSb
  have hconv : Convex ℝ S :=
    (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
      ((convex_halfSpace_ge ((LinearMap.fst ℝ ℝ ℝ)+(LinearMap.snd ℝ ℝ ℝ)).isLinear 0).inter
        ((convex_halfSpace_le ((LinearMap.fst ℝ ℝ ℝ)+(LinearMap.snd ℝ ℝ ℝ)).isLinear δ).inter
          (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear d)))
  let O : Set (ℝ × ℝ) := {p | p.2 < 0 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < δ ∧ p.1 < d}
  have hO : IsOpen O := (isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
      ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
        (isOpen_lt continuous_fst continuous_const)))
  have hOS : O ⊆ S := fun p hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  let z : ℝ × ℝ := (d/2,-d/2+min d δ/4)
  have hz : z ∈ O := by
    have hmin := lt_min hd hδ
    have hmd := min_le_left d δ
    have hmδ := min_le_right d δ
    dsimp [z,O]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hSi : (interior S).Nonempty := ⟨z,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hO.mem_nhds hz) hOS)⟩
  have hSu := uniqueDiffOn_convex hconv hSi
  have hTu : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  refine ⟨hSk.union (isCompact_Icc.prod isCompact_Icc),?_⟩
  intro p hp
  exact hp.elim (fun hp => (hSu p hp).mono subset_union_left)
    (fun hp => (hTu p hp).mono subset_union_right)

/-- Graph node BND-NC, upper near-strip inclusion
. Reflection of the actual upper
strip lies in exactly W-hat, using the source width restrictions. -/
theorem bndNc_upper_window {c d δ η δStar : ℝ}
    (hδη : δ ≤ η) (hδStar : δ ≤ δStar) {p : ℝ × ℝ}
    (hp : c-d ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ) :
    bnc0906Untranslate c p ∈ bndNcWindow d δStar η := by
  obtain h | h := bndNc_corner_window hδη hδStar hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · exact Or.inl ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.1⟩
  · exact Or.inr h

/-- Graph node BND-NC, actual source window containment
.
The common left and corner widths put the entire reflected
window in the closed source polygon. -/
theorem bndNc_window_maps {a c H d δ η : ℝ}
    (ha : a ≤ c-max d η) (hH : c+η ≤ H) (hη : 0 ≤ η) :
    MapsTo (bnc0906Translate c) (bndNcWindow d δ η)
      (Bnc181.bnc04Domain a c H) := by
  intro p hp
  rcases hp with h | h
  · dsimp [bnc0906Translate]
    have hxd : p.1 ≤ max d η := h.2.2.2.trans (le_max_left _ _)
    exact ⟨by linarith,by linarith [h.1,h.2.1],
      by linarith [h.2.1],by linarith [h.1]⟩
  · dsimp [bnc0906Translate]
    have hxη : p.1 ≤ max d η := h.1.2.trans (le_max_right _ _)
    exact ⟨by linarith,by linarith [h.1.1],
      by linarith [h.1.1,h.2.1],by linarith [h.2.2]⟩

end CriticalCollapse.BnChainE
