module

public import CriticalCollapse.Proofs.BnChainB.FirstUFields
public import CriticalCollapse.Proofs.BnChainB.Backward
public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.Geom.BPastM

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Geom

/-- Graph node BNCD-U1, source polygon geometry (BNCD-CLOSE §3.4).
The whole centre-starting ray, its endpoints, and the closure-interior
property follow from the actual BNC-01 polygon. -/
theorem bncdU1_polygon_geometry {uIn uE X : ℝ}
    (hu : uIn < uE) (hX : uE < X) :
    kM uIn uE X ⊆ closure (interior (kM uIn uE X)) ∧
    BPIds2.HasCentreSegments (kM uIn uE X) ∧
    ∀ p ∈ kM uIn uE X, p.1 < X ∧ p.2 ≤ X ∧ X-p.1 ≤ X-uIn ∧
      ∀ s ∈ Icc p.1 X, (p.1,s) ∈ kM uIn uE X := by
  refine ⟨Cext206.bn17_mem_closure_interior hu hX,?_,?_⟩
  · intro t ht
    by_cases htop : t < uE
    · refine ⟨uE-t,sub_pos.mpr htop,Or.inl ?_⟩
      intro s hs
      exact ⟨by linarith [ht.1,hs.1],by linarith [hs.2],le_rfl,
        by linarith [hs.2]⟩
    · have he : t = uE := le_antisymm ht.2.1 (le_of_not_gt htop)
      refine ⟨uE-uIn,sub_pos.mpr hu,Or.inr ?_⟩
      intro s hs
      exact ⟨by linarith [hs.2],by linarith [hs.1],le_rfl,
        by linarith [hs.1]⟩
  · intro p hp
    exact ⟨hp.2.1.trans_lt hX,hp.2.2.2,by linarith [hp.1],
      fun s hs => ⟨hp.1,hp.2.1,hs.1,hs.2⟩⟩

/-- Graph node BNCD-U1, centre carrier from the actual source solution
(BNCD-CLOSE §3.4). All fields of the landed regular-centre carrier are
derived from the frozen equations and BN-05 centre/sign clauses. -/
theorem bncdU1_polygon_centre {Λ uIn uE X : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uE) (hX : uE < X)
    (hs : IsDoubleNullSolution 3 Λ (kM uIn uE X) Ω r φ)
    (hzero : ∀ t : ℝ, (t,t) ∈ kM uIn uE X → r (t,t) = 0)
    (hmass : ∀ t : ℝ, (t,t) ∈ kM uIn uE X →
      hawkingMass Λ (kM uIn uE X) Ω r (t,t) = 0)
    (hr : ∀ p ∈ kM uIn uE X, 0 ≤ r p) :
    BPIds2.RegularCentre Λ (kM uIn uE X) Ω r φ := by
  exact ⟨hs.2.1,hs.2.2.2.1.of_le (by norm_num),
    hs.2.2.1.of_le (by norm_num),hs.2.2.2.2.1.of_le (by norm_num),
    hs.2.2.2.2.2.1,fun _ hp => hp.2.2.1,hr,
    (bncdU1_polygon_geometry hu hX).2.1,hzero,hmass,
    fun p hp => (hs.2.2.2.2.2.2 p hp).1,
    fun p hp => (hs.2.2.2.2.2.2 p hp).2.1⟩

/-- Graph node BNCD-U1, compact-family ray length (BNCD-CLOSE §3.4).
Continuity of the actual endpoint X-sharp from BNC-02(iv) supplies the
single finite length before epsilon is selected. -/
theorem bncdU1_polygon_length {E : Set ℝ} {uIn : ℝ} {u X : ℝ → ℝ}
    (hE : IsCompact E) (hXc : ContinuousOn X E)
    (hu : ∀ ε ∈ E, uIn < u ε) (hX : ∀ ε ∈ E, u ε < X ε) :
    ∃ L ≥ 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (u ε) (X ε),
      p.1 < X ε ∧ p.2 ≤ X ε ∧ X ε-p.1 ≤ L ∧
      ∀ s ∈ Icc p.1 (X ε), (p.1,s) ∈ kM uIn (u ε) (X ε) := by
  obtain ⟨B,hB⟩ := hE.bddAbove_image hXc
  refine ⟨max 0 (B-uIn),le_max_left _ _,?_⟩
  intro ε hε p hp
  have hg := (bncdU1_polygon_geometry (hu ε hε) (hX ε hε)).2.2 p hp
  refine ⟨hg.1,hg.2.1,?_,hg.2.2.2⟩
  exact hg.2.2.1.trans ((sub_le_sub_right (hB (mem_image_of_mem X hε)) uIn).trans
    (le_max_right _ _))

end CriticalCollapse.BnChainB
