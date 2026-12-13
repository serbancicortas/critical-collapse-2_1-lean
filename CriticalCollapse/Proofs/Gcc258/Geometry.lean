module

public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Filter Topology

/-- and L.313: the mixed collar, intersected with
its ambient mixed domain. -/
def mixedCollar (u₁ uS X₂ δ a : ℝ) : Set (ℝ × ℝ) :=
  Geom.kM u₁ uS X₂ ∩ {p | p.2-p.1 < δ ∨ uS-a < p.1}

/-- Graph node GT-CONT-C: the collar is
relatively open, backward past, and contains every centre and cone datum. -/
theorem gtContC_collarGeometry {u₁ uS X₂ δ a : ℝ}
    (hu : u₁ ≤ uS) (hX : uS ≤ X₂) (hδ : 0 < δ) (ha : 0 < a) :
    (∃ O, IsOpen O ∧ mixedCollar u₁ uS X₂ δ a = O ∩ Geom.kM u₁ uS X₂) ∧
    Geom.IsBPast (Geom.kM u₁ uS X₂) (mixedCollar u₁ uS X₂ δ a) ∧
    Geom.dataM u₁ uS X₂ ⊆ mixedCollar u₁ uS X₂ δ a := by
  refine ⟨⟨_, (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const).union
    (isOpen_lt continuous_const continuous_fst), inter_comm _ _⟩, ⟨fun _ hp => hp.1, ?_⟩, ?_⟩
  · intro p hp q hq hqp
    refine ⟨hq, ?_⟩
    rcases hp.2 with hh | hh
    · exact Or.inl (by have := hqp.1; have := hqp.2; linarith)
    · exact Or.inr (hh.trans_le hqp.1)
  · intro p hp
    rcases hp with hp | hp
    · exact ⟨⟨hp.2.1,hp.2.2,hp.1.le,hp.1 ▸ hp.2.2.trans hX⟩,
        Or.inl (by rw [hp.1]; simpa using hδ)⟩
    · have he : p.1 = uS := hp.1
      exact ⟨⟨he ▸ hu, he.le, he ▸ hp.2.1, hp.2.2⟩,
        Or.inr (by rw [he]; linarith)⟩

/-- Graph node GT-CONT-C, bounds step: the
closure of the half-width collar is compact and lies in the original collar. -/
theorem gtContC_halfClosure {u₁ uS X₂ δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    IsCompact (closure (mixedCollar u₁ uS X₂ (δ/2) (a/2))) ∧
      closure (mixedCollar u₁ uS X₂ (δ/2) (a/2)) ⊆ mixedCollar u₁ uS X₂ δ a := by
  let H : Set (ℝ × ℝ) := {p | p.2-p.1 ≤ δ/2 ∨ uS-a/2 ≤ p.1}
  have hH : IsClosed H := (isClosed_le (continuous_snd.sub continuous_fst) continuous_const).union
    (isClosed_le continuous_const continuous_fst)
  have hK : closure (mixedCollar u₁ uS X₂ (δ/2) (a/2)) ⊆ Geom.kM u₁ uS X₂ :=
    closure_minimal (fun _ hp => hp.1) (Geom.isClosed_kM _ _ _)
  have hh : closure (mixedCollar u₁ uS X₂ (δ/2) (a/2)) ⊆ H :=
    closure_minimal (fun _ hp => hp.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)) hH
  refine ⟨(Geom.isCompact_kM _ _ _).of_isClosed_subset isClosed_closure hK, ?_⟩
  intro p hp
  exact ⟨hK hp, (hh hp).elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))⟩

/-- Graph node GT-CONT-C, step 4: the closed
centre triangles, corner domain and cone strip cover the collar by relative
neighbourhoods, including the outer edges of K_M. -/
theorem gtContC_pieceCover {u₁ uS X₂ η δ a uA : ℝ}
    (_hη : 0 < η) (hδ : 0 < δ) (hδη : 2*δ ≤ η)
    (_ha : 0 < a) (haη : a ≤ η/2) (haA : uS-a = uA) :
    ∀ p ∈ mixedCollar u₁ uS X₂ δ a,
      (p ∈ Geom.kM (uS-η) uS (uS+η) ∧
        Geom.kM (uS-η) uS (uS+η) ∈ 𝓝[mixedCollar u₁ uS X₂ δ a] p) ∨
      (p ∈ Icc uA uS ×ˢ Icc (uS+η/2) X₂ ∧
        Icc uA uS ×ˢ Icc (uS+η/2) X₂ ∈ 𝓝[mixedCollar u₁ uS X₂ δ a] p) ∨
      ∃ α β : ℝ, u₁ ≤ α ∧ α < β ∧ β ≤ uS ∧ β-α ≤ 2*δ ∧
        p ∈ CentreExt.centreTriangle α β ∧
        CentreExt.centreTriangle α β ∈ 𝓝[mixedCollar u₁ uS X₂ δ a] p := by
  intro p hp
  have corner (hu : uS-η < p.1) (hv : p.2 < uS+η) :
      p ∈ Geom.kM (uS-η) uS (uS+η) ∧
        Geom.kM (uS-η) uS (uS+η) ∈ 𝓝[mixedCollar u₁ uS X₂ δ a] p := by
    refine ⟨⟨hu.le,hp.1.2.1,hp.1.2.2.1,hv.le⟩,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds (x := p) hu),
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds (x := p) hv)]
      with q hq hqu hqv
    exact ⟨hqu.le,hq.1.2.1,hq.1.2.2.1,hqv.le⟩
  rcases hp.2 with hτ | hu
  · by_cases hv : uS-δ < p.2
    · exact Or.inl (corner (by linarith) (by linarith [hp.1.2.1]))
    · have hvs : p.2 < uS := by linarith
      let α := max u₁ (p.1-δ/2)
      let β := min (α+2*δ) uS
      have hαu : α ≤ p.1 := max_le hp.1.1 (by linarith)
      have hα1 : u₁ ≤ α := le_max_left _ _
      have hα2 : p.1-δ/2 ≤ α := le_max_right _ _
      have hvβ : p.2 < β := lt_min (by linarith) hvs
      have hαβ : α < β := (hαu.trans hp.1.2.2.1).trans_lt hvβ
      refine Or.inr (Or.inr ⟨α,β,hα1,hαβ,min_le_right _ _,?_,
        ⟨hαu,hp.1.2.2.1,hvβ.le⟩,?_⟩)
      · have := min_le_left (α+2*δ) uS
        dsimp only [β]
        linarith
      · by_cases he : α = u₁
        · filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds (x := p) hvβ)]
            with q hq hqv
          exact ⟨he ▸ hq.1.1,hq.1.2.2.1,hqv.le⟩
        · have huα : α < p.1 := by
            apply max_lt
            · exact lt_of_le_of_ne hp.1.1 (by
                intro heq
                apply he
                dsimp [α]
                rw [← heq,max_eq_left (by linarith)])
            · linarith
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds (x := p) huα),
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds (x := p) hvβ)]
            with q hq hqu hqv
          exact ⟨hqu.le,hq.1.2.2.1,hqv.le⟩
  · by_cases hv : p.2 < uS+η
    · exact Or.inl (corner (by linarith) hv)
    · have huA : uA < p.1 := by rw [← haA]; exact hu
      have hvB : uS+η/2 < p.2 := by linarith
      refine Or.inr (Or.inl ⟨⟨⟨huA.le,hp.1.2.1⟩,hvB.le,hp.1.2.2.2⟩,?_⟩)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds (x := p) huA),
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds (x := p) hvB)]
        with q hq hqu hqv
      exact ⟨⟨hqu.le,hq.1.2.1⟩,hqv.le,hq.1.2.2.2⟩

end CriticalCollapse.Gcc258
