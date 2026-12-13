module

public import CriticalCollapse.Proofs.Gcc258.Geometry

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Filter Topology Geom Gcc258

/--: the new strip portion Q-prime-circle, clipped to
its ambient chart. The upper xi boundary is retained at the outer chart edge. -/
def slabPatch (K : Set (ℝ × ℝ)) (l t b h X₂ : ℝ) : Set (ℝ × ℝ) :=
  K ∩ {p | l < p.1 ∧ p.1 ≤ t ∧ b ≤ p.2 ∧ (p.2 < h ∨ h = X₂)}

/-- Graph node GT-CONT-SLAB, new-development step:
if the two incoming boundaries of the patch lie in an already relatively
open development, adjoining the patch preserves relative openness. -/
theorem gtContSlab_relativeOpen {K D : Set (ℝ × ℝ)} {l t b h X₂ : ℝ}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ K)
    (hside : ∀ p ∈ slabPatch K l t b h X₂,
      p.1 = t ∨ p.2 = b → p ∈ D) :
    ∃ O, IsOpen O ∧ D ∪ slabPatch K l t b h X₂ = O ∩ K := by
  obtain ⟨O,hO,rfl⟩ := hD
  let W : Set (ℝ × ℝ) := {p | l < p.1 ∧ p.1 < t ∧ b < p.2 ∧ (p.2 < h ∨ h = X₂)}
  have hW : IsOpen W := by
    have hv : IsOpen {p : ℝ × ℝ | p.2 < h ∨ h = X₂} := by
      by_cases he : h = X₂
      · simp [he]
      · simpa [he] using (isOpen_lt continuous_snd continuous_const :
          IsOpen {p : ℝ × ℝ | p.2 < h})
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter hv))
  refine ⟨O ∪ W,hO.union hW,?_⟩
  ext p
  constructor
  · rintro (hp | hp)
    · exact ⟨Or.inl hp.1,hp.2⟩
    · by_cases ht : p.1 = t
      · exact ⟨Or.inl (hside p hp (Or.inl ht)).1,hp.1⟩
      by_cases hb : p.2 = b
      · exact ⟨Or.inl (hside p hp (Or.inr hb)).1,hp.1⟩
      exact ⟨Or.inr ⟨hp.2.1,lt_of_le_of_ne hp.2.2.1 ht,
        lt_of_le_of_ne hp.2.2.2.1 (Ne.symm hb),hp.2.2.2.2⟩,hp.1⟩
  · rintro ⟨hp,hK⟩
    rcases hp with hp | hp
    · exact Or.inl ⟨hp,hK⟩
    · exact Or.inr ⟨hK,hp.1,hp.2.1.le,hp.2.2.1.le,hp.2.2.2⟩

/-- Graph node GT-CONT-SLAB, mixed reductions:
the near-cone case is already in the collar; otherwise every new point
either lies near the centre or has a known future-u lift above the bottom edge.
No constant here depends on the slice parameter s. -/
theorem gtContSlab_mixedReduction {u₁ uS X₂ δ aN a s : ℝ}
    {P D : Set (ℝ × ℝ)} (hP : IsBPast (kM u₁ uS X₂) P)
    (_hδ : 0 < δ) (ha : 0 < a) (haδ : a ≤ δ/8) (haN : a ≤ aN/2)
    (hcol : mixedCollar u₁ uS X₂ δ aN ⊆ D)
    (hknown : P ∩ {p | s < p.1} ⊆ D) :
    (uS-aN/2 < s → P ∩ {p | s-a/2 < p.1} ⊆ D) ∧
    (s ≤ uS-aN/2 → ∀ p ∈ P ∩ {p | s-a/2 < p.1},
      p ∈ D ∨
        (p.1 ≤ s ∧ s+a/2 < uS ∧ s+a/2+δ/4 < p.2 ∧
          (s+a/2,p.2) ∈ P ∩ D)) := by
  constructor
  · intro hs p hp
    apply hcol
    refine ⟨hP.1 hp.1,Or.inr ?_⟩
    have hu : s-a/2 < p.1 := hp.2
    linarith
  · intro hs p hp
    by_cases hps : s < p.1
    · exact Or.inl (hknown ⟨hp.1,hps⟩)
    have hpu : p.1 ≤ s := le_of_not_gt hps
    by_cases hτ : p.2-p.1 < δ/2
    · exact Or.inl (hcol ⟨hP.1 hp.1,Or.inl (by linarith)⟩)
    have hpK := hP.1 hp.1
    have hu : s-a/2 < p.1 := hp.2
    have ht : s+a/2 < uS := by linarith
    have hb : s+a/2+δ/4 < p.2 := by linarith
    have hlift : (s+a/2,p.2) ∈ P :=
      hP.2 p hp.1 (s+a/2,p.2)
        ⟨by dsimp; linarith [hpK.1],ht.le,by dsimp; linarith,hpK.2.2.2⟩
        ⟨by dsimp; linarith,le_rfl⟩
    exact Or.inr ⟨hpu,ht,hb,hlift,hknown ⟨hlift,by dsimp; linarith⟩⟩

/-- Graph node GT-CONT-SLAB, compact slice:
a nonempty xi fibre of compact P has a highest point, and backward
pastness fills the whole vertical data edge beneath it. -/
theorem gtContSlab_topSlice {K P : Set (ℝ × ℝ)} {t : ℝ}
    (hPc : IsCompact P) (hP : IsBPast K P)
    (hne : ∃ v, (t,v) ∈ P) :
    ∃ vtop, (t,vtop) ∈ P ∧ (∀ v, (t,v) ∈ P → v ≤ vtop) ∧
      ∀ v ≤ vtop, (t,v) ∈ K → (t,v) ∈ P := by
  let S := P ∩ {p | p.1 = t}
  have hS : IsCompact S := hPc.inter_right (isClosed_eq continuous_fst continuous_const)
  have hn : S.Nonempty := by
    obtain ⟨v,hv⟩ := hne
    exact ⟨(t,v),hv,rfl⟩
  obtain ⟨p,hp,hmax⟩ := hS.exists_isMaxOn hn continuous_snd.continuousOn
  have he : p.1 = t := hp.2
  have hpP : (t,p.2) ∈ P := by simpa only [← he,Prod.mk.eta] using hp.1
  refine ⟨p.2,hpP,fun v hv => hmax ⟨hv,rfl⟩,?_⟩
  intro v hv hK
  exact hP.2 (t,p.2) hpP (t,v) hK ⟨le_rfl,hv⟩

/-- Graph node GT-CONT-SLAB, mixed b-past check:
adjoining the strip patch preserves backward pastness, using precisely
the four source cases. The vertical edge and the collar are already known. -/
theorem gtContSlab_mixedPast {u₁ uS X₂ δ aN l t b h : ℝ}
    {D : Set (ℝ × ℝ)}
    (hD : IsBPast (kM u₁ uS X₂) D)
    (hcol : mixedCollar u₁ uS X₂ δ aN ⊆ D)
    (ht : t ≤ uS) (hwidth : b-l ≤ δ)
    (hedge : ∀ v, b ≤ v → v ≤ X₂ → (v < h ∨ h = X₂) →
      (t,v) ∈ kM u₁ uS X₂ → (t,v) ∈ D) :
    IsBPast (kM u₁ uS X₂) (D ∪ slabPatch (kM u₁ uS X₂) l t b h X₂) := by
  refine ⟨fun p hp => hp.elim (fun h => hD.1 h) (fun h => h.1),?_⟩
  intro p hp q hq hqp
  rcases hp with hp | hp
  · exact Or.inl (hD.2 p hp q hq hqp)
  have hqlo : l < q.1 := hp.2.1.trans_le hqp.1
  have hqh : q.2 < h ∨ h = X₂ :=
    hp.2.2.2.2.elim (fun hv => Or.inl (hqp.2.trans_lt hv)) Or.inr
  by_cases hqt : q.1 ≤ t
  · by_cases hqb : b ≤ q.2
    · exact Or.inr ⟨hq,hqlo,hqt,hqb,hqh⟩
    · exact Or.inl (hcol ⟨hq,Or.inl (by
        have : q.2 < b := lt_of_not_ge hqb
        linarith)⟩)
  · by_cases hqb : b ≤ q.2
    · have htK : (t,q.2) ∈ kM u₁ uS X₂ :=
        ⟨by have := hp.1.1; have := hp.2.2.1; dsimp at *; linarith,
          ht,
          (le_of_not_ge hqt).trans hq.2.2.1,hq.2.2.2⟩
      exact Or.inl (hD.2 _ (hedge q.2 hqb hq.2.2.2 hqh htK) q hq
        ⟨(le_of_not_ge hqt),le_rfl⟩)
    · exact Or.inl (hcol ⟨hq,Or.inl (by
        have : q.2 < b := lt_of_not_ge hqb
        linarith)⟩)

/-- Graph node GT-CONT-SLAB, rectangle b-past check:
the bottom side is prescribed data and the vertical side is in the old
backward development; these give backward pastness of the enlarged domain. -/
theorem gtContSlab_rectanglePast {u₁ u₂ v₁ v₂ l t h : ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsBPast (kR u₁ u₂ v₁ v₂) D)
    (_ht : t ≤ u₂)
    (_hB : ∀ u ∈ Icc u₁ u₂, (u,v₁) ∈ D)
    (hL : ∀ v ∈ Icc v₁ v₂, (v < h ∨ h = v₂) → (t,v) ∈ D) :
    IsBPast (kR u₁ u₂ v₁ v₂)
      (D ∪ slabPatch (kR u₁ u₂ v₁ v₂) l t v₁ h v₂) := by
  refine ⟨fun p hp => hp.elim (fun hp => hD.1 hp) (fun hp => hp.1),?_⟩
  intro p hp q hq hqp
  rcases hp with hp | hp
  · exact Or.inl (hD.2 p hp q hq hqp)
  have hqh : q.2 < h ∨ h = v₂ :=
    hp.2.2.2.2.elim (fun hh => Or.inl (hqp.2.trans_lt hh)) Or.inr
  by_cases hqt : q.1 ≤ t
  · exact Or.inr ⟨hq,hp.2.1.trans_le hqp.1,hqt,hq.2.1,hqh⟩
  · have htlo : u₁ ≤ t := hp.1.1.1.trans hp.2.2.1
    exact Or.inl (hD.2 (t,q.2) (hL q.2 hq.2 hqh) q hq
      ⟨le_of_not_ge hqt,le_rfl⟩)

end CriticalCollapse.Slab266
