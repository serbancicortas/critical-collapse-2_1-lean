module

public import CriticalCollapse.Proofs.Boot271.Topology

@[expose] public section
namespace CriticalCollapse.Boot271
open Set Geom LocRi191

/-- Graph node GT-CONT-BOOT: the elementary tau
sweep, parameterized by the continuation criterion. The scalar b encodes
the two non-strict preliminary bounds. All geometric premises are discharged
from GT-CONT-BP in the rectangle and mixed roots. -/
theorem gtContBoot_sweep {K D P P₀ : Set (ℝ × ℝ)} {m : ℕ}
    {τ b : (ℝ × ℝ) → ℝ} {q : Fin m → (ℝ × ℝ) → ℝ}
    (hPc : IsCompact P) (hP : IsBPast K P)
    (hP₀c : IsCompact P₀) (hP₀ : IsBPast K P₀) (hP₀P : P₀ ⊆ P)
    (hP₀D : P₀ ⊆ D) (hD : ∃ O, IsOpen O ∧ D = O ∩ K)
    (hτ : Continuous τ) (hτ0 : ∀ x ∈ P, 0 ≤ τ x)
    (hzD : P ∩ {x | τ x = 0} ⊆ D)
    (hgeo : ∀ t : ℝ, IsBPast K (P ∩ {x | τ x ≤ t}) ∧
      IsCompact (P ∩ {x | τ x ≤ t}) ∧
      (0 ≤ t → P ∩ {x | τ x ≤ t} =
        closure (P ∩ {x | τ x < t}) ∪ (P ∩ {x | τ x = 0})))
    (hb : ContinuousOn b D)
    (hq : ∀ i, ContinuousOn (q i) (D ∩ closure (P \ P₀)))
    (hBS0 : ∀ x ∈ P₀, b x ≤ 0)
    (hBS1 : ∀ i, ∀ x ∈ D ∩ closure (P \ P₀),
      τ x = 0 ∨ x ∈ P₀ → q i x ≤ 1)
    (hBS2 : ∀ G, IsCompact G → IsBPast K G → P₀ ⊆ G → G ⊆ D ∩ P →
      (∀ i, ∀ x ∈ G ∩ closure (P \ P₀), q i x ≤ 1) →
      ∀ i, ∀ x ∈ G ∩ closure (P \ P₀), q i x ≤ 1/2)
    (hBS3 : ∀ G, IsCompact G → IsBPast K G → P₀ ⊆ G → G ⊆ D ∩ P →
      (∀ i, ∀ x ∈ G ∩ closure (P \ P₀), q i x ≤ 1) →
      ∀ x ∈ G ∩ closure (P \ P₀), b x ≤ 0)
    (hcriterion : ∀ G, IsCompact G → IsBPast K G → G ⊆ P →
      (∀ x ∈ D ∩ G, b x ≤ 0) → G ⊆ D) :
    P ⊆ D ∧ ∀ i, ∀ x ∈ closure (P \ P₀), q i x ≤ 1/2 := by
  classical
  let N := closure (P \ P₀)
  let G : ℝ → Set (ℝ × ℝ) := fun t => P₀ ∪ (P ∩ {x | τ x ≤ t})
  obtain ⟨U,hU,hgood⟩ := gtContBoot_goodOpen hD isClosed_closure hq
  have hGP (t : ℝ) : G t ⊆ P := union_subset hP₀P inter_subset_left
  have hGc (t : ℝ) : IsCompact (G t) := hP₀c.union (hgeo t).2.1
  have hGpast (t : ℝ) : IsBPast K (G t) := by
    refine ⟨(hGP t).trans hP.1, ?_⟩
    intro p hp x hx hxp
    exact hp.elim (fun hp => Or.inl (hP₀.2 p hp x hx hxp))
      (fun hp => Or.inr ((hgeo t).1.2 p hp x hx hxp))
  have hG₀D : G 0 ⊆ D := by
    rintro x (hx | ⟨hxP,hxt⟩)
    · exact hP₀D hx
    · exact hzD ⟨hxP,le_antisymm hxt (hτ0 x hxP)⟩
  have hG₀q : ∀ i, ∀ x ∈ G 0 ∩ N, q i x ≤ 1 := by
    intro i x hx
    apply hBS1 i x ⟨hG₀D hx.1,hx.2⟩
    exact hx.1.elim Or.inr (fun h => Or.inl (le_antisymm h.2 (hτ0 x h.1)))
  have hG₀half := hBS2 (G 0) (hGc 0) (hGpast 0) subset_union_left
    (fun x hx => ⟨hG₀D hx,hGP 0 hx⟩) hG₀q
  have hG₀U : G 0 ⊆ U := by
    intro x hx
    apply (hgood x (hP.1 (hGP 0 hx))).mpr
    exact ⟨hG₀D hx,fun hxN i => lt_of_le_of_lt (hG₀half i x ⟨hx,hxN⟩) (by norm_num)⟩
  have hPU : P ⊆ U := by
    by_contra hn
    obtain ⟨p,hp,hmin⟩ := (hPc.diff hU).exists_isMinOn
      (Set.not_subset.mp hn) hτ.continuousOn
    have hearlier : ∀ x ∈ P, τ x < τ p → x ∈ U := by
      intro x hx hxt
      by_contra hxU
      exact (not_lt_of_ge (hmin ⟨hx,hxU⟩)) hxt
    have ht : 0 < τ p := by
      by_contra hnt
      exact hp.2 (hG₀U (Or.inr ⟨hp.1,le_of_not_gt hnt⟩))
    have hP₀U : P₀ ⊆ U := fun x hx => hG₀U (Or.inl hx)
    have hbefore (s : ℝ) (hs : s < τ p) : G s ⊆ U := by
      rintro x (hx | ⟨hxP,hxs⟩)
      · exact hP₀U hx
      · exact hearlier x hxP (lt_of_le_of_lt hxs hs)
    have hbeforeD (s : ℝ) (hs : s < τ p) : G s ⊆ D := fun x hx =>
      ((hgood x (hP.1 (hGP s hx))).mp (hbefore s hs hx)).1
    have hbeforeQ (s : ℝ) (hs : s < τ p) :
        ∀ i, ∀ x ∈ G s ∩ N, q i x ≤ 1 := by
      intro i x hx
      exact le_of_lt (((hgood x (hP.1 (hGP s hx.1))).mp
        (hbefore s hs hx.1)).2 hx.2 i)
    have hbeforeB : ∀ x ∈ P ∩ {x | τ x < τ p}, b x ≤ 0 := by
      intro x hx
      by_cases hx₀ : x ∈ P₀
      · exact hBS0 x hx₀
      · exact hBS3 (G (τ x)) (hGc _) (hGpast _) subset_union_left
          (fun y hy => ⟨hbeforeD _ hx.2 hy,hGP _ hy⟩) (hbeforeQ _ hx.2)
          x ⟨Or.inr ⟨hx.1,show τ x ≤ τ x from le_rfl⟩,subset_closure ⟨hx.1,hx₀⟩⟩
    have hcl (x : ℝ × ℝ) (hx : x ∈ P ∩ {x | τ x ≤ τ p}) :
        x ∈ closure (P ∩ {x | τ x < τ p}) := by
      rw [(hgeo (τ p)).2.2 ht.le] at hx
      exact hx.elim id (fun h => subset_closure ⟨h.1,by
        show τ x < τ p
        have hz : τ x = 0 := h.2
        rw [hz]
        exact ht⟩)
    have hstrictD : P ∩ {x | τ x < τ p} ⊆ D := fun x hx =>
      ((hgood x (hP.1 hx.1)).mp (hearlier x hx.1 hx.2)).1
    have hGtD : G (τ p) ⊆ D := by
      apply hcriterion _ (hGc _) (hGpast _) (hGP _)
      rintro x ⟨hxD,hxG⟩
      rcases hxG with hx₀ | hx
      · exact hBS0 x hx₀
      · exact ContinuousWithinAt.closure_le (hcl x hx)
          ((hb x hxD).mono hstrictD) continuousWithinAt_const hbeforeB
    have hGtQ : ∀ i, ∀ x ∈ G (τ p) ∩ N, q i x ≤ 1 := by
      intro i x hx
      by_cases hx₀ : x ∈ P₀
      · exact hBS1 i x ⟨hGtD hx.1,hx.2⟩ (Or.inr hx₀)
      · have hxsub : x ∈ closure (P₀ᶜ ∩ (P ∩ {x | τ x < τ p})) :=
          hP₀c.isClosed.isOpen_compl.inter_closure ⟨hx₀,hcl x (hx.1.resolve_left hx₀)⟩
        have hs : P₀ᶜ ∩ (P ∩ {x | τ x < τ p}) ⊆ D ∩ N := by
          rintro y ⟨hy₀,hy⟩
          exact ⟨hstrictD hy,subset_closure ⟨hy.1,hy₀⟩⟩
        exact ContinuousWithinAt.closure_le hxsub
          ((hq i x ⟨hGtD hx.1,hx.2⟩).mono hs) continuousWithinAt_const
          (fun y hy => le_of_lt (((hgood y (hP.1 hy.2.1)).mp
            (hearlier y hy.2.1 hy.2.2)).2 (hs hy).2 i))
    have hhalf := hBS2 (G (τ p)) (hGc _) (hGpast _) subset_union_left
      (fun x hx => ⟨hGtD hx,hGP _ hx⟩) hGtQ
    have hpG : p ∈ G (τ p) := Or.inr ⟨hp.1,show τ p ≤ τ p from le_rfl⟩
    exact hp.2 ((hgood p (hP.1 hp.1)).mpr ⟨hGtD hpG,
      fun hpN i => lt_of_le_of_lt (hhalf i p ⟨hpG,hpN⟩) (by norm_num)⟩)
  have hPD : P ⊆ D := fun x hx => ((hgood x (hP.1 hx)).mp (hPU hx)).1
  have hNP : N ⊆ P := closure_minimal sdiff_subset hPc.isClosed
  refine ⟨hPD,fun i x hx => ?_⟩
  exact hBS2 P hPc hP hP₀P (fun y hy => ⟨hPD hy,hy⟩)
    (fun j y hy => le_of_lt (((hgood y (hP.1 hy.1)).mp (hPU hy.1)).2 hy.2 j))
    i x ⟨hNP hx,hx⟩

end CriticalCollapse.Boot271
