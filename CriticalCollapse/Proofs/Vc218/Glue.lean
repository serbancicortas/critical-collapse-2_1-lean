module

public import CriticalCollapse.Proofs.C3x213.TopPiece

@[expose] public section
namespace CriticalCollapse.Vc218
open Set Filter Topology LocRi191

/-- Graph node GT-CONT-RM: closed rectangles with a
positive horizontal overlap glue without any transversal derivative premise. -/
theorem gtContRM_glueU {k : ℕ} {Λ a b c d v w : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hvw : v < w)
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hL : IsDoubleNullSolution k Λ (Icc a c ×ˢ Icc v w) ΩL rL φL)
    (hR : IsDoubleNullSolution k Λ (Icc b d ×ˢ Icc v w) ΩR rR φR)
    (heq : EqOn ΩL ΩR (Icc b c ×ˢ Icc v w) ∧
      EqOn rL rR (Icc b c ×ˢ Icc v w) ∧ EqOn φL φR (Icc b c ×ˢ Icc v w)) :
    ∃ Ω r φ : (ℝ × ℝ) → ℝ,
      IsDoubleNullSolution k Λ (Icc a d ×ˢ Icc v w) Ω r φ ∧
      (EqOn Ω ΩL (Icc a c ×ˢ Icc v w) ∧
        EqOn r rL (Icc a c ×ˢ Icc v w) ∧ EqOn φ φL (Icc a c ×ˢ Icc v w)) ∧
      (EqOn Ω ΩR (Icc b d ×ˢ Icc v w) ∧
        EqOn r rR (Icc b d ×ˢ Icc v w) ∧ EqOn φ φR (Icc b d ×ˢ Icc v w)) := by
  classical
  let Ω := fun p : ℝ × ℝ => if b ≤ p.1 then ΩR p else ΩL p
  let r := fun p : ℝ × ℝ => if b ≤ p.1 then rR p else rL p
  let φ := fun p : ℝ × ℝ => if b ≤ p.1 then φR p else φL p
  have heR : EqOn Ω ΩR (Icc b d ×ˢ Icc v w) ∧
      EqOn r rR (Icc b d ×ˢ Icc v w) ∧ EqOn φ φR (Icc b d ×ˢ Icc v w) :=
    ⟨fun p hp => ite_eq_left hp.1.1,fun p hp => ite_eq_left hp.1.1,
      fun p hp => ite_eq_left hp.1.1⟩
  have heL : EqOn Ω ΩL (Icc a c ×ˢ Icc v w) ∧
      EqOn r rL (Icc a c ×ˢ Icc v w) ∧ EqOn φ φL (Icc a c ×ˢ Icc v w) := by
    have hh (p : ℝ × ℝ) (hp : p ∈ Icc a c ×ˢ Icc v w) :
        Ω p = ΩL p ∧ r p = rL p ∧ φ p = φL p := by
      by_cases hb : b ≤ p.1
      · have hq : p ∈ Icc b c ×ˢ Icc v w := ⟨⟨hb,hp.1.2⟩,hp.2⟩
        exact ⟨(ite_eq_left hb).trans (heq.1 hq).symm,
          (ite_eq_left hb).trans (heq.2.1 hq).symm,(ite_eq_left hb).trans (heq.2.2 hq).symm⟩
      · exact ⟨ite_eq_right hb,ite_eq_right hb,ite_eq_right hb⟩
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  refine ⟨Ω,r,φ,?_,heL,heR⟩
  apply doubleNullSolution_of_local_models hL.1
    ((uniqueDiffOn_Icc (hab.trans (hbc.trans hcd))).prod (uniqueDiffOn_Icc hvw))
  intro p hp
  by_cases hb : b < p.1
  · refine ⟨Icc b d ×ˢ Icc v w,ΩR,rR,φR,⟨⟨hb.le,hp.1.2⟩,hp.2⟩,hR,?_,heR⟩
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hb] with q hq
    exact propext ⟨fun h => ⟨⟨hab.le.trans h.1.1,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨hq.le,h.1.2⟩,h.2⟩⟩
  · have hc : p.1 < c := (le_of_not_gt hb).trans_lt hbc
    refine ⟨Icc a c ×ˢ Icc v w,ΩL,rL,φL,⟨⟨hp.1.1,hc.le⟩,hp.2⟩,hL,?_,heL⟩
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hc] with q hq
    exact propext ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hcd.le⟩,h.2⟩,
      fun h => ⟨⟨h.1.1,hq.le⟩,h.2⟩⟩

/-- Graph node GT-CONT-RM: closed rectangles with a
positive vertical overlap glue by equality on their overlap. -/
theorem gtContRM_glueV {k : ℕ} {Λ a b c d v w : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hvw : v < w)
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hL : IsDoubleNullSolution k Λ (Icc v w ×ˢ Icc a c) ΩL rL φL)
    (hR : IsDoubleNullSolution k Λ (Icc v w ×ˢ Icc b d) ΩR rR φR)
    (heq : EqOn ΩL ΩR (Icc v w ×ˢ Icc b c) ∧
      EqOn rL rR (Icc v w ×ˢ Icc b c) ∧ EqOn φL φR (Icc v w ×ˢ Icc b c)) :
    ∃ Ω r φ : (ℝ × ℝ) → ℝ,
      IsDoubleNullSolution k Λ (Icc v w ×ˢ Icc a d) Ω r φ ∧
      (EqOn Ω ΩL (Icc v w ×ˢ Icc a c) ∧
        EqOn r rL (Icc v w ×ˢ Icc a c) ∧ EqOn φ φL (Icc v w ×ˢ Icc a c)) ∧
      (EqOn Ω ΩR (Icc v w ×ˢ Icc b d) ∧
        EqOn r rR (Icc v w ×ˢ Icc b d) ∧ EqOn φ φR (Icc v w ×ˢ Icc b d)) := by
  classical
  let Ω := fun p : ℝ × ℝ => if b ≤ p.2 then ΩR p else ΩL p
  let r := fun p : ℝ × ℝ => if b ≤ p.2 then rR p else rL p
  let φ := fun p : ℝ × ℝ => if b ≤ p.2 then φR p else φL p
  have heR : EqOn Ω ΩR (Icc v w ×ˢ Icc b d) ∧
      EqOn r rR (Icc v w ×ˢ Icc b d) ∧ EqOn φ φR (Icc v w ×ˢ Icc b d) :=
    ⟨fun p hp => ite_eq_left hp.2.1,fun p hp => ite_eq_left hp.2.1,
      fun p hp => ite_eq_left hp.2.1⟩
  have heL : EqOn Ω ΩL (Icc v w ×ˢ Icc a c) ∧
      EqOn r rL (Icc v w ×ˢ Icc a c) ∧ EqOn φ φL (Icc v w ×ˢ Icc a c) := by
    have hh (p : ℝ × ℝ) (hp : p ∈ Icc v w ×ˢ Icc a c) :
        Ω p = ΩL p ∧ r p = rL p ∧ φ p = φL p := by
      by_cases hb : b ≤ p.2
      · have hq : p ∈ Icc v w ×ˢ Icc b c := ⟨hp.1,hb,hp.2.2⟩
        exact ⟨(ite_eq_left hb).trans (heq.1 hq).symm,
          (ite_eq_left hb).trans (heq.2.1 hq).symm,(ite_eq_left hb).trans (heq.2.2 hq).symm⟩
      · exact ⟨ite_eq_right hb,ite_eq_right hb,ite_eq_right hb⟩
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  refine ⟨Ω,r,φ,?_,heL,heR⟩
  apply doubleNullSolution_of_local_models hL.1
    ((uniqueDiffOn_Icc hvw).prod (uniqueDiffOn_Icc (hab.trans (hbc.trans hcd))))
  intro p hp
  by_cases hb : b < p.2
  · refine ⟨Icc v w ×ˢ Icc b d,ΩR,rR,φR,⟨hp.1,hb.le,hp.2.2⟩,hR,?_,heR⟩
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hb] with q hq
    exact propext ⟨fun h => ⟨h.1,hab.le.trans h.2.1,h.2.2⟩,
      fun h => ⟨h.1,hq.le,h.2.2⟩⟩
  · have hc : p.2 < c := (le_of_not_gt hb).trans_lt hbc
    refine ⟨Icc v w ×ˢ Icc a c,ΩL,rL,φL,⟨hp.1,hp.2.1,hc.le⟩,hL,?_,heL⟩
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hc] with q hq
    exact propext ⟨fun h => ⟨h.1,h.2.1,h.2.2.trans hcd.le⟩,
      fun h => ⟨h.1,h.2.1,hq.le⟩⟩

end CriticalCollapse.Vc218
