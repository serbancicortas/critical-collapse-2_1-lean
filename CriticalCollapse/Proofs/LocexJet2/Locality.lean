module

public import CriticalCollapse.Proofs.LocexJet2.HalfDomain

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Filter Topology Loc4 Loc4b LocexLean

/-- Graph node LOCEX-JET: restriction to an
open neighbourhood preserves any directional within-domain derivative. -/
theorem locexJet_dirD_inter_open {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (e : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    EqOn (dirD (D ∩ U) e f) (dirD D e f) (D ∩ U) := by
  intro p hp
  simp only [dirD, fderivWithin_inter (hU.mem_nhds hp.2)]

/-- Graph node LOCEX-JET: all iterated
radial derivatives are local in the relative domain, with no added smoothness premise. -/
theorem locexJet_iterU_inter_open {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (n : ℕ) (f : ℝ × ℝ → ℝ) :
    EqOn ((partialU (D ∩ U))^[n] f) ((partialU D)^[n] f) (D ∩ U) := by
  induction n with
  | zero => intro p hp; rfl
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (partialU_congr ih hp).trans
      (locexJet_dirD_inter_open hU (1,0) ((partialU D)^[n] f) hp)

/-- Graph node LOCEX-JET: arbitrary two
successive directional derivatives agree on a relatively open restriction. -/
theorem locexJet_two_inter_open {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (e v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    EqOn (dirD (D ∩ U) e (dirD (D ∩ U) v f))
      (dirD D e (dirD D v f)) (D ∩ U) := by
  intro p hp
  have he := locexJet_dirD_inter_open (D := D) hU v f
  have hc : dirD (D ∩ U) e (dirD (D ∩ U) v f) p =
      dirD (D ∩ U) e (dirD D v f) p := by
    simp only [dirD, fderivWithin_congr' he hp]
  exact hc.trans (locexJet_dirD_inter_open hU e (dirD D v f) hp)

/-- Graph node LOCEX-JET: a temporal
centre derivative is unchanged by restricting the centre interval to an open subinterval. -/
theorem locexJet_deriv_inter_open {I J : Set ℝ} (hJ : IsOpen J)
    (f : ℝ → ℝ) : EqOn (derivWithin f (I ∩ J)) (derivWithin f I) (I ∩ J) := by
  intro t ht
  exact derivWithin_inter (hJ.mem_nhds ht.2)

/-- Graph node LOCEX-JET: two temporal
derivatives also agree after relatively open restriction of the centre interval. -/
theorem locexJet_second_inter_open {I J : Set ℝ} (hJ : IsOpen J)
    (f : ℝ → ℝ) : EqOn (derivWithin (derivWithin f (I ∩ J)) (I ∩ J))
      (derivWithin (derivWithin f I) I) (I ∩ J) := by
  intro t ht
  rw [derivWithin_congr (locexJet_deriv_inter_open hJ f)
    (locexJet_deriv_inter_open hJ f ht)]
  exact derivWithin_inter (hJ.mem_nhds ht.2)

end CriticalCollapse.LocexJet2
