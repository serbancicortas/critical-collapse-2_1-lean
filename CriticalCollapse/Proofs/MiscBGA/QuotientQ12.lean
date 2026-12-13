module

public import CriticalCollapse.Proofs.MiscBGA.QuotientJoint
public import CriticalCollapse.Proofs.MiscBGA.BackgroundRelative

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology

/-- Graph node GT-CONT-N52, Q1/Q2: the
absolute quotient with the source |u| power weight is jointly continuous,
and its exact trace is the next transverse derivative divided by that
same weight, including both corners. This is a calculus lemma; extraction
of the actual radius/lapse jets from the complete predecessors is separate. -/
theorem gtContN52_jointNormalized {f fV : ℝ × ℝ → ℝ} {a b V0 e : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hV0 : 0 < V0)
    (hfV : ContinuousOn fV (Icc a b ×ˢ Icc 0 V0))
    (hf0 : ∀ u ∈ Icc a b, f (u,0)=0)
    (hd : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun W => f (u,W)) (fV (u,V)) (Icc 0 V0) V) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < p.2 →
        Q p=|f p|/(p.2*|p.1|^e)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=|fV (u,0)|/|u|^e) := by
  obtain ⟨q,hq,hrel,hq0⟩ := gtContN52_jointQuotient hab hV0 hfV hf0 hd
  let clip := fun u : ℝ => min b (max a u)
  have hclip : ∀ u, clip u ∈ Icc a b := fun u =>
    ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
  have hc0 : ∀ u, 0 < |clip u| := fun u =>
    abs_pos.mpr (lt_of_le_of_lt (hclip u).2 hb).ne
  have hc : Continuous clip := by dsimp [clip]; fun_prop
  have hfix : ∀ u ∈ Icc a b, clip u=u := by
    intro u hu
    dsimp only [clip]
    rw [max_eq_right hu.1,min_eq_right hu.2]
  let w := fun p : ℝ × ℝ => |clip p.1|^e
  have hw : Continuous w :=
    ((hc.comp continuous_fst).abs).rpow_const
      (fun p => Or.inl (hc0 p.1).ne')
  have hwp : ∀ p, 0 < w p := fun p => Real.rpow_pos_of_pos (hc0 p.1) e
  refine ⟨fun p => |q p|/w p,hq.abs.div hw (fun p => (hwp p).ne'),?_,?_⟩
  · intro p hp hV
    dsimp only [w]
    rw [hfix p.1 hp.1,hrel p hp hV,abs_div,abs_of_pos hV,div_div]
  · intro u hu
    dsimp only [w]
    rw [hfix u hu,hq0 u hu]

/-- Graph node GT-CONT-N52, BS1: the
exact radius/lapse trace rows give both corner quotients at most one half.
The cutoff is fixed from C,d,delta1,delta2 before epsilon, i and the jets.
No smallness of a quotient is assumed. -/
theorem gtContN52_cornerValues {C d delta1 delta2 : ℝ}
    (hC : 0 ≤ C) (hd12 : delta1 < delta2) (hd2 : delta2 < d+1) :
    ∃ U > 0, U ≤ 1 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ U →
      ∀ i : ℕ, ∀ rTop omegaTop : ℝ,
      |rTop| ≤ C*eps^(((i:ℝ)+2)*(d+1)+1) →
      |omegaTop| ≤ C*eps^(((i:ℝ)+1)*(d+1)) →
      |rTop|/eps^(((i:ℝ)+1)*(d+1)+1+delta1) ≤ 1/2 ∧
      |omegaTop|/eps^((i:ℝ)*(d+1)+delta2) ≤ 1/2 := by
  obtain ⟨U1,hU1,hU11,H1⟩ := bgCepsB1p_uniformCutoff
    (show 0 < C+1 by linarith) (show 0 < d+1-delta1 by linarith)
  obtain ⟨U2,hU2,hU21,H2⟩ := bgCepsB1p_uniformCutoff
    (show 0 < C+1 by linarith) (show 0 < d+1-delta2 by linarith)
  refine ⟨min U1 U2,lt_min hU1 hU2,(min_le_left _ _).trans hU11,?_⟩
  intro eps heps heU i rTop omegaTop hr ho
  have h1 := H1 eps heps (heU.trans (min_le_left _ _))
  have h2 := H2 eps heps (heU.trans (min_le_right _ _))
  have hrq := div_le_div_of_nonneg_right hr
    (Real.rpow_nonneg heps.le (((i:ℝ)+1)*(d+1)+1+delta1))
  have hoq := div_le_div_of_nonneg_right ho
    (Real.rpow_nonneg heps.le ((i:ℝ)*(d+1)+delta2))
  rw [mul_div_assoc,← Real.rpow_sub heps,
    show ((i:ℝ)+2)*(d+1)+1-(((i:ℝ)+1)*(d+1)+1+delta1)=d+1-delta1 by ring] at hrq
  rw [mul_div_assoc,← Real.rpow_sub heps,
    show ((i:ℝ)+1)*(d+1)-((i:ℝ)*(d+1)+delta2)=d+1-delta2 by ring] at hoq
  constructor
  · nlinarith [Real.rpow_nonneg heps.le (d+1-delta1)]
  · nlinarith [Real.rpow_nonneg heps.le (d+1-delta2)]

end CriticalCollapse.MiscBGA
