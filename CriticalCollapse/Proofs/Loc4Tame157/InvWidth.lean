module

public import CriticalCollapse.Proofs.Loc4Tame157.Regularity
public import CriticalCollapse.Proofs.Loc4Tame157.Norms
public import CriticalCollapse.Proofs.Loc4Tame157.Combinatorics

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Abel Loc4 Loc4b GtCt14 Flat

/-- The source high-order ball B_K, with the landed
M and M_j recursion and within-domain C^(K+1) × C^K × C^K regularity. -/
def highOrderBall (Λ t₀ δ : ℝ) (κ : ℕ → ℝ) (F : ℝ → ℝ) (K : ℕ) : Set Triple :=
  {X | X ∈ gtCt14Ball Λ t₀ δ F (bigM Λ κ) ∧
    ContDiffOn ℝ (K + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ K X.2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ K X.2.2 (deltaJ t₀ δ) ∧
    ∀ j, 3 ≤ j → j ≤ K → topTripleNorm j (deltaJ t₀ δ) X ≤ MSeq Λ κ j}

/-- Graph node LOC4-INV, contract obstruction ( versus
L.59): at zero width the within-domain derivative of every field vanishes,
so the required centre jet r_ρ=1 makes the source ball empty. -/
theorem loc4Inv_zeroWidth_ball_empty (Λ t₀ M : ℝ) (F : ℝ → ℝ) :
    gtCt14Ball Λ t₀ 0 F M = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro X hX
  have hp : ((0 : ℝ), t₀) ∈ deltaJ t₀ 0 := by simp [deltaJ]
  have he : deltaJ t₀ 0 \ {((0 : ℝ), t₀)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h1 := hp.1.1
    have h2 := hp.1.2.1
    have h3 := hp.1.2.2.1
    have h4 := hp.1.2.2.2
    apply hp.2
    apply Prod.ext <;> dsimp <;> linarith
  have ha : ¬ AccPt ((0 : ℝ), t₀) (Filter.principal (deltaJ t₀ 0)) := by
    rw [accPt_principal_iff_nhdsWithin]
    simp [he]
  have hz : partialU (deltaJ t₀ 0) X.1 (0, t₀) = 0 := by
    simp [partialU, fderivWithin_zero_of_not_accPt ha]
  have hone := (hX.2.1 t₀ hp).2.1
  rw [hz] at hone
  norm_num at hone

/-- Graph node LOC4-INV#constants: the listed
cutoff is strictly positive at K=3, Λ=-1 and κ_j=1; thus its upper-bound
condition alone does permit the zero-width counterexample. -/
theorem loc4Inv_zeroWidth_cutoff :
    0 < deltaUpTo GtCt14.delta14 (-1) (fun _ => 1) 3 := by
  have hd : 0 < GtCt14.delta14 12 := (delta14_properties (M := 12) (by norm_num) le_rfl).1
  have hb : (0 : ℝ) < (bConst 3 : ℝ) := bConst_pos 3
  have hbase : 0 < delta2 GtCt14.delta14 (-1) (fun _ => 1) := by
    unfold delta2
    norm_num only [bigM, abs_neg, abs_one, one_pow]
    apply lt_min (by norm_num)
    apply lt_min hd
    positivity
  change 0 < min (deltaUpTo GtCt14.delta14 (-1) (fun _ => 1) 2)
    (deltaSeq (-1) (fun _ => 1) 3)
  apply lt_min hbase
  unfold deltaSeq
  have hL : 0 < LSeq (-1) (fun _ => 1) (3 - 1) := by norm_num [LSeq, L2, bigM]
  positivity

/-- Graph node LOC4-INV, exact failed starting-membership clause
: the source starting point cannot lie in the zero-width ball. -/
theorem loc4Inv_zeroWidth_start_not_mem (Λ t₀ : ℝ) (κ : ℕ → ℝ) (F : ℝ → ℝ) :
    X0 Λ F t₀ 0 ∉ gtCt14Ball Λ t₀ 0 F (bigM Λ κ) := by
  rw [loc4Inv_zeroWidth_ball_empty]
  exact Set.notMem_empty _

/-- Graph node LOC4-INV, counterexample to the literal node hypothesis list
: Λ=-1, F=0, κ_j=1,
K=3 and δ=0 satisfy all listed data and cutoff hypotheses, while the required
starting membership fails. The omitted premise is 0<δ from. -/
theorem loc4Inv_zeroWidth_counterexample :
    (-1 : ℝ) < 0 ∧
    ContDiffOn ℝ 3 (fun _ : ℝ => (0 : ℝ)) (Icc 0 (0 + 0)) ∧
    Monotone (fun _ : ℕ => (1 : ℝ)) ∧
    (∀ j : ℕ, max 1 (flatIntervalCmNorm 0 0 j (fun _ => 0)).toReal ≤ (1 : ℝ)) ∧
    (0 : ℝ) ≤ deltaUpTo GtCt14.delta14 (-1) (fun _ => 1) 3 ∧
    X0 (-1) (fun _ => 0) 0 0 ∉ highOrderBall (-1) 0 0 (fun _ => 1) (fun _ => 0) 3 := by
  refine ⟨by norm_num, contDiffOn_const, monotone_const, ?_, loc4Inv_zeroWidth_cutoff.le, ?_⟩
  · intro j
    simp [flatIntervalCmNorm, flatIntervalOrderSemi]
  · intro h
    exact loc4Inv_zeroWidth_start_not_mem (-1) 0 (fun _ => 1) (fun _ => 0) h.1

end CriticalCollapse.Loc4Tame157
