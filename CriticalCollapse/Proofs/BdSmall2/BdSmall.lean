module

public import CriticalCollapse.Proofs.Elem.BN01
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace CriticalCollapse
namespace BdSmall2

open Filter Topology Asymptotics Set

/-- Graph node BD-SMALL: for `p > 0` and `M ≥ 1`,
the cutoff `|u_eps| = 2^(-1/eps)` obeys `M |u_eps|^p ≤ eps` on some interval
`(0, eps_bar]`, with `eps_bar` depending only on `p` and `M`. -/
theorem bdSmall_existsCutoff {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    ∃ epsBar : ℝ, 0 < epsBar ∧ epsBar ≤ 1 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBar →
        M * |Elem.uEps eps| ^ p ≤ eps := by
  have hsmall := (Elem.bn01_rpow_isLittleO hp).def (c := 1 / M) (by positivity)
  have hset : {eps : ℝ | ‖|Elem.uEps eps| ^ p‖ ≤ (1 / M) * ‖eps‖} ∈
      𝓝[Set.Ioi 0] 0 := hsmall
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhdsWithin_iff.mp hset
  let epsBar := min (d / 2) 1
  have hbarpos : 0 < epsBar := by
    dsimp [epsBar]
    positivity
  refine ⟨epsBar, hbarpos, ?_, ?_⟩
  · dsimp [epsBar]
    exact min_le_right _ _
  · intro eps heps hepsbar
    have hdist : dist eps 0 < d := by
      rw [Real.dist_eq]
      simp only [sub_zero, abs_of_pos heps]
      have hhalf : eps ≤ d / 2 := by
        dsimp [epsBar] at hepsbar
        exact le_trans hepsbar (min_le_left _ _)
      linarith
    have hineq : ‖|Elem.uEps eps| ^ p‖ ≤ (1 / M) * ‖eps‖ := by
      exact hball ⟨hdist, heps⟩
    have hpow : 0 ≤ |Elem.uEps eps| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_of_nonneg hpow, Real.norm_of_nonneg heps.le] at hineq
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    calc
      M * |Elem.uEps eps| ^ p ≤ M * ((1 / M) * eps) :=
        mul_le_mul_of_nonneg_left hineq hMpos.le
      _ = eps := by field_simp

/--: the set of all `eps₀ ∈ (0,1]` such that
`M * 2^(-p/eps) ≤ eps` for every `eps ∈ (0,eps₀]`. -/
def admissibleCutoffs (p M : ℝ) : Set ℝ :=
  {eps₀ | 0 < eps₀ ∧ eps₀ ≤ 1 ∧
    ∀ eps : ℝ, 0 < eps → eps ≤ eps₀ → M * (2 : ℝ) ^ (-(p / eps)) ≤ eps}

/--: the source-defined cutoff is exactly the supremum
of all admissible cutoffs, with dependence on `(p,M)` only. -/
noncomputable def epsBarSup (p M : ℝ) : ℝ := sSup (admissibleCutoffs p M)

/-- Graph node BD-SMALL: admissible cutoffs exist. -/
theorem bdSmall_admissible_nonempty {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    (admissibleCutoffs p M).Nonempty := by
  obtain ⟨b, hb, hb1, hbound⟩ := bdSmall_existsCutoff hp hM
  refine ⟨b, hb, hb1, ?_⟩
  intro eps heps hepsb
  simpa only [Elem.bn01_abs_rpow] using hbound eps heps hepsb

/-- Graph node BD-SMALL: admissible cutoffs are bounded by 1. -/
theorem bdSmall_admissible_bddAbove (p M : ℝ) : BddAbove (admissibleCutoffs p M) :=
  ⟨1, fun _ hx => hx.2.1⟩

/-- Graph node BD-SMALL: admissibility persists on
smaller positive cutoff intervals. -/
theorem bdSmall_admissible_downward {p M a b : ℝ}
    (ha : a ∈ admissibleCutoffs p M) (hb : 0 < b) (hba : b ≤ a) :
    b ∈ admissibleCutoffs p M :=
  ⟨hb, hba.trans ha.2.1, fun eps heps hepsb => ha.2.2 eps heps (hepsb.trans hba)⟩

/-- Graph node BD-SMALL: the exact supremum cutoff
is positive and at most 1. -/
theorem bdSmall_epsBarSup_bounds {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    0 < epsBarSup p M ∧ epsBarSup p M ≤ 1 := by
  have hne := bdSmall_admissible_nonempty hp hM
  obtain ⟨b, hb⟩ := hne
  exact ⟨hb.1.trans_le (le_csSup (bdSmall_admissible_bddAbove p M) hb),
    csSup_le ⟨b, hb⟩ (fun _ hx => hx.2.1)⟩

/-- Graph node BD-SMALL: the defining inequality
holds at the supremum endpoint, by continuity of `eps ↦ 2^(-p/eps)`. -/
theorem bdSmall_epsBarSup_endpoint {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    M * (2 : ℝ) ^ (-(p / epsBarSup p M)) ≤ epsBarSup p M := by
  have hpos := (bdSmall_epsBarSup_bounds hp hM).1
  have hcont : ContinuousAt (fun eps : ℝ => M * (2 : ℝ) ^ (-(p / eps)))
      (epsBarSup p M) := by
    exact continuousAt_const.mul
      ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
        ((continuousAt_const.div continuousAt_id hpos.ne').neg))
  have hclosure : epsBarSup p M ∈ closure (admissibleCutoffs p M) :=
    csSup_mem_closure (bdSmall_admissible_nonempty hp hM)
      (bdSmall_admissible_bddAbove p M)
  exact ContinuousWithinAt.closure_le hclosure hcont.continuousWithinAt
    continuousWithinAt_id (fun eps heps => heps.2.2 eps heps.1 le_rfl)

/-- Graph node BD-SMALL: the supremum is itself
admissible, including its endpoint. Below it use the downward interval property;
at it use continuity. -/
theorem bdSmall_epsBarSup_mem {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    epsBarSup p M ∈ admissibleCutoffs p M := by
  obtain ⟨hpos, hle1⟩ := bdSmall_epsBarSup_bounds hp hM
  refine ⟨hpos, hle1, ?_⟩
  intro eps heps hepsbar
  rcases hepsbar.lt_or_eq with hlt | heq
  · obtain ⟨b, hb, hepsb⟩ :=
      exists_lt_of_lt_csSup (bdSmall_admissible_nonempty hp hM) hlt
    exact hb.2.2 eps heps hepsb.le
  · subst eps
    exact bdSmall_epsBarSup_endpoint hp hM

/-- Graph node BD-SMALL: the source-defined
supremum is the greatest admissible cutoff. -/
theorem bdSmall_epsBarSup_isGreatest {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    IsGreatest (admissibleCutoffs p M) (epsBarSup p M) :=
  ⟨bdSmall_epsBarSup_mem hp hM,
    fun _ hb => le_csSup (bdSmall_admissible_bddAbove p M) hb⟩

/-- Graph node BD-SMALL, exact source form:
`epsBarSup p M` is the defined supremum, belongs to `(0,1]`, and the
`M |u_eps|^p ≤ eps` estimate holds throughout its closed upper cutoff interval. -/
theorem bdSmall_supremum {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    0 < epsBarSup p M ∧ epsBarSup p M ≤ 1 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBarSup p M →
        M * |Elem.uEps eps| ^ p ≤ eps := by
  have hmem := bdSmall_epsBarSup_mem hp hM
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  intro eps heps hepsbar
  simpa only [Elem.bn01_abs_rpow] using hmem.2.2 eps heps hepsbar

/-- Graph node BD-SMALL, existential corollary for
BD-SLOPE, BD-K, BD-GBAR and BD-NPHI: the witness is the source-defined supremum. -/
theorem bdSmall {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    ∃ epsBar : ℝ, 0 < epsBar ∧ epsBar ≤ 1 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBar →
        M * |Elem.uEps eps| ^ p ≤ eps :=
  ⟨epsBarSup p M, bdSmall_supremum hp hM⟩

end BdSmall2
end CriticalCollapse
