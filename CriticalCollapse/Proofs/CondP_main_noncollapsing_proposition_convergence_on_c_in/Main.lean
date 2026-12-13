module

public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_convergence_on_c_in

@[expose] public section

namespace CriticalCollapse.Cond

open Set
open scoped BigOperators

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Restrict the whole-cone comparison to the common radial interval and sum the
estimates for derivative orders zero through two. The audited target takes the
cone-specific comparison and radius margin as premises. -/
theorem P_main_noncollapsing_proposition_convergence_on_c_in_of_skel
    (h_BN_05e : Skel.BN_05e) (h_BN_10 : Skel.BN_10) :
    Skel.P_main_noncollapsing_proposition_convergence_on_c_in := by
  unfold Skel.P_main_noncollapsing_proposition_convergence_on_c_in
  intro n hn Λ hΛ CE hCE uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg φbg κ κ₁ VSharp rIn J f
    hf K r φ T X Jε fε εI εS₁ εS₂ εE εR ε₂ hεI hεS₁ hεS₂ hεE hεR hε₂ εStar
    hComparison hRegularity hrIn hMargin
  obtain ⟨C, hC, hComparison⟩ := hComparison
  refine ⟨3 * C, mul_pos (by norm_num) hC, ?_⟩
  intro ε hε I ρ hρ
  have hεStar : ε ∈ Ioo 0 εStar := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hεMargin : ε ≤ ε₂ := hε.2.le.trans (min_le_right _ _)
  have hrCap := hMargin ε hεStar hεMargin
  obtain ⟨hSub, hEstimate⟩ := hComparison ε hεStar
  have hIε : I ⊆ Jε ε := Icc_subset_Icc le_rfl hrCap.le
  have hIJ : I ⊆ J := hIε.trans hSub
  have hrBg : rIn < rbg (uIn, V₀) :=
    hrCap.trans_le (hSub ⟨(hrIn.trans hrCap).le, le_rfl⟩).2
  have hRestrict {g : ℝ → ℝ} {S : Set ℝ} (hIS : I ⊆ S)
      (hS : UniqueDiffOn ℝ S) (hg : ContDiffOn ℝ 2 g S) {i : ℕ} (hi : i ≤ 2) :
      iteratedDerivWithin i g I ρ = iteratedDerivWithin i g S ρ := by
    have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hIS (uniqueDiffOn_Icc hrIn) hS (hg.of_le hi') hρ]
  calc
    _ ≤ ∑ i ∈ Finset.range 3, C * ε := by
      apply Finset.sum_le_sum
      intro i hi
      have hi₂ : i ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [hRestrict hIε (uniqueDiffOn_Icc (hrIn.trans hrCap))
        ((hRegularity ε hεStar).of_le (by decide)) hi₂,
        hRestrict hIJ (uniqueDiffOn_Icc (hrIn.trans hrBg)) hf hi₂]
      exact hEstimate ρ (hIε hρ) i hi₂
    _ = (3 * C) * ε := by simp [Finset.sum_const, mul_assoc]

end CriticalCollapse.Cond
