module

public import CriticalCollapse.Proofs.BondiConv2.Difference
public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-BGREG, compactness step:
one fixed C3 radial interval has a single bound for all derivatives through order three. -/
theorem background_jet_bound {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    ∃ B > 0, ∀ i : ℕ, i ≤ 3 → ∀ x ∈ Icc a b,
      |iteratedDerivWithin i f (Icc a b) x| ≤ B := by
  have hi : ∀ i : Fin 4, ∃ B : ℝ, ∀ x ∈ Icc a b,
      |iteratedDerivWithin (i : ℕ) f (Icc a b) x| ≤ B := by
    intro i
    have hc := hf.continuousOn_iteratedDerivWithin
      (m := (i : ℕ)) (by exact_mod_cast (show (i : ℕ) ≤ 3 by omega))
      (uniqueDiffOn_Icc hab)
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.abs
    exact ⟨B, fun x hx => hB (mem_image_of_mem _ hx)⟩
  choose B hB using hi
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty B),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro i hi x hx
  exact (hB ⟨i, by omega⟩ x hx).trans
    ((Finset.le_sup' B (Finset.mem_univ ⟨i, by omega⟩)).trans (le_max_right _ _))

/-- Graph node RIIE1-BGREG, jet-matching step:
each radial jet through order three has the same limit from the two closed sides.
The fixed background's C3 hypothesis is on the whole comparison interval. -/
theorem background_matching_jets {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    ∀ i : ℕ, i ≤ 3 →
      Filter.Tendsto (iteratedDerivWithin i f (Icc a b))
        (nhdsWithin c (Icc a c)) (nhds (iteratedDerivWithin i f (Icc a b) c)) ∧
      Filter.Tendsto (iteratedDerivWithin i f (Icc a b))
        (nhdsWithin c (Icc c b)) (nhds (iteratedDerivWithin i f (Icc a b) c)) := by
  intro i hi
  have ht := (hf.continuousOn_iteratedDerivWithin
    (m := i) (by exact_mod_cast hi) (uniqueDiffOn_Icc hab)) c hc
  exact ⟨ht.mono (fun _ hx => ⟨hx.1, hx.2.trans hc.2⟩),
    ht.mono (fun _ hx => ⟨hc.1.trans hx.1, hx.2⟩)⟩

/-- Graph nodes RIIE1-CIN and RIIE2-CIN: the background-side radial-shift bound for orders 0–2.
The derivatives retain their original closed interval, including at its endpoints. -/
theorem background_shift {a b ρ ρ' B : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hρ : ρ ∈ Icc a b) (hρ' : ρ' ∈ Icc a b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc a b,
      |iteratedDerivWithin k f (Icc a b) x| ≤ B)
    {i : ℕ} (hi : i ≤ 2) :
    |iteratedDerivWithin i f (Icc a b) ρ' -
        iteratedDerivWithin i f (Icc a b) ρ| ≤ B * |ρ' - ρ| := by
  have hd := hf.differentiableOn_iteratedDerivWithin
    (m := i) (by exact_mod_cast (show i < 3 by omega)) (uniqueDiffOn_Icc hab)
  have hderiv : ∀ x ∈ Icc a b,
      HasDerivWithinAt (iteratedDerivWithin i f (Icc a b))
        (iteratedDerivWithin (i + 1) f (Icc a b) x) (Icc a b) x := by
    intro x hx
    simpa only [iteratedDerivWithin_succ] using (hd x hx).hasDerivWithinAt
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun x hx => by simpa only [Real.norm_eq_abs] using hB (i+1) (by omega) x hx)
    hρ hρ'
  simpa only [Real.norm_eq_abs] using hh

/-- Graph nodes RIIE1-CIN and RIIE2-CIN, exact repaired decomposition with the background integral.
Only that fixed background interval must contain the intervening radii. -/
theorem background_difference_formula {a b ρE ρB eps : ℝ} {fE fB : ℝ → ℝ}
    {JE : Set ℝ} (hab : a < b) (hρE : ρE ∈ Icc a b) (hρB : ρB ∈ Icc a b)
    (hfB : ContDiffOn ℝ 3 fB (Icc a b)) {i : ℕ} (hi : i ≤ 2) :
    iteratedDerivWithin i fE JE ρE - iteratedDerivWithin i fB (Icc a b) ρE =
      (iteratedDerivWithin i fE JE ρE -
        (1-eps) * iteratedDerivWithin i fB (Icc a b) ρB) +
      (1-eps) * (∫ x in ρE..ρB, iteratedDerivWithin (i+1) fB (Icc a b) x) -
      eps * iteratedDerivWithin i fB (Icc a b) ρE := by
  have hseg : uIcc ρE ρB ⊆ Icc a b :=
    uIcc_subset_uIcc (show ρE ∈ uIcc a b by simpa [uIcc_of_le hab.le] using hρE)
      (show ρB ∈ uIcc a b by simpa [uIcc_of_le hab.le] using hρB) |>.trans_eq
        (uIcc_of_le hab.le)
  rw [BondiConv2.radialIntegral_eq_sub (uniqueDiffOn_Icc hab) hfB hseg i hi]
  ring

/-- Graph nodes RIIE1-CIN and RIIE2-CIN, analytic convergence step. The inputs here are local
estimates, not a replacement for either graph node's predecessor conclusions. -/
theorem common_radius_bound {a b ρE ρB eps B C R : ℝ}
    {fE fB : ℝ → ℝ} {JE : Set ℝ}
    (hab : a < b) (hρE : ρE ∈ Icc a b) (hρB : ρB ∈ Icc a b)
    (hfB : ContDiffOn ℝ 3 fB (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc a b,
      |iteratedDerivWithin k fB (Icc a b) x| ≤ B)
    (hB0 : 0 ≤ B) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hradius : |ρE - ρB| ≤ R * eps)
    (hpaired : ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fE JE ρE -
        (1-eps) * iteratedDerivWithin i fB (Icc a b) ρB| ≤ C * eps) :
    ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fE JE ρE - iteratedDerivWithin i fB (Icc a b) ρE| ≤
        (C + B * R + B) * eps := by
  intro i hi
  let A := iteratedDerivWithin i fE JE ρE
  let X := iteratedDerivWithin i fB (Icc a b) ρB
  let Y := iteratedDerivWithin i fB (Icc a b) ρE
  have hshift : |X - Y| ≤ B * R * eps := by
    have hh := background_shift hab hρE hρB hfB hB hi
    rw [abs_sub_comm ρB ρE] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hradius hB0])
  have hvalue : |Y| ≤ B := hB i (by omega) ρE hρE
  have hpair : |A - (1-eps)*X| ≤ C * eps := hpaired i hi
  have habs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have htriangle : |A - Y| ≤ |A - (1-eps)*X| + |(1-eps)*(X-Y)| + |eps*Y| := by
    calc
      |A - Y| = |(A - (1-eps)*X) + (1-eps)*(X-Y) - eps*Y| := by congr 1; ring
      _ ≤ |(A - (1-eps)*X) + (1-eps)*(X-Y)| + |eps*Y| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (A-(1-eps)*X) ((1-eps)*(X-Y))]
  rw [abs_mul, abs_mul, abs_of_nonneg he0] at htriangle
  have h1 : |1-eps| * |X-Y| ≤ B*R*eps :=
    (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans (by simpa using hshift)
  have h2 := mul_le_mul_of_nonneg_left hvalue he0
  dsimp [A, Y] at htriangle ⊢
  nlinarith

end CriticalCollapse.RiiEps
