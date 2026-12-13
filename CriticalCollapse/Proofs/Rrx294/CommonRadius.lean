module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#c-in-convergence
: the background-side radial shift is controlled
on the fixed comparison interval using C3 within that interval, including
its endpoints. No epsilon-solution estimate outside its radial image is used. -/
theorem regionIIEpsilonPart2_backgroundShift {a b ρ ρ' B : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hρ : ρ ∈ Icc a b) (hρ' : ρ' ∈ Icc a b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc a b, |iteratedDerivWithin k f (Icc a b) x| ≤ B)
    {i : ℕ} (hi : i ≤ 2) :
    |iteratedDerivWithin i f (Icc a b) ρ' - iteratedDerivWithin i f (Icc a b) ρ| ≤
      B * |ρ' - ρ| := by
  have hdiff := hf.differentiableOn_iteratedDerivWithin
    (m := i) (by exact_mod_cast (show i < 3 by omega)) (uniqueDiffOn_Icc hab)
  have hderiv : ∀ x ∈ Icc a b,
      HasDerivWithinAt (iteratedDerivWithin i f (Icc a b))
        (iteratedDerivWithin (i + 1) f (Icc a b) x) (Icc a b) x := by
    intro x hx
    simpa only [iteratedDerivWithin_succ] using (hdiff x hx).hasDerivWithinAt
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun x hx => by simpa only [Real.norm_eq_abs] using hB (i+1) (by omega) x hx)
    (convex_Icc a b) hρ hρ'
  simpa only [Real.norm_eq_abs] using hh

/-- Graph node P:region-ii-epsilon-part-2-proposition#c-in-convergence
: the exact background-side decomposition gives
common-radius convergence from paired convergence, radius displacement, and
fixed-interval background bounds. This includes scalar order zero. -/
theorem regionIIEpsilonPart2_commonRadiusC2 {a b ρE ρB eps B C R : ℝ}
    {fE fB : ℝ → ℝ} {JE : Set ℝ}
    (hab : a < b) (hρE : ρE ∈ Icc a b) (hρB : ρB ∈ Icc a b)
    (hfB : ContDiffOn ℝ 3 fB (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc a b, |iteratedDerivWithin k fB (Icc a b) x| ≤ B)
    (hB0 : 0 ≤ B) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hradius : |ρE - ρB| ≤ R * eps)
    (hpaired : ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fE JE ρE - (1-eps) * iteratedDerivWithin i fB (Icc a b) ρB| ≤ C * eps) :
    ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fE JE ρE - iteratedDerivWithin i fB (Icc a b) ρE| ≤
        (C + B * R + B) * eps := by
  intro i hi
  let A := iteratedDerivWithin i fE JE ρE
  let X := iteratedDerivWithin i fB (Icc a b) ρB
  let Y := iteratedDerivWithin i fB (Icc a b) ρE
  have hshift : |X - Y| ≤ B * R * eps := by
    have hh := regionIIEpsilonPart2_backgroundShift hab hρE hρB hfB hB hi
    rw [abs_sub_comm ρB ρE] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hradius hB0])
  have hvalue : |Y| ≤ B := hB i (by omega) ρE hρE
  have hpair : |A - (1-eps)*X| ≤ C * eps := hpaired i hi
  have habs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have heabs : |eps| = eps := abs_of_nonneg he0
  have htriangle : |A - Y| ≤ |A - (1-eps)*X| + |(1-eps)*(X-Y)| + |eps*Y| := by
    calc
      |A - Y| = |(A - (1-eps)*X) + (1-eps)*(X-Y) - eps*Y| := by congr 1; ring
      _ ≤ |(A - (1-eps)*X) + (1-eps)*(X-Y)| + |eps*Y| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le ((A - (1-eps)*X) + (1-eps)*(X-Y)) (-(eps*Y))
      _ ≤ _ := by linarith [abs_add_le (A-(1-eps)*X) ((1-eps)*(X-Y))]
  rw [abs_mul, abs_mul, heabs] at htriangle
  have h1 : |1-eps| * |X-Y| ≤ B*R*eps :=
    (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans (by simpa using hshift)
  have h2 := mul_le_mul_of_nonneg_left hvalue he0
  dsimp [A, Y] at htriangle ⊢
  nlinarith

end CriticalCollapse.Rrx294
