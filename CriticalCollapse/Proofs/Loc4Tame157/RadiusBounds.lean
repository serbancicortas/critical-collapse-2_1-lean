module

public import CriticalCollapse.Proofs.Loc4Tame157.SourceCalculus
public import CriticalCollapse.Proofs.Loc4Tame157.InputBounds

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Finset Abel Loc4 Loc4b GtCt14 Loc4D3 SmallSet2.Unique _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME, Step 2: the two radius-source
bounds, with only the top lapse derivative entering the term 4LT. The analytic
bound premises are supplied by the node's ball and lower-norm hypotheses. -/
theorem loc4Tame_radiusBounds {Λ t₀ δ L T : ℝ} {m : ℕ} {X : Triple}
    (hδ : 0 < δ) (hm : 3 ≤ m) (hL : 1 ≤ L) (hT : 0 ≤ T) (hΛ : |Λ| ≤ L)
    (hr : ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ))
    (hω : ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ))
    (hrL : ∀ i ≤ m, fieldOrderNorm i (deltaJ t₀ δ) X.1 ≤ L)
    (hωL : ∀ i ≤ m - 1, fieldOrderNorm i (deltaJ t₀ δ) X.2.1 ≤ L)
    (hωT : fieldOrderNorm m (deltaJ t₀ δ) X.2.1 ≤ T)
    (hr0 : ∀ p ∈ deltaJ t₀ δ, |X.1 p| ≤ 1)
    (hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) ≤ 2) :
    fieldOrderNorm (m - 1) (deltaJ t₀ δ) (radiusSource Λ X) ≤
      2 ^ (m + 1) * ((m - 1).bell : ℝ) * L ^ (m + 1) ∧
    fieldOrderNorm m (deltaJ t₀ δ) (radiusSource Λ X) ≤
      4 * L * T + 4 * (m.bell : ℝ) * L ^ (m + 1) +
        2 ^ (m + 2) * ((m - 1).bell : ℝ) * L ^ (m + 1) := by
  let D := deltaJ t₀ δ
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hL0 : 0 ≤ L := by linarith
  have hrm : ContDiffOn ℝ m X.1 D := hr.of_le (by exact_mod_cast Nat.le_succ m)
  have hωlo : ContDiffOn ℝ (m - 1 : ℕ) X.2.1 D := hω.of_le (by exact_mod_cast Nat.sub_le m 1)
  have hElow := exp_mixed_uniform hc hu hL hωlo hexp hωL
  have hRlow : ∀ a b, a + b ≤ m → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] X.1) p| ≤ L := by
    intro a b hab p hp
    exact (mixed_le_orderNorm hc hu (hrm.of_le (by exact_mod_cast hab)) hp).trans (hrL _ hab)
  have hEtop : ∀ a b, a + b = m → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => Real.exp (X.2.1 q))) p| ≤
        2 * T + 2 * (m.bell : ℝ) * L ^ m := by
    apply loc4Prod_exp_top hu hL m (by omega) hω hexp
    · intro a b hab p hp
      exact (mixed_le_orderNorm hc hu (hωlo.of_le (by exact_mod_cast hab)) hp).trans (hωL _ hab)
    · intro a b hab p hp
      have hf := mixed_le_orderNorm hc hu (hω.of_le (by exact_mod_cast (by omega : a + b ≤ m))) hp
      simpa only [hab] using hf.trans (by simpa only [hab] using hωT)
  have heq : radiusSource Λ X = fun p => (2 * |Λ|) * (Real.exp (X.2.1 p) * X.1 p) := by
    funext p
    simp only [radiusSource, mul_assoc]
  have habs : |2 * (|Λ|)| ≤ 2 * L := by rw [abs_mul, abs_abs]; norm_num; linarith
  have h2 : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = m - 1 + 1 by omega]
    rw [pow_succ]
  have hLp : L ^ m = L ^ (m - 1) * L := by
    conv_lhs => rw [show m = m - 1 + 1 by omega]
    rw [pow_succ]
  rw [heq]
  constructor
  · have hprod := orderNorm_mul_uniform hu hcl hωlo.exp
      (hrm.of_le (by exact_mod_cast Nat.sub_le m 1))
      (A := 2 * ((m - 1).bell : ℝ) * L ^ (m - 1)) (B := L)
      (by positivity) hL0 hElow (fun a b hab => hRlow a b (by omega))
    calc
      _ ≤ |2 * (|Λ|)| * fieldOrderNorm (m - 1) D
          (fun p => Real.exp (X.2.1 p) * X.1 p) := orderNorm_const_mul_le hc hu
            (hωlo.exp.mul (hrm.of_le (by exact_mod_cast Nat.sub_le m 1))) _
      _ ≤ (2 * L) * (2 ^ (m - 1) * (2 * ((m - 1).bell : ℝ) * L ^ (m - 1)) * L) :=
        mul_le_mul habs hprod (fieldOrderNorm_nonneg _ _ _) (by positivity)
      _ = _ := by simp only [pow_succ, h2, hLp]; ring
  · have hprod := orderNorm_mul_top_left hu hcl hω.exp hrm
      (A := 2 * ((m - 1).bell : ℝ) * L ^ (m - 1)) (B := L)
      (U := 2 * T + 2 * (m.bell : ℝ) * L ^ m) (V := 1)
      (by positivity) hL0 (by positivity) (by norm_num)
      (fun a b hab => hElow a b (by omega)) hEtop hRlow hr0
    calc
      _ ≤ |2 * (|Λ|)| * fieldOrderNorm m D (fun p => Real.exp (X.2.1 p) * X.1 p) :=
        orderNorm_const_mul_le hc hu (hω.exp.mul hrm) _
      _ ≤ (2 * L) * ((2 * T + 2 * (m.bell : ℝ) * L ^ m) * 1 +
          2 ^ m * (2 * ((m - 1).bell : ℝ) * L ^ (m - 1)) * L) :=
        mul_le_mul habs hprod (fieldOrderNorm_nonneg _ _ _) (by positivity)
      _ = _ := by simp only [pow_succ, h2, hLp]; ring

end CriticalCollapse.Loc4Tame157
