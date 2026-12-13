module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.Bielecki2D

@[expose] public section

/-!
# The Goursat integral map `Φ` of GT-10 on an oriented characteristic rectangle

Graph node GT-10#bielecki-contraction ( §2.4, GT-10 (i)-(iii),
L.316-350). The rectangle is `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` with data corner `c = (u₀, v₀)`; it
may lie in any of the four quadrants at `c`, and all integrals are oriented interval integrals.
The edge `B = I_u × {v₀}` carries the data `X^B` (derivative `(X^B)'`), the edge
`L = {u₀} × I_v` carries `X^L` (derivative `(X^L)'`). The unknown is `Y = (X, A, B)` with
`A ≈ ∂_u X`, `B ≈ ∂_v X`, valued in `E × E × E`; the nonlinearity is `G(X, A, B)`.

This file contains the definitions (the map, the ball, the structure hypotheses and the explicit
constants `L, M, Θ, a_*`) and the elementary integral bounds used in the estimates.
-/

namespace CriticalCollapse
namespace Goursat

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Goursat integral map `Φ(X, A, B) = (X̃, Ã, B̃)` of GT-10 (i)
(L.325-327), with oriented integrals:
`X̃(u,v) = X^B(u) + X^L(v) - X(c) + ∫_{u₀}^u ∫_{v₀}^v F`,
`Ã(u,v) = (X^B)'(u) + ∫_{v₀}^v F(u, v') dv'`,
`B̃(u,v) = (X^L)'(v) + ∫_{u₀}^u F(u', v) du'`,
where `X(c) = X^L(v₀)` is the corner value of the data and `F = G(X, A, B)`. -/
noncomputable def goursatMap (u₀ v₀ : ℝ) (XB XB' XL XL' : ℝ → E) (G : E × E × E → E)
    (Y : ℝ × ℝ → E × E × E) (p : ℝ × ℝ) : E × E × E :=
  (XB p.1 + XL p.2 - XL v₀ + ∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y)),
   XB' p.1 + ∫ y in v₀..p.2, G (Y (p.1, y)),
   XL' p.2 + ∫ x in u₀..p.1, G (Y (x, p.2)))

/-- The `(X, B)` part of the ball `𝔅` of GT-10 (iii) (L.340) at `v = t`:
`|X - X^L(t)| ≤ η` and `|B - (X^L)'(t)| ≤ η`. -/
def XBCond (XL XL' : ℝ → E) (η t : ℝ) (W : E × E × E) : Prop :=
  ‖W.1 - XL t‖ ≤ η ∧ ‖W.2.2 - XL' t‖ ≤ η

/-- The ball `𝔅` of GT-10 (iii) (L.339-341) on `Q`: `|X - X^L(v)| ≤ η`, `|B - (X^L)'(v)| ≤ η`
and the Bielecki-weighted bound `e^{-L|v-v₀|} |A| ≤ M` (oriented form of `e^{-L(v-v₀)}`). -/
def InGoursatBall (u₀ u₁ v₀ v₁ : ℝ) (XL XL' : ℝ → E) (η L M : ℝ)
    (Y : ℝ × ℝ → E × E × E) : Prop :=
  ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, XBCond XL XL' η p.2 (Y p) ∧
    Real.exp (-(L * |p.2 - v₀|)) * ‖(Y p).2.1‖ ≤ M

/-- The structure hypotheses (ii) of GT-10 (L.329-336) on the nonlinearity `G`, on the set cut out
by the `(X, B)` part of the ball: `|G| ≤ K(1 + |A|)`, the Lipschitz bound
`|G(Y) - G(Y')| ≤ K(1 + |A|)(|ΔX| + |ΔB|) + K|ΔA|`, and continuity of `G` there. -/
structure GoursatStructure (v₀ v₁ : ℝ) (XL XL' : ℝ → E) (η K : ℝ) (G : E × E × E → E) :
    Prop where
  bound : ∀ t ∈ uIcc v₀ v₁, ∀ W, XBCond XL XL' η t W → ‖G W‖ ≤ K * (1 + ‖W.2.1‖)
  lip : ∀ t ∈ uIcc v₀ v₁, ∀ W W', XBCond XL XL' η t W → XBCond XL XL' η t W' →
    ‖G W - G W'‖ ≤ K * (1 + ‖W.2.1‖) * (‖W.1 - W'.1‖ + ‖W.2.2 - W'.2.2‖) +
      K * ‖W.2.1 - W'.2.1‖
  cont : ∀ t ∈ uIcc v₀ v₁, ∀ W, XBCond XL XL' η t W → ContinuousAt G W

/-- The characteristic data of GT-10 at the level used by the contraction: `X^B` is `C¹` on
`I_u = uIcc u₀ u₁` with derivative `(X^B)'`, `X^L` is `C¹` on `I_v = uIcc v₀ v₁` with derivative
`(X^L)'`, the values agree at the corner, and `|(X^B)'| ≤ D` on `I_u`. -/
structure GoursatData (u₀ u₁ v₀ v₁ : ℝ) (XB XB' XL XL' : ℝ → E) (D : ℝ) : Prop where
  derivB : ∀ u ∈ uIcc u₀ u₁, HasDerivWithinAt XB (XB' u) (uIcc u₀ u₁) u
  derivL : ∀ v ∈ uIcc v₀ v₁, HasDerivWithinAt XL (XL' v) (uIcc v₀ v₁) v
  contB' : ContinuousOn XB' (uIcc u₀ u₁)
  contL' : ContinuousOn XL' (uIcc v₀ v₁)
  corner : XB u₀ = XL v₀
  boundB' : ∀ u ∈ uIcc u₀ u₁, ‖XB' u‖ ≤ D

/-! ### The explicit constants of GT-10 (iii) -/

/-- Bielecki rate `L = 4K + 1` (GT-10 (iii): `L ≥ 4(K₀ + K₁)`, here `K₀ = K₁ = K`). -/
noncomputable def gL (K : ℝ) : ℝ := 4 * K + 1

/-- Weighted bound for `A`: `M = 2(D + K b) + 1` (GT-10 (iii): `M ≥ 2(sup|(X^B)'| + K₀ b)`). -/
noncomputable def gM (K D bb : ℝ) : ℝ := 2 * (D + K * bb) + 1

/-- Sup bound `K (1 + M e^{L b})` of `G` on the ball. -/
noncomputable def gP (K D bb : ℝ) : ℝ := K * (1 + gM K D bb * Real.exp (gL K * bb))

/-- Weight `Θ = 8K(b + M) + 1` of the contraction norm `max(Θ N₁, N₂)` (GT-10 (iii):
`Θ := 4K₁(b + M/L)`, adapted to the max form of the norm). -/
noncomputable def gTheta (K D bb : ℝ) : ℝ := 8 * K * (bb + gM K D bb) + 1

/-- The Lipschitz factor `C = K(2 + 2M e^{Lb} + e^{Lb})` of `G` along the ball. -/
noncomputable def gC (K D bb : ℝ) : ℝ :=
  K * (2 + 2 * gM K D bb * Real.exp (gL K * bb) + Real.exp (gL K * bb))

/-- The admissible width `a_*(η, K, D, b)` of GT-10 (iii) (L.347-350): the invariance conditions
`a(D + (1 + b) K(1 + M e^{Lb})) ≤ η` and the contraction condition
`a (1 + b) C (1 + Θ) ≤ 1/2`. -/
noncomputable def aStarCore (η K D bb : ℝ) : ℝ :=
  min (η / (1 + D + (1 + bb) * gP K D bb))
    (1 / (2 * (1 + bb) * gC K D bb * (1 + gTheta K D bb) + 1))

section constants

variable {η K D bb : ℝ}

lemma gL_pos (hK : 0 ≤ K) : 0 < gL K := by unfold gL; positivity

lemma gM_pos (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) : 0 < gM K D bb := by
  unfold gM; positivity

lemma gP_nonneg (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) : 0 ≤ gP K D bb := by
  unfold gP; have := gM_pos hK hD hb; positivity

lemma gTheta_pos (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) : 0 < gTheta K D bb := by
  unfold gTheta; have := gM_pos hK hD hb; positivity

lemma gC_nonneg (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) : 0 ≤ gC K D bb := by
  unfold gC; have := gM_pos hK hD hb; positivity

lemma aStarCore_pos (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) :
    0 < aStarCore η K D bb := by
  have := gP_nonneg hK hD hb
  have := gC_nonneg hK hD hb
  have := gTheta_pos hK hD hb
  unfold aStarCore
  apply lt_min
  · positivity
  · positivity

/-- The invariance smallness condition implied by `a ≤ a_*`. -/
lemma aStarCore_inv {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ aStarCore η K D bb)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) :
    a * D + a * bb * gP K D bb + a * gP K D bb ≤ η := by
  have hP := gP_nonneg hK hD hb
  have h1 : a ≤ η / (1 + D + (1 + bb) * gP K D bb) := ha.trans (min_le_left _ _)
  have hden : 0 < 1 + D + (1 + bb) * gP K D bb := by positivity
  rw [le_div_iff₀ hden] at h1
  nlinarith

/-- The contraction smallness condition implied by `a ≤ a_*`. -/
lemma aStarCore_contr {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ aStarCore η K D bb)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : 0 ≤ bb) :
    a * (1 + bb) * gC K D bb * (1 + gTheta K D bb) ≤ 1 / 2 := by
  have hC := gC_nonneg hK hD hb
  have hT := gTheta_pos hK hD hb
  have h1 : a ≤ 1 / (2 * (1 + bb) * gC K D bb * (1 + gTheta K D bb) + 1) :=
    ha.trans (min_le_right _ _)
  have hden : 0 < 2 * (1 + bb) * gC K D bb * (1 + gTheta K D bb) + 1 := by positivity
  rw [le_div_iff₀ hden] at h1
  nlinarith

end constants

/-! ### Elementary integral bounds -/

/-- `‖∫_a^x f‖ ≤ α |x - a| + β e^{λ|x-a|}/λ` if `‖f(y)‖ ≤ α + β e^{λ|y-a|}` between `a` and `x`. -/
lemma norm_integral_le_affine_exp {f : ℝ → E} {a x α β lam : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hf : ∀ y ∈ uIcc a x, ‖f y‖ ≤ α + β * Real.exp (lam * |y - a|)) :
    ‖∫ y in a..x, f y‖ ≤ α * |x - a| + β * (Real.exp (lam * |x - a|) / lam) := by
  have h1 : ‖∫ y in a..x, f y‖ ≤ |∫ y in a..x, (α + β * Real.exp (lam * |y - a|))| := by
    apply norm_integral_le_abs_of_norm_le
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
      intro y hy
      exact hf y (uIoc_subset_uIcc hy)
    · apply Continuous.intervalIntegrable; fun_prop
  refine h1.trans ?_
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_eq_mul, abs_mul, abs_of_nonneg hα, mul_comm]
  · rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (abs_integral_exp_abs_le a x hlam) hβ

/-- Membership in a sub-interval from the corner. -/
lemma mem_uIcc_of_mem_uIcc_left {a b x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a x) :
    y ∈ uIcc a b :=
  uIcc_subset_uIcc left_mem_uIcc hx hy

/-- Oriented distances from the corner are bounded by the side length. -/
lemma abs_sub_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) : |x - a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]

omit [NormedSpace ℝ E] in
/-- The integrand `p ↦ G(Y p)` is continuous when `Y` is continuous and every value of `Y` lies in
the `(X, B)` part of the ball at some `t ∈ I_v`. -/
lemma continuous_comp_of_range {v₀ v₁ η K : ℝ} {XL XL' : ℝ → E} {G : E × E × E → E}
    (hG : GoursatStructure v₀ v₁ XL XL' η K G) {Y : ℝ × ℝ → E × E × E} (hY : Continuous Y)
    (hrange : ∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' η t (Y p)) :
    Continuous fun p => G (Y p) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨t, ht, hc⟩ := hrange p
  exact (hG.cont t ht _ hc).comp hY.continuousAt

end Goursat
end CriticalCollapse
