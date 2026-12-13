module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.Nonlinearity
public import CriticalCollapse.Proofs.Goursat.GoursatC1

@[expose] public section

/-!
# Graph node GT-10#bielecki-contraction

 §2.4, GT-10 (i)-(iii), L.316-350, for the reduced
double-null system with unknown `X = (r, ω, φ)`, `ω = log Ω²`, and nonlinearity
`F = waveF Λ` (`F_r = (Λ/2)e^ω r`, `F_ω = -A_φ B_φ + (Λ/2)e^ω`,
`F_φ = -(A_r B_φ + B_r A_φ)/(2r)`).

The rectangle is `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any quadrant at the corner `c = (u₀, v₀)`),
the short side is `a = |u₁ - u₀|`, the long side is `|v₁ - v₀| ≤ b`. Constants:
`η = min(1, r₀)`, `M_X = D + 1`, `K = structK Λ̄ r₀ M_X`, `L = 4K + 1`, `M = 2(D + K b) + 1`,
`Θ = 8K(b + M) + 1`, and `a_* = aStarGT10 Λ̄ r₀ b D`, which depends only on `Λ̄ ≥ |Λ|`, `r₀`,
`b` and the bound `D` on the sup norms of the data and their tangential derivatives.
-/

namespace CriticalCollapse
namespace Goursat

open Set

/-- The structure constant of GT-10 for the reduced system: `K = structK Λ̄ r₀ (D + 1)`. -/
noncomputable def gt10K (Λbar r₀ D : ℝ) : ℝ := structK Λbar r₀ (D + 1)

/-- The admissible width of GT-10: `a_*(Λ̄, r₀, b, D) = aStarCore (min 1 r₀) K D b`. -/
noncomputable def aStarGT10 (Λbar r₀ b D : ℝ) : ℝ :=
  aStarCore (min 1 r₀) (gt10K Λbar r₀ D) D b

/-- The nonlinearity of the reduced system as a function of the triple `(X, A, B)`. -/
noncomputable def waveG (Λ : ℝ) (W : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  waveF Λ W.1 W.2.1 W.2.2

lemma gt10K_nonneg {Λbar r₀ D : ℝ} (hΛbar : 0 ≤ Λbar) (hr₀ : 0 < r₀) (hD : 0 ≤ D) :
    0 ≤ gt10K Λbar r₀ D :=
  zero_le_one.trans (structK_facts hΛbar hr₀ (by linarith)).1

lemma aStarGT10_pos {Λbar r₀ b D : ℝ} (hΛbar : 0 ≤ Λbar) (hr₀ : 0 < r₀) (hb : 0 ≤ b)
    (hD : 0 ≤ D) : 0 < aStarGT10 Λbar r₀ b D :=
  aStarCore_pos (lt_min one_pos hr₀) (gt10K_nonneg hΛbar hr₀ hD) hD hb

/-! ### Monotonicity of `a_*` in its parameters -/

lemma gM_mono {K K' D D' b b' : ℝ} (hK : K' ≤ K) (hK' : 0 ≤ K') (hD : D' ≤ D) (hb : b' ≤ b)
    (hb' : 0 ≤ b') : gM K' D' b' ≤ gM K D b := by
  have : 0 ≤ K := hK'.trans hK
  unfold gM; gcongr

lemma gL_mono {K K' : ℝ} (hK : K' ≤ K) : gL K' ≤ gL K := by unfold gL; gcongr

lemma gP_mono {K K' D D' b b' : ℝ} (hK : K' ≤ K) (hK' : 0 ≤ K') (hD : D' ≤ D) (hD' : 0 ≤ D')
    (hb : b' ≤ b) (hb' : 0 ≤ b') : gP K' D' b' ≤ gP K D b := by
  have h1 := gM_mono hK hK' hD hb hb'
  have h2 := gM_pos hK' hD' hb'
  have h3 := gL_mono hK
  have : 0 ≤ K := hK'.trans hK
  have : 0 ≤ D := hD'.trans hD
  have : 0 ≤ b := hb'.trans hb
  have h5 := gM_pos (hK'.trans hK) (hD'.trans hD) (hb'.trans hb)
  have h4 := (gL_pos hK').le
  have := (gL_pos (hK'.trans hK)).le
  unfold gP; gcongr

lemma gTheta_mono {K K' D D' b b' : ℝ} (hK : K' ≤ K) (hK' : 0 ≤ K') (hD : D' ≤ D)
    (hD' : 0 ≤ D') (hb : b' ≤ b) (hb' : 0 ≤ b') : gTheta K' D' b' ≤ gTheta K D b := by
  have h1 := gM_mono hK hK' hD hb hb'
  have h2 := gM_pos hK' hD' hb'
  have : 0 ≤ K := hK'.trans hK
  have : 0 ≤ b := hb'.trans hb
  unfold gTheta; gcongr

lemma gC_mono {K K' D D' b b' : ℝ} (hK : K' ≤ K) (hK' : 0 ≤ K') (hD : D' ≤ D) (hD' : 0 ≤ D')
    (hb : b' ≤ b) (hb' : 0 ≤ b') : gC K' D' b' ≤ gC K D b := by
  have h1 := gM_mono hK hK' hD hb hb'
  have h2 := gM_pos hK' hD' hb'
  have h3 := gL_mono hK
  have h4 := (gL_pos hK').le
  have : 0 ≤ K := hK'.trans hK
  have := (gL_pos (hK'.trans hK)).le
  have h5 := gM_pos (hK'.trans hK) (hD'.trans hD) (hb'.trans hb)
  unfold gC; gcongr

/-- `aStarCore η K D b` is monotone in `η` and antitone in `K`, `D`, `b` (nonnegative
parameters). -/
lemma aStarCore_mono {η η' K K' D D' b b' : ℝ} (hη : η ≤ η') (hη0 : 0 ≤ η) (hK : K' ≤ K)
    (hK' : 0 ≤ K') (hD : D' ≤ D) (hD' : 0 ≤ D') (hb : b' ≤ b) (hb' : 0 ≤ b') :
    aStarCore η K D b ≤ aStarCore η' K' D' b' := by
  have hP := gP_mono hK hK' hD hD' hb hb'
  have hP' := gP_nonneg hK' hD' hb'
  have hC := gC_mono hK hK' hD hD' hb hb'
  have hC' := gC_nonneg hK' hD' hb'
  have hT := gTheta_mono hK hK' hD hD' hb hb'
  have hT' := (gTheta_pos hK' hD' hb').le
  have : 0 ≤ D := hD'.trans hD
  have : 0 ≤ b := hb'.trans hb
  have : 0 ≤ η' := hη0.trans hη
  have := gC_nonneg (hK'.trans hK) (hD'.trans hD) (hb'.trans hb)
  unfold aStarCore
  apply min_le_min
  · gcongr
  · gcongr

/-- `structK Λ̄ r₀ M_X` is monotone in `Λ̄` and `M_X` and antitone in `r₀ > 0`. -/
lemma structK_mono {Λbar Λbar' r₀ r₀' Mx Mx' : ℝ} (hΛ : Λbar' ≤ Λbar) (hΛ' : 0 ≤ Λbar')
    (hr : r₀ ≤ r₀') (hr0 : 0 < r₀) (hM : Mx' ≤ Mx) (hM' : 0 ≤ Mx') :
    structK Λbar' r₀' Mx' ≤ structK Λbar r₀ Mx := by
  have hr0' : 0 < r₀' := hr0.trans_le hr
  have : 0 ≤ Λbar := hΛ'.trans hΛ
  have : 0 ≤ Mx := hM'.trans hM
  unfold structK
  gcongr

/-- **Monotonicity of `a_*`** (GT-10, "`a_*` depending only on `Λ̄`, `r₀`, `b` and the data
norms"): `a_*(Λ̄, r₀, b, D)` is nonincreasing in `Λ̄`, `b`, `D` and nondecreasing in `r₀`. Hence
any data with smaller `Λ̄`, `b`, `D` and larger `r₀` allow at least the same width. -/
theorem aStarGT10_mono {Λbar Λbar' r₀ r₀' b b' D D' : ℝ} (hΛ : Λbar' ≤ Λbar) (hΛ' : 0 ≤ Λbar')
    (hr : r₀ ≤ r₀') (hr0 : 0 < r₀) (hb : b' ≤ b) (hb' : 0 ≤ b') (hD : D' ≤ D) (hD' : 0 ≤ D') :
    aStarGT10 Λbar r₀ b D ≤ aStarGT10 Λbar' r₀' b' D' := by
  have hr0' : 0 < r₀' := hr0.trans_le hr
  unfold aStarGT10
  apply aStarCore_mono (min_le_min le_rfl hr) (le_min zero_le_one hr0.le)
    (structK_mono hΛ hΛ' hr hr0 (by linarith) (by linarith))
    (gt10K_nonneg hΛ' hr0' hD') hD hD' hb hb'

/-- On the `(X, B)` part of the ball, `‖X‖, ‖B‖ ≤ D + 1` and `r ≥ r₀`. -/
lemma xbcond_consequences {r₀ D t : ℝ} {XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hXL : ‖XL t‖ ≤ D) (hXL' : ‖XL' t‖ ≤ D) (hr : 2 * r₀ ≤ (XL t).1)
    {W : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hW : XBCond XL XL' (min 1 r₀) t W) :
    ‖W.1‖ ≤ D + 1 ∧ ‖W.2.2‖ ≤ D + 1 ∧ r₀ ≤ W.1.1 := by
  obtain ⟨h1, h2⟩ := hW
  have hη1 : min 1 r₀ ≤ 1 := min_le_left _ _
  have hηr : min 1 r₀ ≤ r₀ := min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · calc ‖W.1‖ = ‖(W.1 - XL t) + XL t‖ := by rw [sub_add_cancel]
      _ ≤ ‖W.1 - XL t‖ + ‖XL t‖ := norm_add_le _ _
      _ ≤ D + 1 := by linarith
  · calc ‖W.2.2‖ = ‖(W.2.2 - XL' t) + XL' t‖ := by rw [sub_add_cancel]
      _ ≤ ‖W.2.2 - XL' t‖ + ‖XL' t‖ := norm_add_le _ _
      _ ≤ D + 1 := by linarith
  · have : |W.1.1 - (XL t).1| ≤ min 1 r₀ := by
      have := (comps_le (le_refl ‖W.1 - XL t‖)).1
      simp only [Prod.fst_sub] at this
      linarith
    have := neg_abs_le (W.1.1 - (XL t).1)
    linarith

/-- The reduced nonlinearity satisfies the structure hypotheses (ii) of GT-10 on the ball, with
`K = gt10K Λ̄ r₀ D` and `η = min(1, r₀)`. -/
theorem waveG_structure {Λ Λbar r₀ D v₀ v₁ : ℝ} {XL XL' : ℝ → ℝ × ℝ × ℝ} (hΛ : |Λ| ≤ Λbar)
    (hr₀ : 0 < r₀) (hXL : ∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ D)
    (hXL' : ∀ v ∈ uIcc v₀ v₁, ‖XL' v‖ ≤ D) (hr : ∀ v ∈ uIcc v₀ v₁, 2 * r₀ ≤ (XL v).1) :
    GoursatStructure v₀ v₁ XL XL' (min 1 r₀) (gt10K Λbar r₀ D) (waveG Λ) where
  bound t ht W hW := by
    obtain ⟨h1, h2, h3⟩ := xbcond_consequences (hXL t ht) (hXL' t ht) (hr t ht) hW
    exact waveF_norm_le hΛ hr₀ h1 h2 h3
  lip t ht W W' hW hW' := by
    obtain ⟨h1, h2, h3⟩ := xbcond_consequences (hXL t ht) (hXL' t ht) (hr t ht) hW
    obtain ⟨h1', h2', h3'⟩ := xbcond_consequences (hXL t ht) (hXL' t ht) (hr t ht) hW'
    exact waveF_lip hΛ hr₀ h1 h2 h3 h1' h2' h3'
  cont t ht W hW := by
    obtain ⟨-, -, h3⟩ := xbcond_consequences (hXL t ht) (hXL' t ht) (hr t ht) hW
    have hopen : IsOpen {Y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | Y.1.1 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    exact (continuousOn_waveF Λ).continuousAt (hopen.mem_nhds (by
      show W.1.1 ≠ 0
      exact (lt_of_lt_of_le hr₀ h3).ne'))

/-- **Graph node GT-10#bielecki-contraction** ( GT-10
(i)-(iii), L.316-350): Goursat integral system, Bielecki-weighted contraction, unique `C¹`
solution on a thin rectangle.

Data: `X^B` on `B = I_u × {v₀}` and `X^L` on `L = {u₀} × I_v` (`I_u = uIcc u₀ u₁`,
`I_v = uIcc v₀ v₁`, any quadrant), `C¹` with derivatives `(X^B)'`, `(X^L)'`, agreeing at the
corner; `r ≥ 2r₀ > 0` on `L`; `|Λ| ≤ Λ̄`; the sup norms of `X^L`, `(X^L)'`, `(X^B)'` are `≤ D`;
`|v₁ - v₀| ≤ b`. If `a = |u₁ - u₀| ≤ a_*(Λ̄, r₀, b, D)`, then:
1. `Φ` maps the ball `𝔅 = {|X - X^L| ≤ η, |B - (X^L)'| ≤ η, e^{-L|v-v₀|}|A| ≤ M}` into itself;
2. `Φ` contracts by `1/2` in the weighted norm `max(Θ|ΔX|, e^{-L|v-v₀|}|ΔA|, Θ|ΔB|)` on
   continuous elements of `𝔅`;
3. `Φ` has a fixed point `Y = (X, A, B)` in `𝔅`, unique among elements of `𝔅` continuous on `Q`;
   `X ∈ C¹(Q)` with `∂_u X = A`, `∂_v X = B` (derivative within `Q`), `∂_u B = F` and
   `∂_v A = F` along the coordinate slices (the wave system), `X` takes the data on `L ∪ B`, and
   `r ≥ r₀` on `Q`. -/
theorem gt10_bieleckiContraction {Λ Λbar r₀ b D u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ} (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) (hD : 0 ≤ D)
    (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    (hXL : ∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ D) (hXL' : ∀ v ∈ uIcc v₀ v₁, ‖XL' v‖ ≤ D)
    (hr : ∀ v ∈ uIcc v₀ v₁, 2 * r₀ ≤ (XL v).1) (hb : |v₁ - v₀| ≤ b)
    (ha : |u₁ - u₀| ≤ aStarGT10 Λbar r₀ b D) :
    -- (1) ball invariance
    (∀ Y : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
        (gM (gt10K Λbar r₀ D) D b) Y →
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
        (gM (gt10K Λbar r₀ D) D b) (goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y)) ∧
    -- (2) contraction by `1/2` in the Bielecki-weighted norm
    (∀ Y Y' : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), Continuous Y → Continuous Y' →
      (∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' (min 1 r₀) t (Y p)) →
      (∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' (min 1 r₀) t (Y' p)) →
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
        (gM (gt10K Λbar r₀ D) D b) Y →
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
        (gM (gt10K Λbar r₀ D) D b) Y' →
      ∀ ν, 0 ≤ ν →
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        gTheta (gt10K Λbar r₀ D) D b * ‖(Y p).1 - (Y' p).1‖ ≤ ν ∧
        Real.exp (-(gL (gt10K Λbar r₀ D) * |p.2 - v₀|)) * ‖(Y p).2.1 - (Y' p).2.1‖ ≤ ν ∧
        gTheta (gt10K Λbar r₀ D) D b * ‖(Y p).2.2 - (Y' p).2.2‖ ≤ ν) →
      ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        gTheta (gt10K Λbar r₀ D) D b * ‖(goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p).1 -
          (goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y' p).1‖ ≤ ν / 2 ∧
        Real.exp (-(gL (gt10K Λbar r₀ D) * |p.2 - v₀|)) *
          ‖(goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p).2.1 -
            (goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y' p).2.1‖ ≤ ν / 2 ∧
        gTheta (gt10K Λbar r₀ D) D b * ‖(goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p).2.2 -
          (goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y' p).2.2‖ ≤ ν / 2) ∧
    -- (3) the fixed point and the `C¹` solution
    (∃ Y : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), Continuous Y ∧
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
        (gM (gt10K Λbar r₀ D) D b) Y ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p = Y p) ∧
      (∀ Y' : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        ContinuousOn Y' (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) →
        InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
          (gM (gt10K Λbar r₀ D) D b) Y' →
        (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y' p = Y' p) →
        ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, Y' p = Y p) ∧
      ContDiffOn ℝ 1 (fun p => (Y p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasFDerivWithinAt (fun q => (Y q).1)
        (dUV (Y p).2.1 (Y p).2.2) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasDerivWithinAt (fun u => (Y (u, p.2)).2.2)
        (waveF Λ (Y p).1 (Y p).2.1 (Y p).2.2) (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasDerivWithinAt (fun v => (Y (p.1, v)).2.1)
        (waveF Λ (Y p).1 (Y p).2.1 (Y p).2.2) (uIcc v₀ v₁) p.2) ∧
      (∀ v ∈ uIcc v₀ v₁, (Y (u₀, v)).1 = XL v ∧ (Y (u₀, v)).2.2 = XL' v) ∧
      (∀ u ∈ uIcc u₀ u₁, (Y (u, v₀)).1 = XB u ∧ (Y (u, v₀)).2.1 = XB' u) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (Y p).1.1)) := by
  have hΛbar : 0 ≤ Λbar := (abs_nonneg Λ).trans hΛ
  have hK := gt10K_nonneg hΛbar hr₀ hD
  have hη : 0 ≤ min 1 r₀ := le_min zero_le_one hr₀.le
  have hG := waveG_structure hΛ hr₀ hXL hXL' hr
  refine ⟨fun Y hY => goursatMap_inBall hdat hG hK hD hb ha hY, ?_, ?_⟩
  · intro Y Y' hY hY' hr1 hr2 hb1 hb2 ν hν hdiff
    exact goursatMap_contract hG hK hD hb ha hY hY' hr1 hr2 hb1 hb2 hν hdiff
  · obtain ⟨Y, hYc, hrange, hball, hfix, huniq⟩ := goursat_fixedPoint hdat hG hη hK hD hb ha
    have hH := continuous_comp_of_range hG hYc hrange
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := goursat_C1_of_fixed hdat hH hfix
    refine ⟨Y, hYc, hball, hfix, huniq, h1, h2, h3, h4, h5, h6, ?_⟩
    intro p hp
    exact (xbcond_consequences (hXL p.2 hp.2) (hXL' p.2 hp.2) (hr p.2 hp.2)
      (hball p hp).1).2.2

end Goursat
end CriticalCollapse
