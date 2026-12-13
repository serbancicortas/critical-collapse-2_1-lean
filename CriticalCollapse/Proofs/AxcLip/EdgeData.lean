module

public import CriticalCollapse.Proofs.AxcLip.Carriers

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set

/-- The exact edge-data hypothesis H-E, CTMAIN-ORDER §B.1 L.222-L.224.
Derivatives on the closed edge interval are within-domain derivatives.
The scalar primitives are retained so that P_1 and Q_2 have their source
meaning. J1' is not included: the Lipschitz node does not assume it. -/
structure HasEdgeData (e : Edges) (ηe a b E₀ : ℝ) : Prop where
  eta_pos : 0 < ηe
  a_pos : 0 < a
  b_pos : 0 < b
  bound_one : 1 ≤ E₀
  r₁_regular : ContDiffOn ℝ 2 e.r₁ (Icc 0 ηe)
  r₂_regular : ContDiffOn ℝ 2 e.r₂ (Icc 0 ηe)
  ω₁_regular : ContDiffOn ℝ 1 e.ω₁ (Icc 0 ηe)
  ω₂_regular : ContDiffOn ℝ 1 e.ω₂ (Icc 0 ηe)
  r₁_corner : e.r₁ 0 = 0
  r₂_corner : e.r₂ 0 = 0
  omega_corner : e.ω₁ 0 = e.ω₂ 0
  slope₁ : derivWithin e.r₁ (Icc 0 ηe) 0 = b
  slope₂ : derivWithin e.r₂ (Icc 0 ηe) 0 = a
  r₁_second_bound : ∀ x ∈ Icc 0 ηe,
    |derivWithin (derivWithin e.r₁ (Icc 0 ηe)) (Icc 0 ηe) x| ≤ E₀
  r₂_second_bound : ∀ y ∈ Icc 0 ηe,
    |derivWithin (derivWithin e.r₂ (Icc 0 ηe)) (Icc 0 ηe) y| ≤ E₀
  omega₁_bound : ∀ x ∈ Icc 0 ηe, |e.ω₁ x| ≤ E₀
  omega₂_bound : ∀ y ∈ Icc 0 ηe, |e.ω₂ y| ≤ E₀
  p₁_bound : ∀ x ∈ Icc 0 ηe, |e.p₁ x| ≤ E₀
  q₂_bound : ∀ y ∈ Icc 0 ηe, |e.q₂ y| ≤ E₀
  scalar_primitives : ∃ φ₁ φ₂ : ℝ → ℝ,
    ContDiffOn ℝ 1 φ₁ (Icc 0 ηe) ∧ ContDiffOn ℝ 1 φ₂ (Icc 0 ηe) ∧
      φ₁ 0 = φ₂ 0 ∧
      (∀ x ∈ Icc 0 ηe, e.p₁ x = -derivWithin φ₁ (Icc 0 ηe) x) ∧
      (∀ y ∈ Icc 0 ηe, e.q₂ y = derivWithin φ₂ (Icc 0 ηe) y)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.305): the H-E
second-derivative bound gives the first incoming edge slope modulus. -/
theorem edge_slope₁_bound {e : Edges} {ηe a b E₀ x : ℝ}
    (h : HasEdgeData e ηe a b E₀) (hx : x ∈ Icc 0 ηe) :
    |derivWithin e.r₁ (Icc 0 ηe) x - b| ≤ E₀ * x := by
  have hreg : ContDiffOn ℝ 1 (derivWithin e.r₁ (Icc 0 ηe)) (Icc 0 ηe) :=
    h.r₁_regular.derivWithin (uniqueDiffOn_Icc h.eta_pos) (by norm_num)
  have hd := hreg.differentiableOn (by norm_num)
  have hm := (convex_Icc (0 : ℝ) ηe).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using h.r₁_second_bound t ht)
    (show (0 : ℝ) ∈ Icc 0 ηe from ⟨le_rfl, h.eta_pos.le⟩) hx
  simpa only [Real.norm_eq_abs, h.slope₁, sub_zero, abs_of_nonneg hx.1] using hm

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.305): the H-E
second-derivative bound gives the first outgoing edge slope modulus. -/
theorem edge_slope₂_bound {e : Edges} {ηe a b E₀ y : ℝ}
    (h : HasEdgeData e ηe a b E₀) (hy : y ∈ Icc 0 ηe) :
    |derivWithin e.r₂ (Icc 0 ηe) y - a| ≤ E₀ * y := by
  have hreg : ContDiffOn ℝ 1 (derivWithin e.r₂ (Icc 0 ηe)) (Icc 0 ηe) :=
    h.r₂_regular.derivWithin (uniqueDiffOn_Icc h.eta_pos) (by norm_num)
  have hd := hreg.differentiableOn (by norm_num)
  have hm := (convex_Icc (0 : ℝ) ηe).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using h.r₂_second_bound t ht)
    (show (0 : ℝ) ∈ Icc 0 ηe from ⟨le_rfl, h.eta_pos.le⟩) hy
  simpa only [Real.norm_eq_abs, h.slope₂, sub_zero, abs_of_nonneg hy.1] using hm

end CriticalCollapse.AxcLip
