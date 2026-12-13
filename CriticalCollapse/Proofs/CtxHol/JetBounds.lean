module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set Metric

/-- Graph node CTX-HOL: a smooth expression on a
compact convex set of low-order jets has uniform sup and Lipschitz bounds. Its
constant is chosen before any spacetime field taking values in that set. -/
theorem ctxHol_compact_C1_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U S : Set E} {f : E → F} (hU : IsOpen U) (hS : IsCompact S)
    (hconv : Convex ℝ S) (hsub : S ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ S, ‖f x‖ ≤ C) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  have hdf : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hdf.mono hsub)
  let C := max 0 (max A B)
  have hAC : A ≤ C := (le_max_left A B).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right A B).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, fun x hx => (hA x hx).trans hAC, fun x hx y hy => ?_⟩
  exact hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf.differentiableOn one_ne_zero z (hsub hz)).differentiableAt (hU.mem_nhds (hsub hz)))
    (fun z hz => (hB z hz).trans hBC) hy hx

/-- The low-order scalar jet `(r,r_u,r_v,phi_u,phi_v,r_uu,r_uv)`
used in the `u` transport equation. Source:.
The `v` equation uses the same carrier with the two directions interchanged. -/
abbrev ScalarJet := Fin 7 → ℝ

/-- The domain of the rational scalar transport coefficients, with positive
radius. Source: (`r >= r0 > 0`). -/
def positiveScalarJets : Set ScalarJet := {x | 0 < x 0}

/-- The bounded low-order jet region determined only by `(r0,k_Q)`.
Source:. The norm on the finite jet is the maximum
of its components, so the ball records exactly the corresponding component bounds. -/
def scalarJetBox (r₀ k : ℝ) : Set ScalarJet :=
  closedBall 0 k ∩ {x | r₀ ≤ x 0}

/-- The linear coefficient and top-order-free source of the scalar equation,
as functions of the low-order jet. Source: and L.504–506.
The first component is `-A`, and the second component is `b_phi`. -/
noncomputable def scalarCoefficients (x : ScalarJet) : ℝ × ℝ :=
  let F := -(x 1 * x 4 + x 2 * x 3) / (2 * x 0)
  (-(x 2 / (2 * x 0)),
    -(x 5 * x 4 + x 1 * F + x 6 * x 3) / (2 * x 0) +
      (x 1 * x 4 + x 2 * x 3) * x 1 / (2 * x 0 ^ 2))

/-- Graph node CTX-HOL: the scalar coefficients
are smooth wherever the radius is positive. -/
theorem ctxHol_scalarCoefficients_smooth :
    ContDiffOn ℝ 1 scalarCoefficients positiveScalarJets := by
  unfold scalarCoefficients
  apply ContDiffOn.prodMk
  · apply ContDiffOn.neg
    apply ContDiffOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact mul_ne_zero (by norm_num) (ne_of_gt hx)
  · apply ContDiffOn.add
    · apply ContDiffOn.div
      · apply ContDiffOn.neg
        apply ContDiffOn.add
        · apply ContDiffOn.add (by fun_prop)
          apply ContDiffOn.mul (by fun_prop)
          apply ContDiffOn.div (by fun_prop) (by fun_prop)
          intro x hx
          exact mul_ne_zero (by norm_num) (ne_of_gt hx)
        · fun_prop
      · fun_prop
      · intro x hx
        exact mul_ne_zero (by norm_num) (ne_of_gt hx)
    · apply ContDiffOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt hx))

/-- Graph node CTX-HOL: uniform bounds for any
`C¹` low-order jet expression on the source's positive-radius jet box. -/
theorem ctxHol_scalarJet_uniform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ScalarJet → F) (hf : ContDiffOn ℝ 1 f positiveScalarJets)
    (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ scalarJetBox r₀ k, ‖f x‖ ≤ C) ∧
      ∀ x ∈ scalarJetBox r₀ k, ∀ y ∈ scalarJetBox r₀ k,
        ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hclosed : IsClosed {x : ScalarJet | r₀ ≤ x 0} :=
    isClosed_le continuous_const (by fun_prop)
  have hcpt : IsCompact (scalarJetBox r₀ k) := (isCompact_closedBall 0 k).inter_right hclosed
  have hconv : Convex ℝ (scalarJetBox r₀ k) := by
    apply (convex_closedBall (0 : ScalarJet) k).inter
    intro x hx y hy a b ha hb hab
    change r₀ ≤ a * x 0 + b * y 0
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    nlinarith
  exact ctxHol_compact_C1_bound
    (isOpen_lt continuous_const (by fun_prop)) hcpt hconv
    (fun x hx => lt_of_lt_of_le hr₀ hx.2) hf

/-- Graph node CTX-HOL: one constant chosen only
from `(r0,k_Q)` bounds both scalar coefficients and their Lipschitz constants on
all allowed low-order jets. In particular the scalar source has no top-order sup factor. -/
theorem ctxHol_scalarCoefficients_uniform (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ scalarJetBox r₀ k, ‖scalarCoefficients x‖ ≤ C) ∧
      ∀ x ∈ scalarJetBox r₀ k, ∀ y ∈ scalarJetBox r₀ k,
        ‖scalarCoefficients x - scalarCoefficients y‖ ≤ C * ‖x - y‖ := by
  exact ctxHol_scalarJet_uniform scalarCoefficients ctxHol_scalarCoefficients_smooth r₀ k hr₀

/-- The scalar first-derivative equation has coefficient `-r_v/(2r)`
and source `-r_u phi_v/(2r)`. Source:.
It is independent of the transported first scalar derivative. -/
noncomputable def scalarFirstCoefficients (x : ScalarJet) : ℝ × ℝ :=
  (-(x 2 / (2 * x 0)), -(x 1 * x 4) / (2 * x 0))

/-- The scalar wave forcing as a low-order jet expression.
Source:. -/
noncomputable def scalarWaveValue (x : ScalarJet) : ℝ :=
  -(x 1 * x 4 + x 2 * x 3) / (2 * x 0)

/-- Graph node CTX-HOL: the first-order scalar
coefficients are smooth on the positive-radius jet domain. -/
theorem ctxHol_scalarFirstCoefficients_smooth :
    ContDiffOn ℝ 1 scalarFirstCoefficients positiveScalarJets := by
  unfold scalarFirstCoefficients
  apply ContDiffOn.prodMk
  · apply ContDiffOn.neg
    exact ContDiffOn.div (by fun_prop) (by fun_prop)
      (fun x hx => mul_ne_zero (by norm_num) (ne_of_gt hx))
  · apply ContDiffOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => mul_ne_zero (by norm_num) (ne_of_gt hx)

/-- Graph node CTX-HOL: the scalar wave forcing
is smooth on the positive-radius low-order jet domain. -/
theorem ctxHol_scalarWaveValue_smooth :
    ContDiffOn ℝ 1 scalarWaveValue positiveScalarJets := by
  unfold scalarWaveValue
  apply ContDiffOn.div (by fun_prop) (by fun_prop)
  exact fun x hx => mul_ne_zero (by norm_num) (ne_of_gt hx)

end CriticalCollapse.CtxHol
