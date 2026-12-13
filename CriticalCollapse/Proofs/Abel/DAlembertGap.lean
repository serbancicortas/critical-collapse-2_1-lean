module

public import CriticalCollapse.Proofs.Abel.DAlembert
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GT-CT-D1: the `k = 0` clause is not a classical statement (source-gap witness)

Source: L.311: "For `H ∈ Cᵏ` (`k ≥ 0`), `D[H]` is the unique
`C^{k+1}` solution of `D_ρρ − D_tt = H` …". For `k = 0` the operator `D` does not produce `C²`
functions: with `H(σ,τ) = |σ + τ|` (continuous), `D[H] ∉ C²(Δ_J)` for `J = [−2, 4]`, so the
equation `D_ρρ − D_tt = H` cannot hold classically. Along `t = −1/2`,
`∂_ρ D = ½ρ|t+ρ| + ¼(B(t+ρ) − B(t−ρ))`, `B' = |·|`, which is not differentiable at `ρ = 1/2`.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- `B(u) := ∫₀^u |s| ds`, an antiderivative of `|·|` (auxiliary). -/
noncomputable def gapB (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, |s|

/-- `𝔅(u) := ∫₀^u B` (auxiliary). -/
noncomputable def gapBB (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, gapB s

lemma hasDerivAt_gapB (u : ℝ) : HasDerivAt gapB |u| u :=
  (continuous_abs.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma continuous_gapB : Continuous gapB :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_gapB u).continuousAt

lemma hasDerivAt_gapBB (u : ℝ) : HasDerivAt gapBB (gapB u) u :=
  (continuous_gapB.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma gap_inner (σ a c : ℝ) :
    ∫ τ in a..c, |σ + τ| = gapB (σ + c) - gapB (σ + a) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => |x|) σ, gapB, gapB,
    intervalIntegral.integral_interval_sub_left (continuous_abs.intervalIntegrable _ _)
      (continuous_abs.intervalIntegrable _ _)]

lemma gap_closedForm (ρ t : ℝ) :
    sideD (fun q => |q.1 + q.2|) (ρ, t) =
      (1 / 2) * (ρ * gapB (t + ρ) - (1 / 2) * (gapBB (t + ρ) - gapBB (t - ρ))) := by
  simp only [sideD]
  have h1 : ∀ σ : ℝ, ∫ τ in (t - (ρ - σ))..(t + (ρ - σ)), |σ + τ| =
      gapB (t + ρ) - gapB (2 * σ + (t - ρ)) := fun σ => by
    rw [gap_inner]; ring_nf
  simp only [h1]
  have hi : IntervalIntegrable (fun σ => gapB (2 * σ + (t - ρ))) volume 0 ρ :=
    (continuous_gapB.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_add (fun x => gapB x)
      (by norm_num : (2 : ℝ) ≠ 0)]
  have h2 : ∫ x in (2 * 0 + (t - ρ))..(2 * ρ + (t - ρ)), gapB x = gapBB (t + ρ) - gapBB (t - ρ) := by
    rw [gapBB, gapBB, intervalIntegral.integral_interval_sub_left
      (continuous_gapB.intervalIntegrable _ _) (continuous_gapB.intervalIntegrable _ _)]
    ring_nf
  rw [h2, smul_eq_mul, smul_eq_mul]
  ring

/-- `∂_ρ D[H](ρ,t)` for `H = |σ + τ|`. -/
noncomputable def gapDeriv (t ρ : ℝ) : ℝ :=
  (1 / 2) * (gapB (t + ρ) + ρ * |t + ρ| - (1 / 2) * (gapB (t + ρ) + gapB (t - ρ)))

lemma hasDerivAt_gap (t ρ : ℝ) :
    HasDerivAt (fun r => sideD (fun q => |q.1 + q.2|) (r, t)) (gapDeriv t ρ) ρ := by
  simp only [gap_closedForm]
  have hp : HasDerivAt (fun r => t + r) 1 ρ := (hasDerivAt_id ρ).const_add t
  have hm : HasDerivAt (fun r => t - r) (-1) ρ := (hasDerivAt_id ρ).const_sub t
  have hB := (hasDerivAt_gapB (t + ρ)).comp ρ hp
  have hBB1 := (hasDerivAt_gapBB (t + ρ)).comp ρ hp
  have hBB2 := (hasDerivAt_gapBB (t - ρ)).comp ρ hm
  have := (((hasDerivAt_id ρ).mul hB).sub ((hBB1.sub hBB2).const_mul (1 / 2))).const_mul (1 / 2)
  refine this.congr_deriv ?_
  simp only [gapDeriv, Function.comp_def, id]
  ring

lemma not_differentiableAt_gapDeriv : ¬ DifferentiableAt ℝ (gapDeriv (-(1 / 2))) (1 / 2) := by
  intro hg
  have hB1 : DifferentiableAt ℝ (fun ρ : ℝ => gapB (-(1 / 2) + ρ)) (1 / 2) :=
    ((hasDerivAt_gapB _).comp _ ((hasDerivAt_id _).const_add _)).differentiableAt
  have hB2 : DifferentiableAt ℝ (fun ρ : ℝ => gapB (-(1 / 2) - ρ)) (1 / 2) :=
    ((hasDerivAt_gapB _).comp _ ((hasDerivAt_id _).const_sub _)).differentiableAt
  have hk : DifferentiableAt ℝ (fun ρ : ℝ => ρ * |-(1 / 2) + ρ|) (1 / 2) := by
    have := ((hg.const_mul 2).sub hB1).add ((hB1.add hB2).const_mul (1 / 2))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_)
    simp only [gapDeriv, Pi.add_apply, Pi.sub_apply]
    ring
  have hinv : DifferentiableAt ℝ (fun ρ : ℝ => ρ⁻¹) (1 / 2) :=
    differentiableAt_inv (by norm_num)
  have habs : DifferentiableAt ℝ (fun ρ : ℝ => |-(1 / 2) + ρ|) (1 / 2) := by
    refine (hk.mul hinv).congr_of_eventuallyEq ?_
    have : ∀ᶠ ρ in 𝓝 (1 / 2 : ℝ), ρ ≠ 0 := eventually_ne_nhds (by norm_num)
    filter_upwards [this] with ρ hρ
    simp only [Pi.mul_apply]
    field_simp
  have h0 : DifferentiableAt ℝ (fun x : ℝ => |-(1 / 2) + (x + 1 / 2)|) 0 := by
    have hc : DifferentiableAt ℝ (fun x : ℝ => x + 1 / 2) 0 :=
      differentiableAt_id.add_const _
    have habs' : DifferentiableAt ℝ (fun ρ : ℝ => |-(1 / 2) + ρ|) ((fun x : ℝ => x + 1 / 2) 0) := by
      simpa using habs
    exact habs'.comp (0 : ℝ) hc
  apply not_differentiableAt_abs_zero
  refine h0.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only
  ring_nf

/-- Graph node GT-CT-D1, source-gap witness for the `k = 0` clause:
`H(σ,τ) := |σ + τ|` is continuous (`H ∈ C⁰`), but `D[H]` is not `C²` on the sideways triangle
`Δ_J`, `J = [−2, 4]`; hence `D[H]` is not a classical solution of `D_ρρ − D_tt = H` there. -/
theorem gtCtD1_k0_not_C2 :
    Continuous (fun q : ℝ × ℝ => |q.1 + q.2|) ∧
    ¬ ContDiffOn ℝ 2 (sideD (fun q : ℝ × ℝ => |q.1 + q.2|)) (sideTriangle (-2) 6) := by
  refine ⟨(continuous_fst.add continuous_snd).abs, fun hC => ?_⟩
  set f : ℝ → ℝ := fun r => sideD (fun q : ℝ × ℝ => |q.1 + q.2|) (r, -(1 / 2)) with hf
  have hL : ContDiffOn ℝ 2 f (Ioo 0 (3 / 2)) := by
    refine hC.comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
    intro r hr
    simp only [sideTriangle, mem_ofPred_eq]
    refine ⟨hr.1.le, ?_, ?_, ?_⟩ <;> linarith [hr.1, hr.2]
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioo 0 (3 / 2)) :=
    hL.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdf : deriv f = gapDeriv (-(1 / 2)) := funext fun ρ => (hasDerivAt_gap _ ρ).deriv
  rw [hdf] at hd
  exact not_differentiableAt_gapDeriv
    ((hd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩))

end CriticalCollapse.Abel
