module

public import CriticalCollapse.Proofs.AxcEU.CornerNecessity
public import CriticalCollapse.Proofs.AxcEU.UniquenessIF

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 8 L.341):
a continuous scalar field on the original quadrant retains its corner
limit after bundling and restriction to any smaller positive quadrant. -/
theorem hasCornerValue_restrict_bundle {η θ : ℝ} {f : ℝ × ℝ → ℝ}
    (hη : 0 < η) (ht : θ ≤ η) (hf : ContinuousOn f (quadrant η))
    (hb : AxcGeo2.IsTransportField η f) :
    HasCornerValue (restrictField ht (bundleField hb)) (f (0, 0)) := by
  intro ε hε
  have hh := hf (0, 0) ⟨⟨le_rfl, hη.le⟩, ⟨le_rfl, hη.le⟩⟩
  rw [Metric.continuousWithinAt_iff] at hh
  obtain ⟨δ, hδ, hd⟩ := hh ε hε
  refine ⟨δ / 2, by positivity, ?_⟩
  intro z hx hy
  have hz := quadrant_mono ht z.2.1
  have hdist : dist z.1 (0, 0) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg z.2.1.1.1,
      abs_of_nonneg z.2.1.2.1]
    exact (max_le hx hy).trans_lt (by linarith)
  simpa only [restrictField, BoundedContinuousFunction.compContinuous_apply,
    bundleField_apply, ContinuousMap.coe_mk, Real.dist_eq] using hd hz hdist

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(d), L.296,L.341):
J1' is necessary for every C1-class solution with H-E traces. No source
ball, geometric smallness, second scalar derivative or regular comparison
solution is a hypothesis: restriction supplies the required small ball. -/
theorem gtAxcExistence_cornerNecessary {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (X : AxcGeo2.C1Class η Λ)
    (hηe : η ≤ ηe) (hXE : HasIFEdges η e X.r X.ω X.φ) :
    b * e.q₂ 0 = a * e.p₁ 0 := by
  have hX := (AxcGeo2.gtAxcIfForm X).1
  let U := bundleInput hX
  let Q := bundleField hX.q_field
  let G := max ‖U.gr‖ ‖U.gω‖
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans (le_max_left _ _)
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hU : InBall ‖U.p‖ G U := ⟨le_max_left _ _, le_max_right _ _, le_rfl⟩
  have hIF := bundleInput_ifSystem he X.eta_pos hηe hX hXE
  let θ := min η ((1 / 50) * min a b / (E₀ + G + 1))
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min X.eta_pos (div_pos (mul_pos (by norm_num) (lt_min he.a_pos he.b_pos)) (by positivity))
  have ht : θ ≤ η := min_le_left _ _
  have hgeo : (E₀ + G) * θ ≤ (1 / 50) * min a b := by
    have hh := (le_div_iff₀ (by positivity : 0 < E₀ + G + 1)).mp
      (show θ ≤ (1 / 50) * min a b / (E₀ + G + 1) from min_le_right _ _)
    nlinarith [hθ]
  have hp := hasCornerValue_restrict_bundle X.eta_pos ht X.continuous_p hX.p_field
  have hq := hasCornerValue_restrict_bundle X.eta_pos ht X.continuous_q hX.q_field
  rw [hXE.p₁ 0 ⟨le_rfl, X.eta_pos.le⟩] at hp
  rw [hXE.q₂ 0 ⟨le_rfl, X.eta_pos.le⟩] at hq
  exact AxcEU.gtAxcExistence_cornerNecessary he hθ (ht.trans hηe)
    (restrictInput ht U) (restrictInput_inBall ht hU) hgeo
    (restrictField ht Q) (ifSystem_restrict ht hIF) hp hq

end CriticalCollapse.AxcEU2
