module

public import CriticalCollapse.Proofs.Inv216.Cone
public import CriticalCollapse.Proofs.Ctx202.MetricFactors
public import CriticalCollapse.Proofs.GtCt14b.Linear

/-!
# GT-CT-MAIN#contraction: cone-radius differences

 (step 4', item 2): on the cone `∂_v = ½(∂_t + ∂_ρ)`, so
`‖Δϱ‖_{C²} ≤ |Δr|₀ + |Δr|₁ + |Δr|₂`; with the centre conditions each of the three terms is
bounded by `|Δr|₂` (for `δ ≤ 1`).  We prove the sharper bound `‖Δϱ‖_{C²} ≤ |Δr|₂`, which implies
the source's `3|Δr|₂`.
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set YClass GtCt14 Loc4 Loc4b GtMisc
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-MAIN#contraction: for two `𝒰_J` solutions on
`Δ(0,δ)`, `δ ≤ 1`, the cone radii `ϱ_i(v) = r_i(v/2,v/2)` satisfy
`‖ϱ_1 - ϱ_2‖_{C²([0,δ])} ≤ |r_1 - r_2|₂`. -/
theorem coneDiff_ckNorm {Λ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : X ∈ classUJ Λ F 0 δ) (hY : Y ∈ classUJ Λ G 0 δ) :
    ckNorm 2 δ (fun v => GtCore148.centreConeRadius X v - GtCore148.centreConeRadius Y v) ≤
      fieldOrderNorm 2 (deltaJ 0 δ) (fun q => X.1 q - Y.1 q) := by
  set D := deltaJ 0 δ with hD
  set R := fieldOrderNorm 2 D (fun q => X.1 q - Y.1 q) with hR
  have hR0 : 0 ≤ R := fieldOrderNorm_nonneg _ _ _
  have hu := uniqueDiffOn_deltaJ 0 hδ
  have hX3 : ContDiffOn ℝ 3 X.1 D := hX.1
  have hY3 : ContDiffOn ℝ 3 Y.1 D := hY.1
  set g : ℝ × ℝ → ℝ := fun q => X.1 q - Y.1 q with hg
  have hg2 : ContDiffOn ℝ 2 g D := (hX3.of_le (by norm_num)).sub (hY3.of_le (by norm_num))
  have dX : DifferentiableOn ℝ X.1 D := hX3.differentiableOn (by norm_num)
  have dY : DifferentiableOn ℝ Y.1 D := hY3.differentiableOn (by norm_num)
  have hpdg : ∀ d, EqOn (pd D d g) (fun q => pd D d X.1 q - pd D d Y.1 q) D := fun d =>
    GtCt14.pd_sub hu d dX dY
  have hmet := fun p hp => gtCt14L_metricDifferenceBounds hδ hδ1 hX hY p hp
  have hfun : (fun v => GtCore148.centreConeRadius X v - GtCore148.centreConeRadius Y v) =
      fun v : ℝ => g (v / 2, v / 2) := rfl
  rw [hfun]
  refine ckNorm_le hR0 fun j hj x hx => ?_
  have hp : ((x / 2, x / 2) : ℝ × ℝ) ∈ D := Inv216.cone_mem hx
  interval_cases j
  · simp only [iteratedDerivWithin_zero]
    have := (hmet _ hp).2.1
    exact this
  · have e := Inv216.iteratedDerivWithin_cone hδ 1 (hg2.of_le (by norm_num)) hx
    rw [e]
    simp only [Function.iterate_one]
    have h1 := (hmet _ hp).2.2.2.2.1
    have h2 := (hmet _ hp).2.2.2.2.2
    unfold Inv216.half
    rw [hpdg true hp, hpdg false hp]
    change |1 / 2 * ((partialU D X.1 _ - partialU D Y.1 _) + (partialV D X.1 _ - partialV D Y.1 _))|
      ≤ R
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_add_le (partialU D X.1 (x / 2, x / 2) - partialU D Y.1 (x / 2, x / 2))
      (partialV D X.1 (x / 2, x / 2) - partialV D Y.1 (x / 2, x / 2))
    linarith
  · have e := Inv216.iteratedDerivWithin_cone hδ 2 hg2 hx
    rw [e]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    have hb := fun i j => Ctx202.second_pd_le_orderNorm (t₀ := 0) hδ hg2 i j hp
    have hh : ∀ d, |pd D d (Inv216.half D g) (x / 2, x / 2)| ≤ R := by
      intro d
      rw [Inv216.pd_half hδ hg2 d hp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      have := abs_add_le (pd D d (pd D true g) (x / 2, x / 2)) (pd D d (pd D false g) (x / 2, x / 2))
      have a1 := hb d true
      have a2 := hb d false
      linarith
    unfold Inv216.half
    have := abs_add_le (pd D true (fun q => 1 / 2 * (pd D true g q + pd D false g q)) (x / 2, x / 2))
      (pd D false (fun q => 1 / 2 * (pd D true g q + pd D false g q)) (x / 2, x / 2))
    have t1 := hh true
    have t2 := hh false
    unfold Inv216.half at t1 t2
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith

end CriticalCollapse.Ctr220
