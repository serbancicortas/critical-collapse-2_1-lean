module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

/-!
# B0-SCHWARZ: mixed partials on a product of intervals

Source: L.203-208 (B0-SCHWARZ, analysis lemma).
-/

namespace CriticalCollapse.Calc

open Set Filter Topology

/-- A nontrivial interval accumulates at each of its points: `𝓝[J \ {V}] V` is not trivial. -/
theorem nhdsWithin_diff_singleton_neBot_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    (hJnt : J.Nontrivial) {V : ℝ} (hV : V ∈ J) : (𝓝[J \ {V}] V).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  obtain ⟨W, hW, hWV⟩ := hJnt.exists_ne V
  rcases lt_or_gt_of_ne hWV with h | h
  · have hsub : Ico W V ⊆ J \ {V} := fun x hx =>
      ⟨hJ.out hW hV ⟨hx.1, hx.2.le⟩, ne_of_lt hx.2⟩
    exact closure_mono hsub (by rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩)
  · have hsub : Ioc V W ⊆ J \ {V} := fun x hx =>
      ⟨hJ.out hV hW ⟨hx.1.le, hx.2⟩, ne_of_gt hx.1⟩
    exact closure_mono hsub (by rw [closure_Ioc h.ne]; exact ⟨le_rfl, h.le⟩)

/-- Graph node B0-SCHWARZ: let `R = I × J` be a
product of intervals (`I`, `J` order-connected, so open, closed or half-closed at either end; `J`
nondegenerate so that `∂_V` is meaningful). If `g`, `∂_u g = gu`, `∂_V g = gv` and
`∂_V ∂_u g = gvu` exist and are continuous on `R`, then `∂_u ∂_V g` exists on `R` and equals
`∂_V ∂_u g`.

The partial derivatives are one-variable derivatives of the slices `s ↦ g (s, V)` and
`t ↦ g (u, t)`, taken within the interval (one-sided at an endpoint that belongs to it). -/
theorem b0Schwarz_mixedPartials {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hJnt : J.Nontrivial) {g gu gv gvu : ℝ × ℝ → ℝ}
    (_hg : ContinuousOn g (I ×ˢ J)) (_hgu_cont : ContinuousOn gu (I ×ˢ J))
    (_hgv_cont : ContinuousOn gv (I ×ˢ J)) (hgvu_cont : ContinuousOn gvu (I ×ˢ J))
    (hgu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => g (s, p.2)) (gu p) I p.1)
    (hgv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => g (p.1, t)) (gv p) J p.2)
    (hgvu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => gu (p.1, t)) (gvu p) J p.2) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => gv (s, p.2)) (gvu p) I p.1 := by
  rintro ⟨u, V⟩ ⟨hu, hV⟩
  simp only at hu hV ⊢
  set c := gvu (u, V) with hc
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hgvu_cont (u, V) ⟨hu, hV⟩) ε hε
  have hA : Convex ℝ (I ∩ Metric.ball u δ) := hI.convex.inter (convex_ball u δ)
  have hB : Convex ℝ (J ∩ Metric.ball V δ) := hJ.convex.inter (convex_ball V δ)
  have hbd : ∀ s ∈ I ∩ Metric.ball u δ, ∀ τ ∈ J ∩ Metric.ball V δ, ‖gvu (s, τ) - c‖ ≤ ε := by
    intro s hs τ hτ
    have h1 := hδc (x := (s, τ)) ⟨hs.1, hτ.1⟩ (by
      rw [Prod.dist_eq]; exact max_lt hs.2 hτ.2)
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    exact h1.le
  have hinner : ∀ s ∈ I ∩ Metric.ball u δ, ∀ t ∈ J ∩ Metric.ball V δ,
      ‖gu (s, t) - gu (s, V) - c * (t - V)‖ ≤ ε * ‖t - V‖ := by
    intro s hs t ht
    have hVB : V ∈ J ∩ Metric.ball V δ := ⟨hV, Metric.mem_ball_self hδ⟩
    have hderiv : ∀ τ ∈ J ∩ Metric.ball V δ, HasDerivWithinAt (fun τ => gu (s, τ) - c * τ)
        (gvu (s, τ) - c) (J ∩ Metric.ball V δ) τ := by
      intro τ hτ
      have h1 : HasDerivWithinAt (fun τ => gu (s, τ)) (gvu (s, τ)) J τ :=
        hgvu (s, τ) ⟨hs.1, hτ.1⟩
      have h2 : HasDerivWithinAt (fun τ => c * τ) c (J ∩ Metric.ball V δ) τ := by
        simpa using (hasDerivWithinAt_id τ (J ∩ Metric.ball V δ)).const_mul c
      exact (h1.mono inter_subset_left).sub h2
    have key := hB.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun τ hτ => hbd s hs τ hτ) hVB ht
    convert key using 2
    ring
  have houter : ∀ u' ∈ I ∩ Metric.ball u δ, ∀ t ∈ J ∩ Metric.ball V δ,
      ‖(g (u', t) - g (u', V)) - (g (u, t) - g (u, V)) - c * (t - V) * (u' - u)‖ ≤
        ε * ‖t - V‖ * ‖u' - u‖ := by
    intro u' hu' t ht
    have huA : u ∈ I ∩ Metric.ball u δ := ⟨hu, Metric.mem_ball_self hδ⟩
    have hderiv : ∀ s ∈ I ∩ Metric.ball u δ,
        HasDerivWithinAt (fun s => g (s, t) - g (s, V) - c * (t - V) * s)
          (gu (s, t) - gu (s, V) - c * (t - V)) (I ∩ Metric.ball u δ) s := by
      intro s hs
      have h1 : HasDerivWithinAt (fun s => g (s, t)) (gu (s, t)) I s := hgu (s, t) ⟨hs.1, ht.1⟩
      have h2 : HasDerivWithinAt (fun s => g (s, V)) (gu (s, V)) I s := hgu (s, V) ⟨hs.1, hV⟩
      have h3 : HasDerivWithinAt (fun s => c * (t - V) * s) (c * (t - V))
          (I ∩ Metric.ball u δ) s := by
        simpa using (hasDerivWithinAt_id s (I ∩ Metric.ball u δ)).const_mul (c * (t - V))
      exact ((h1.mono inter_subset_left).sub (h2.mono inter_subset_left)).sub h3
    have key := hA.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun s hs => hinner s hs t ht) huA hu'
    convert key using 2
    ring
  have hne := nhdsWithin_diff_singleton_neBot_of_ordConnected hJ hJnt hV
  filter_upwards [inter_mem_nhdsWithin I (Metric.ball_mem_nhds u hδ)] with u' hu'
  have hlim : Tendsto (fun t => slope (fun t => g (u', t)) V t - slope (fun t => g (u, t)) V t
      - (u' - u) * c) (𝓝[J \ {V}] V) (𝓝 (gv (u', V) - gv (u, V) - (u' - u) * c)) :=
    ((hasDerivWithinAt_iff_tendsto_slope.1 (hgv (u', V) ⟨hu'.1, hV⟩)).sub
      (hasDerivWithinAt_iff_tendsto_slope.1 (hgv (u, V) ⟨hu, hV⟩))).sub tendsto_const_nhds
  have hev : ∀ᶠ t in 𝓝[J \ {V}] V, ‖slope (fun t => g (u', t)) V t
      - slope (fun t => g (u, t)) V t - (u' - u) * c‖ ≤ ε * ‖u' - u‖ := by
    filter_upwards [inter_mem_nhdsWithin (J \ {V}) (Metric.ball_mem_nhds V hδ)] with t ht
    have htV : t - V ≠ 0 := sub_ne_zero.2 ht.1.2
    have hX := houter u' hu' t ⟨ht.1.1, ht.2⟩
    rw [slope_def_field, slope_def_field]
    have hrw : (g (u', t) - g (u', V)) / (t - V) - (g (u, t) - g (u, V)) / (t - V)
        - (u' - u) * c = ((g (u', t) - g (u', V)) - (g (u, t) - g (u, V))
          - c * (t - V) * (u' - u)) / (t - V) := by
      field_simp
    rw [hrw, norm_div, div_le_iff₀ (norm_pos_iff.2 htV)]
    calc _ ≤ ε * ‖t - V‖ * ‖u' - u‖ := hX
      _ = ε * ‖u' - u‖ * ‖t - V‖ := by ring
  have := le_of_tendsto hlim.norm hev
  simpa [smul_eq_mul, mul_comm] using this

/-- Bridge to the frozen carrier: if `f` is differentiable within the product `I × J` at `p`,
then the `u`-slice of `f` through `p` has derivative `partialU (I ×ˢ J) f p` within `I`. -/
theorem hasDerivWithinAt_slice_partialU {I J : Set ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.2 ∈ J) (hf : DifferentiableWithinAt ℝ f (I ×ˢ J) p) :
    HasDerivWithinAt (fun s => f (s, p.2)) (partialU (I ×ˢ J) f p) I p.1 := by
  have hl : HasDerivWithinAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) I p.1 :=
    (hasDerivWithinAt_id p.1 I).prodMk (hasDerivWithinAt_const p.1 I p.2)
  have hmaps : MapsTo (fun s : ℝ => (s, p.2)) I (I ×ˢ J) := fun s hs => ⟨hs, hp⟩
  have hf' : HasFDerivWithinAt f (fderivWithin ℝ f (I ×ˢ J) p) (I ×ˢ J) (p.1, p.2) :=
    hf.hasFDerivWithinAt
  exact hf'.comp_hasDerivWithinAt p.1 hl hmaps

/-- Bridge to the frozen carrier: if `f` is differentiable within the product `I × J` at `p`,
then the `V`-slice of `f` through `p` has derivative `partialV (I ×ˢ J) f p` within `J`. -/
theorem hasDerivWithinAt_slice_partialV {I J : Set ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.1 ∈ I) (hf : DifferentiableWithinAt ℝ f (I ×ˢ J) p) :
    HasDerivWithinAt (fun t => f (p.1, t)) (partialV (I ×ˢ J) f p) J p.2 := by
  have hl : HasDerivWithinAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) J p.2 :=
    (hasDerivWithinAt_const p.2 J p.1).prodMk (hasDerivWithinAt_id p.2 J)
  have hmaps : MapsTo (fun t : ℝ => (p.1, t)) J (I ×ˢ J) := fun t ht => ⟨hp, ht⟩
  have hf' : HasFDerivWithinAt f (fderivWithin ℝ f (I ×ˢ J) p) (I ×ˢ J) (p.1, p.2) :=
    hf.hasFDerivWithinAt
  exact hf'.comp_hasDerivWithinAt p.2 hl hmaps

end CriticalCollapse.Calc
