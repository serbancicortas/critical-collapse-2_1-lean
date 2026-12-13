module

public import Mathlib

@[expose] public section

/-!
# B0-ONESIDE: continuous extension of all partials gives one-sided `C^k`

Source: L.371-373 (B0-ONESIDE, analysis lemma).

`C^k` on a closed or half-closed set is `ContDiffOn ℝ k` with within-set derivatives.
The general step (`contDiffOn_of_continuous_extension`) works on any convex set with nonempty
interior: a function that is `C^k` on the interior, continuous on the set, and whose derivatives
of order `1, …, k` extend continuously to the set, is `C^k` on the set.
-/

namespace CriticalCollapse.Calc

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Extension of a derivative to the boundary (local form of
`hasFDerivWithinAt_closure_of_tendsto_fderiv`): let `s` be convex with
`s ⊆ T ⊆ closure s`. If `f` has derivative `f' y` at every `y ∈ s`, and `f`, `f'` are continuous
on `T`, then `f` has derivative `f' x` within `T` at every `x ∈ T`. -/
theorem hasFDerivWithinAt_of_continuousOn_extension {s T : Set E} (s_conv : Convex ℝ s)
    (hsT : s ⊆ T) (hTs : T ⊆ closure s) {f : E → F} {f' : E → E →L[ℝ] F}
    (f_diff : ∀ y ∈ s, HasFDerivAt f (f' y) y) (f_cont : ContinuousOn f T)
    (f'_cont : ContinuousOn f' T) {x : E} (hx : x ∈ T) : HasFDerivWithinAt f (f' x) T x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε ε_pos
  obtain ⟨δ, δ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (f'_cont x hx) ε ε_pos
  set B := Metric.ball x δ
  have key : ∀ p : E × E, p ∈ (B ∩ s) ×ˢ (B ∩ s) →
      ‖f p.2 - f p.1 - f' x (p.2 - p.1)‖ ≤ ε * ‖p.2 - p.1‖ := by
    rintro ⟨u, v⟩ ⟨u_in, v_in⟩
    have conv : Convex ℝ (B ∩ s) := (convex_ball _ _).inter s_conv
    have hder : ∀ z ∈ B ∩ s, HasFDerivWithinAt f (f' z) (B ∩ s) z :=
      fun z hz => (f_diff z hz.2).hasFDerivWithinAt
    have bound : ∀ z ∈ B ∩ s, ‖f' z - f' x‖ ≤ ε := by
      intro z hz
      have := hδ (hsT hz.2) hz.1
      rw [dist_eq_norm] at this
      exact this.le
    exact conv.norm_image_sub_le_of_norm_hasFDerivWithin_le' hder bound u_in v_in
  have hmem : ∀ y ∈ B ∩ T, ‖f y - f x - f' x (y - x)‖ ≤ ε * ‖y - x‖ := by
    intro y hy
    have hcl : ((x, y) : E × E) ∈ closure ((B ∩ s) ×ˢ (B ∩ s)) := by
      rw [closure_prod_eq]
      have hsub : B ∩ closure s ⊆ closure (B ∩ s) := Metric.isOpen_ball.inter_closure
      exact ⟨hsub ⟨Metric.mem_ball_self δ_pos, hTs hx⟩, hsub ⟨hy.1, hTs hy.2⟩⟩
    have hmaps2 : MapsTo Prod.snd ((B ∩ s) ×ˢ (B ∩ s)) T := fun p hp => hsT hp.2.2
    have hmaps1 : MapsTo Prod.fst ((B ∩ s) ×ˢ (B ∩ s)) T := fun p hp => hsT hp.1.2
    have hc2 : ContinuousWithinAt (fun p : E × E => f p.2) ((B ∩ s) ×ˢ (B ∩ s)) (x, y) :=
      (f_cont y hy.2).comp continuous_snd.continuousWithinAt hmaps2
    have hc1 : ContinuousWithinAt (fun p : E × E => f p.1) ((B ∩ s) ×ˢ (B ∩ s)) (x, y) :=
      (f_cont x hx).comp continuous_fst.continuousWithinAt hmaps1
    have hlin : Continuous (fun p : E × E => f' x (p.2 - p.1)) :=
      (f' x).continuous.comp (continuous_snd.sub continuous_fst)
    refine ContinuousWithinAt.closure_le (f := fun p : E × E => ‖f p.2 - f p.1 - f' x (p.2 - p.1)‖)
      (g := fun p : E × E => ε * ‖p.2 - p.1‖) hcl ?_ ?_ key
    · exact ((hc2.sub hc1).sub hlin.continuousWithinAt).norm
    · exact (continuous_const.mul (continuous_snd.sub continuous_fst).norm).continuousWithinAt
  exact Metric.mem_nhdsWithin_iff.2 ⟨δ, δ_pos, fun y hy => hmem y ⟨hy.1, hy.2⟩⟩

/-- General form of B0-ONESIDE: let `T` be convex with nonempty interior and `k : ℕ`. If `g` is
`C^k` on `interior T`, continuous on `T`, and each derivative `D^j g` (`1 ≤ j ≤ k`) on the interior
extends continuously to `T`, then `g` is `C^k` on `T` (within-set derivatives). -/
theorem contDiffOn_of_continuous_extension {T : Set E} (hconv : Convex ℝ T)
    (hint : (interior T).Nonempty) {g : E → F} {k : ℕ}
    (hg : ContDiffOn ℝ k g (interior T)) (hgc : ContinuousOn g T)
    (hext : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ G : E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F,
      ContinuousOn G T ∧ EqOn G (iteratedFDerivWithin ℝ j g (interior T)) (interior T)) :
    ContDiffOn ℝ k g T := by
  have hopen : IsOpen (interior T) := isOpen_interior
  have hU : UniqueDiffOn ℝ (interior T) := hopen.uniqueDiffOn
  have hTcl : T ⊆ closure (interior T) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure
  have hext' : ∀ j : ℕ, ∃ G : E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F,
      j ≤ k → ContinuousOn G T ∧ EqOn G (iteratedFDerivWithin ℝ j g (interior T)) (interior T) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      refine ⟨fun x => (continuousMultilinearCurryFin0 ℝ E F).symm (g x), fun _ => ⟨?_, ?_⟩⟩
      · exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hgc
      · intro x _
        rw [iteratedFDerivWithin_zero_eq_comp]
        rfl
    · by_cases hjk : j ≤ k
      · obtain ⟨G, hG⟩ := hext j hj hjk
        exact ⟨G, fun _ => hG⟩
      · exact ⟨0, fun h => absurd h hjk⟩
  choose G hG using hext'
  have hTaylor : HasFTaylorSeriesUpToOn ((k : ℕ∞) : WithTop ℕ∞) g (fun x j => G j x) T := by
    refine ⟨?_, ?_, ?_⟩
    · -- zero term
      have heq : EqOn (fun x => (G 0 x).curry0) g (interior T) := by
        intro x hx
        simp only
        rw [(hG 0 (Nat.zero_le k)).2 hx, iteratedFDerivWithin_zero_eq_comp]
        simp
      have hc : ContinuousOn (fun x => (G 0 x).curry0) T :=
        (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
          (hG 0 (Nat.zero_le k)).1
      exact fun x hx => heq.of_subset_closure hc hgc interior_subset hTcl hx
    · intro m hm x hx
      have hm' : m < k := by exact_mod_cast hm
      have hm1 : m + 1 ≤ k := hm'
      -- derivative at interior points
      have hdiff : ∀ y ∈ interior T, HasFDerivAt (G m) (G (m + 1) y).curryLeft y := by
        intro y hy
        have hD : DifferentiableAt ℝ (iteratedFDerivWithin ℝ m g (interior T)) y :=
          ((hg.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hm') hU) y hy
            ).differentiableAt (hopen.mem_nhds hy)
        have hfd : fderiv ℝ (iteratedFDerivWithin ℝ m g (interior T)) y =
            (G (m + 1) y).curryLeft := by
          rw [← fderivWithin_of_isOpen hopen hy, fderivWithin_iteratedFDerivWithin,
            Function.comp_apply, ← (hG (m + 1) hm1).2 hy]
          rfl
        have h1 := hD.hasFDerivAt
        rw [hfd] at h1
        exact h1.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) (hG m hm'.le).2)
      have hcl : ContinuousOn (fun y => (G (m + 1) y).curryLeft) T :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).continuous.comp_continuousOn
          (hG (m + 1) hm1).1
      exact hasFDerivWithinAt_of_continuousOn_extension hconv.interior
        interior_subset hTcl hdiff (hG m hm'.le).1 hcl hx
    · intro m hm
      exact (hG m (by exact_mod_cast hm)).1
  exact_mod_cast hTaylor.contDiffOn

/-- B0-ONESIDE: let `I` be a nondegenerate
interval, `a < 0` and `f ∈ C^k(I × (a, 0))`. Suppose all partial derivatives `∂^β f` with
`|β| ≤ k` extend continuously to `I × (a, 0]`: for `β = 0` this says `f` is continuous on
`I × (a, 0]` (the values of `f` on `V = 0` are the continuous extension), and for `1 ≤ j ≤ k` the
`j`-th derivative `D^j f` on `I × (a, 0)` (whose components are the `∂^β f`, `|β| = j`) extends
continuously to `I × (a, 0]`. Then `f` is `C^k` on `I × (a, 0]` in the one-sided sense. -/
theorem b0Oneside_contDiffOn {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial) {a : ℝ}
    (ha : a < 0) (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f (I ×ˢ Ioo a 0))
    (hf0 : ContinuousOn f (I ×ˢ Ioc a 0))
    (hext : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∃ F : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ,
        ContinuousOn F (I ×ˢ Ioc a 0) ∧
          EqOn F (iteratedFDerivWithin ℝ j f (I ×ˢ Ioo a 0)) (I ×ˢ Ioo a 0)) :
    ContDiffOn ℝ k f (I ×ˢ Ioc a 0) := by
  have hIint : (interior I).Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hInt
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (nonempty_Ioo.2 h).mono (isOpen_Ioo.subset_interior_iff.2
        fun z hz => hI.out hx hy ⟨hz.1.le, hz.2.le⟩)
    · exact (nonempty_Ioo.2 h).mono (isOpen_Ioo.subset_interior_iff.2
        fun z hz => hI.out hy hx ⟨hz.1.le, hz.2.le⟩)
  have hintT : interior (I ×ˢ Ioc a 0) = interior I ×ˢ Ioo a 0 := by
    rw [interior_prod_eq, interior_Ioc]
  have hsub : interior (I ×ˢ Ioc a 0) ⊆ I ×ˢ Ioo a 0 := by
    rw [hintT]; exact prod_mono interior_subset subset_rfl
  refine contDiffOn_of_continuous_extension (hI.convex.prod (convex_Ioc a 0))
    (by rw [hintT]; exact hIint.prod (nonempty_Ioo.2 ha)) (hf.mono hsub) hf0 ?_
  intro j hj1 hjk
  obtain ⟨F, hFc, hFeq⟩ := hext j hj1 hjk
  refine ⟨F, hFc, fun y hy => ?_⟩
  rw [hFeq (hsub hy)]
  apply iteratedFDerivWithin_congr_set
  have h1 : I ×ˢ Ioo a 0 ∈ 𝓝 y := mem_of_superset (isOpen_interior.mem_nhds hy) hsub
  have h2 : interior (I ×ˢ Ioc a 0) ∈ 𝓝 y := isOpen_interior.mem_nhds hy
  filter_upwards [h1, h2] with z hz1 hz2
  exact propext ⟨fun _ => hz2, fun _ => hz1⟩

end CriticalCollapse.Calc
