module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology

/-- Graph node BNC-05#trace: the
uniform first-derivative bound on the actual segment to the moving top edge
gives the stated trace-distance estimate. All derivatives are within the segment. -/
theorem bnc05Trace_segment_bound {f f' : ℝ → ℝ} {a b C d : ℝ}
    (hab : a ≤ b) (_hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hC : ∀ t ∈ Icc a b, |f' t| ≤ C) (htop : f b = d) :
    |f a-d| ≤ C*|b-a| := by
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hC t ht)
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  simpa only [Real.norm_eq_abs, htop, abs_sub_comm] using he

/-- Graph node BNC-05#trace: letting
the index tend to infinity and then the interior point tend to the edge
identifies the limit trace at a fixed ingoing coordinate. -/
theorem bnc05Trace_endpoint_of_inputs {a b C d : ℝ} (hab : a < b)
    {u D : ℕ → ℝ} {f f' : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hBnc02 : Tendsto u atTop (𝓝 b) ∧ Tendsto D atTop (𝓝 d))
    (hq : ContinuousOn q (Icc a b))
    (hf : ∀ t ∈ Ico a b, Tendsto (fun k => f k t) atTop (𝓝 (q t)))
    (hsegments : ∀ t ∈ Ico a b, ∀ᶠ k in atTop,
      ContinuousOn (f k) (Icc t (u k)) ∧
      (∀ s ∈ Icc t (u k), HasDerivWithinAt (f k) (f' k s) (Icc t (u k)) s) ∧
      (∀ s ∈ Icc t (u k), |f' k s| ≤ C) ∧ f k (u k) = D k) :
    (∀ t ∈ Ico a b, ∀ᶠ k in atTop, |f k t-D k| ≤ C*|u k-t|) ∧ q b = d := by
  have hbnd : ∀ t ∈ Ico a b, ∀ᶠ k in atTop, |f k t-D k| ≤ C*|u k-t| := by
    intro t ht
    have hu : ∀ᶠ k in atTop, t < u k := hBnc02.1.eventually (eventually_gt_nhds ht.2)
    filter_upwards [hsegments t ht,hu] with k hk huk
    exact bnc05Trace_segment_bound huk.le hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  have hlimit : ∀ t ∈ Ico a b, |q t-d| ≤ C*|b-t| := by
    intro t ht
    exact le_of_tendsto_of_tendsto ((hf t ht).sub hBnc02.2 |>.abs)
      (tendsto_const_nhds.mul (hBnc02.1.sub tendsto_const_nhds |>.abs)) (hbnd t ht)
  refine ⟨hbnd,?_⟩
  have hqLE : ContinuousWithinAt q (Iic b) b := by
    simpa only [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hab] using
      hq b (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
  have hqt := hqLE.mono Iio_subset_Iic_self
  have hright : Tendsto (fun t : ℝ => C*|b-t|) (𝓝[<] b) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C*|b-t|) b := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hab]
    exact self_mem_nhdsWithin
  have he : |q b-d| ≤ 0 := le_of_tendsto_of_tendsto
    ((hqt.tendsto.sub tendsto_const_nhds).abs) hright (hmem.mono (fun t ht => hlimit t ht))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

/-- Graph node BNC-05#trace: trace
identification on the open top edge extends to its endpoints by continuity. -/
theorem bnc05Trace_closed_edge {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : EqOn f g (Ioo a b)) : EqOn f g (Icc a b) := by
  apply he.of_subset_closure hf hg Ioo_subset_Icc_self
  simpa only [closure_Ioo hab.ne] using (subset_rfl : Icc a b ⊆ Icc a b)

/-- Graph node BNC-05#trace: full scalar
trace statement, uniform segment estimate and equality on the closed top edge.
The named open predecessor input is the continuity of u_epsilon and of the
prescribed data along the sequence, the consumed clauses (i),(iii) of BNC-02.
Apply separately to Omega², r and phi. The other inputs are precisely the
route-supplied C¹ bounds, convergence and continuous boundary extension. -/
theorem bnc05Trace_of_inputs {uIn u₀ X C : ℝ} (hu : uIn < u₀) (hX : u₀ < X)
    {u : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {D₀ : ℝ → ℝ}
    {f f' : ℕ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    (hBnc02 : Tendsto u atTop (𝓝 u₀) ∧
      ∀ ξ ∈ Ioo u₀ X, Tendsto (fun k => D k ξ) atTop (𝓝 (D₀ ξ)))
    (hQu : ∀ ξ ∈ Ioo u₀ X, ContinuousOn (fun t => Q t ξ) (Icc uIn u₀))
    (hQedge : ContinuousOn (fun ξ => Q u₀ ξ) (Icc u₀ X))
    (hDedge : ContinuousOn D₀ (Icc u₀ X))
    (hconv : ∀ ξ ∈ Ioo u₀ X, ∀ t ∈ Ico uIn u₀,
      Tendsto (fun k => f k t ξ) atTop (𝓝 (Q t ξ)))
    (hsegments : ∀ ξ ∈ Ioo u₀ X, ∀ t ∈ Ico uIn u₀, ∀ᶠ k in atTop,
      ContinuousOn (fun s => f k s ξ) (Icc t (u k)) ∧
      (∀ s ∈ Icc t (u k),
        HasDerivWithinAt (fun s => f k s ξ) (f' k s ξ) (Icc t (u k)) s) ∧
      (∀ s ∈ Icc t (u k), |f' k s ξ| ≤ C) ∧ f k (u k) ξ = D k ξ) :
    (∀ ξ ∈ Ioo u₀ X, ∀ t ∈ Ico uIn u₀, ∀ᶠ k in atTop,
      |f k t ξ-D k ξ| ≤ C*|u k-t|) ∧
    (∀ ξ ∈ Icc u₀ X, Q u₀ ξ = D₀ ξ) := by
  have he (ξ : ℝ) (hξ : ξ ∈ Ioo u₀ X) :=
    bnc05Trace_endpoint_of_inputs hu ⟨hBnc02.1,hBnc02.2 ξ hξ⟩
      (hQu ξ hξ) (hconv ξ hξ) (hsegments ξ hξ)
  refine ⟨fun ξ hξ => (he ξ hξ).1,?_⟩
  exact bnc05Trace_closed_edge hX hQedge hDedge (fun ξ hξ => (he ξ hξ).2)

end CriticalCollapse.Bnc293
