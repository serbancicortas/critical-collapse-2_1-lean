module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

/-!
# GT-33#c-class-bootstrap: regularity of the centre curve

Graph node GT-33#c-class-bootstrap (rev. 3 G33-1): in a general double-null gauge `(ū, v̄)` whose centre is the graph
`Γ̄ = {v̄ = c(ū)}` of a continuous increasing `c`, with `r̄ ∈ C^{k+1}`, `r̄ = 0`,
`∂_v̄ r̄ > 0` and `∂_ū r̄ < 0` on `Γ̄`, the centre curve is `C^{k+1}` with
`c' = G ∘ (id, c) > 0`, `G = −∂_ū r̄ / ∂_v̄ r̄`. The proof is the L-path mean-value argument.
-/

namespace CriticalCollapse
namespace DoubleNull

open Set Filter Topology

variable {Db : Set (ℝ × ℝ)} {rb : ℝ × ℝ → ℝ}

/-- Mean value theorem along a vertical (incoming null) leg `{x} × [a1, a2]` inside `Db`. -/
lemma mvt_leg_v {x a1 a2 : ℝ} (h12 : a1 ≤ a2) (hmem : ∀ w ∈ Icc a1 a2, (x, w) ∈ Db)
    (hd : ∀ w ∈ Icc a1 a2, DifferentiableWithinAt ℝ rb Db (x, w)) :
    ∃ ξ ∈ Icc a1 a2, rb (x, a2) - rb (x, a1) = partialV Db rb (x, ξ) * (a2 - a1) := by
  rcases h12.eq_or_lt with he | hlt
  · exact ⟨a1, left_mem_Icc.2 h12, by rw [he]; ring⟩
  have hder : ∀ w ∈ Icc a1 a2,
      HasDerivWithinAt (fun w => rb (x, w)) (partialV Db rb (x, w)) (Icc a1 a2) w := by
    intro w hw
    have hl : HasDerivWithinAt (fun w : ℝ => (x, w)) ((0 : ℝ), (1 : ℝ)) (Icc a1 a2) w :=
      (hasDerivWithinAt_const w _ x).prodMk (hasDerivWithinAt_id w _)
    exact (hd w hw).hasFDerivWithinAt.comp_hasDerivWithinAt w hl hmem
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun w => rb (x, w))
    (fun w => partialV Db rb (x, w)) hlt
    (fun w hw => (hder w hw).continuousWithinAt)
    (fun w hw => (hder w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2))
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  rw [he]
  field_simp [(sub_pos.2 hlt).ne']

/-- Mean value theorem along a horizontal (outgoing null) leg `[a1, a2] × {y}` inside `Db`. -/
lemma mvt_leg_u {y a1 a2 : ℝ} (h12 : a1 ≤ a2) (hmem : ∀ σ ∈ Icc a1 a2, (σ, y) ∈ Db)
    (hd : ∀ σ ∈ Icc a1 a2, DifferentiableWithinAt ℝ rb Db (σ, y)) :
    ∃ σ ∈ Icc a1 a2, rb (a2, y) - rb (a1, y) = partialU Db rb (σ, y) * (a2 - a1) := by
  rcases h12.eq_or_lt with he | hlt
  · exact ⟨a1, left_mem_Icc.2 h12, by rw [he]; ring⟩
  have hder : ∀ σ ∈ Icc a1 a2,
      HasDerivWithinAt (fun σ => rb (σ, y)) (partialU Db rb (σ, y)) (Icc a1 a2) σ := by
    intro σ hσ
    have hl : HasDerivWithinAt (fun σ : ℝ => (σ, y)) ((1 : ℝ), (0 : ℝ)) (Icc a1 a2) σ :=
      (hasDerivWithinAt_id σ _).prodMk (hasDerivWithinAt_const σ _ y)
    exact (hd σ hσ).hasFDerivWithinAt.comp_hasDerivWithinAt σ hl hmem
  obtain ⟨σ, hσ, he⟩ := exists_hasDerivAt_eq_slope (fun σ => rb (σ, y))
    (fun σ => partialU Db rb (σ, y)) hlt
    (fun σ hσ => (hder σ hσ).continuousWithinAt)
    (fun σ hσ => (hder σ (Ioo_subset_Icc_self hσ)).hasDerivAt (Icc_mem_nhds hσ.1 hσ.2))
  refine ⟨σ, Ioo_subset_Icc_self hσ, ?_⟩
  rw [he]
  field_simp [(sub_pos.2 hlt).ne']

variable {K : Set ℝ} {c : ℝ → ℝ}

/-- The L-path identity: for `a < b` in `K`, along
`(a, c a) → (a, c b) → (b, c b)` (inside `Db` because `c` is increasing and `Db` is a past set of
`{v̄ ≥ c(ū)}`), `∂_ū r̄(σ, c b)(b − a) + ∂_v̄ r̄(a, ξ)(c b − c a) = 0`. -/
lemma lpath_identity (hK : K.OrdConnected) (hmono : MonotoneOn c K)
    (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2})
    (hd : DifferentiableOn ℝ rb Db) (hr0 : ∀ s ∈ K, rb (s, c s) = 0)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≤ b) :
    ∃ σ ∈ Icc a b, ∃ ξ ∈ Icc (c a) (c b), (σ, c b) ∈ Db ∧ (a, ξ) ∈ Db ∧
      partialU Db rb (σ, c b) * (b - a) + partialV Db rb (a, ξ) * (c b - c a) = 0 := by
  have hcab : c a ≤ c b := hmono ha hb hab
  have hmemv : ∀ w ∈ Icc (c a) (c b), (a, w) ∈ Db := fun w hw =>
    hpast _ (hΓ b hb) _ ⟨ha, hw.1⟩ hab hw.2
  have hmemu : ∀ σ ∈ Icc a b, (σ, c b) ∈ Db := fun σ hσ =>
    hpast _ (hΓ b hb) _ ⟨hK.out ha hb hσ, hmono (hK.out ha hb hσ) hb hσ.2⟩ hσ.2 le_rfl
  obtain ⟨ξ, hξ, hv⟩ := mvt_leg_v hcab hmemv (fun w hw => hd _ (hmemv w hw))
  obtain ⟨σ, hσ, hu⟩ := mvt_leg_u hab hmemu (fun σ hσ => hd _ (hmemu σ hσ))
  refine ⟨σ, hσ, ξ, hξ, hmemu σ hσ, hmemv ξ hξ, ?_⟩
  rw [← hu, ← hv, hr0 a ha, hr0 b hb]
  ring

/-- The two-sided form of the L-path identity around `s₀`: for `s ∈ K`, `s ≠ s₀`, there are
points `P₁ = (min s s₀, ξ)`, `P₂ = (σ, max (c s) (c s₀))` of `Db` near the centre point
`(s₀, c s₀)` with `∂_v̄ r̄(P₁)(c s − c s₀) = −∂_ū r̄(P₂)(s − s₀)`. -/
lemma lpath_two_sided (hK : K.OrdConnected) (hmono : MonotoneOn c K)
    (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2})
    (hd : DifferentiableOn ℝ rb Db) (hr0 : ∀ s ∈ K, rb (s, c s) = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ K) (s : ℝ) :
    ∃ σ ξ : ℝ, s ∈ K →
      (min s s₀ ≤ σ ∧ σ ≤ max s s₀ ∧ min (c s) (c s₀) ≤ ξ ∧ ξ ≤ max (c s) (c s₀) ∧
      (min s s₀, ξ) ∈ Db ∧ (σ, max (c s) (c s₀)) ∈ Db ∧
      partialV Db rb (min s s₀, ξ) * (c s - c s₀) =
        -(partialU Db rb (σ, max (c s) (c s₀)) * (s - s₀))) := by
  by_cases hs : s ∈ K
  swap
  · exact ⟨0, 0, fun h => absurd h hs⟩
  rcases le_total s₀ s with h | h
  · obtain ⟨σ, hσ, ξ, hξ, h1, h2, he⟩ := lpath_identity hK hmono hΓ hpast hd hr0 hs₀ hs h
    have hc := hmono hs₀ hs h
    refine ⟨σ, ξ, fun _ => ?_⟩
    rw [min_eq_right h, max_eq_left h, min_eq_right hc, max_eq_left hc]
    exact ⟨hσ.1, hσ.2, hξ.1, hξ.2, h2, h1, by linarith⟩
  · obtain ⟨σ, hσ, ξ, hξ, h1, h2, he⟩ := lpath_identity hK hmono hΓ hpast hd hr0 hs hs₀ h
    have hc := hmono hs hs₀ h
    refine ⟨σ, ξ, fun _ => ?_⟩
    rw [min_eq_left h, max_eq_right h, min_eq_left hc, max_eq_right hc]
    exact ⟨hσ.1, hσ.2, hξ.1, hξ.2, h2, h1, by linarith⟩

/-- The slope field `G := −∂_ū r̄ / ∂_v̄ r̄` of the centre curve ( GT-33, L.923). -/
noncomputable def centreSlope (Db : Set (ℝ × ℝ)) (rb : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(partialU Db rb q) / partialV Db rb q

/-- Steps 1–3 of the bootstrap: at each `s₀ ∈ K`, the difference
quotients of `c` (from both sides within `K`) tend to `G(s₀, c s₀)`. -/
lemma centre_hasDerivWithinAt (hK : K.OrdConnected) (hc : ContinuousOn c K)
    (hmono : MonotoneOn c K) (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2})
    (hU : UniqueDiffOn ℝ Db) (hr1 : ContDiffOn ℝ 1 rb Db) (hr0 : ∀ s ∈ K, rb (s, c s) = 0)
    (hv : ∀ s ∈ K, 0 < partialV Db rb (s, c s)) {s₀ : ℝ} (hs₀ : s₀ ∈ K) :
    HasDerivWithinAt c (centreSlope Db rb (s₀, c s₀)) K s₀ := by
  have hd : DifferentiableOn ℝ rb Db := hr1.differentiableOn (by norm_num)
  have hUc : ContinuousOn (partialU Db rb) Db :=
    (contDiffOn_partialU (n := 0) (hr1.of_le (by norm_num)) hU).continuousOn
  have hVc : ContinuousOn (partialV Db rb) Db :=
    (contDiffOn_partialV (n := 0) (hr1.of_le (by norm_num)) hU).continuousOn
  choose σ ξ hσξ using fun s => lpath_two_sided hK hmono hΓ hpast hd hr0 hs₀ s
  have hmemL : ∀ᶠ s in 𝓝[K \ {s₀}] s₀, s ∈ K ∧ s ≠ s₀ := by
    filter_upwards [self_mem_nhdsWithin] with s hs using ⟨hs.1, hs.2⟩
  have hcs : Tendsto c (𝓝[K \ {s₀}] s₀) (𝓝 (c s₀)) :=
    (hc s₀ hs₀).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  have hid : Tendsto (fun s : ℝ => s) (𝓝[K \ {s₀}] s₀) (𝓝 s₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmin : Tendsto (fun s => min s s₀) (𝓝[K \ {s₀}] s₀) (𝓝 s₀) := by
    simpa using hid.min (tendsto_const_nhds (x := s₀))
  have hmax : Tendsto (fun s => max s s₀) (𝓝[K \ {s₀}] s₀) (𝓝 s₀) := by
    simpa using hid.max (tendsto_const_nhds (x := s₀))
  have hcmin : Tendsto (fun s => min (c s) (c s₀)) (𝓝[K \ {s₀}] s₀) (𝓝 (c s₀)) := by
    simpa using hcs.min (tendsto_const_nhds (x := c s₀))
  have hcmax : Tendsto (fun s => max (c s) (c s₀)) (𝓝[K \ {s₀}] s₀) (𝓝 (c s₀)) := by
    simpa using hcs.max (tendsto_const_nhds (x := c s₀))
  have hξt : Tendsto ξ (𝓝[K \ {s₀}] s₀) (𝓝 (c s₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcmin hcmax ?_ ?_
    · filter_upwards [hmemL] with s hs using (hσξ s hs.1).2.2.1
    · filter_upwards [hmemL] with s hs using (hσξ s hs.1).2.2.2.1
  have hσt : Tendsto σ (𝓝[K \ {s₀}] s₀) (𝓝 s₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
    · filter_upwards [hmemL] with s hs using (hσξ s hs.1).1
    · filter_upwards [hmemL] with s hs using (hσξ s hs.1).2.1
  have hP1 : Tendsto (fun s => (min s s₀, ξ s)) (𝓝[K \ {s₀}] s₀) (𝓝[Db] (s₀, c s₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hmin.prodMk_nhds hξt, ?_⟩
    filter_upwards [hmemL] with s hs using (hσξ s hs.1).2.2.2.2.1
  have hP2 : Tendsto (fun s => (σ s, max (c s) (c s₀))) (𝓝[K \ {s₀}] s₀)
      (𝓝[Db] (s₀, c s₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hσt.prodMk_nhds hcmax, ?_⟩
    filter_upwards [hmemL] with s hs using (hσξ s hs.1).2.2.2.2.2.1
  have hVt : Tendsto (fun s => partialV Db rb (min s s₀, ξ s)) (𝓝[K \ {s₀}] s₀)
      (𝓝 (partialV Db rb (s₀, c s₀))) := (hVc _ (hΓ s₀ hs₀)).tendsto.comp hP1
  have hUt : Tendsto (fun s => partialU Db rb (σ s, max (c s) (c s₀))) (𝓝[K \ {s₀}] s₀)
      (𝓝 (partialU Db rb (s₀, c s₀))) := (hUc _ (hΓ s₀ hs₀)).tendsto.comp hP2
  have hV0 := hv s₀ hs₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim := hUt.neg.div hVt hV0.ne'
  refine hlim.congr' ?_
  have hpos : ∀ᶠ s in 𝓝[K \ {s₀}] s₀, 0 < partialV Db rb (min s s₀, ξ s) :=
    (tendsto_order.1 hVt).1 0 hV0
  filter_upwards [hmemL, hpos] with s hs hp
  obtain ⟨-, -, -, -, -, -, he⟩ := hσξ s hs.1
  rw [slope_def_field]
  have : s - s₀ ≠ 0 := sub_ne_zero.2 hs.2
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hp.ne' this]
  linarith

/-- Graph node GT-33#c-class-bootstrap (rev. 3 G33-1):
in a general double-null gauge, let `r̄ ∈ C^{k+1}` on a domain `Db` with unique derivatives, and
let the centre be the graph `Γ̄ = {v̄ = c(ū)}`, `ū ∈ K` (a nondegenerate interval), of a continuous
increasing `c`, with `Db` a past set of the one-sided region `{ū ∈ K, v̄ ≥ c(ū)}` containing `Γ̄`.
If `r̄ = 0`, `∂_v̄ r̄ > 0` and `∂_ū r̄ < 0` on `Γ̄`, then `c` is differentiable within `K` with
`c' = G ∘ (id, c) > 0`, where `G := −∂_ū r̄ / ∂_v̄ r̄` is `C^k` where `∂_v̄ r̄ ≠ 0`, and
`c ∈ C^{k+1}(K)`. -/
theorem gt33_centreCurve_contDiff {k : ℕ} (hU : UniqueDiffOn ℝ Db)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) rb Db) (hK : K.OrdConnected) (hKn : K.Nontrivial)
    (hc : ContinuousOn c K) (hmono : MonotoneOn c K) (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2})
    (hr0 : ∀ s ∈ K, rb (s, c s) = 0) (hv : ∀ s ∈ K, 0 < partialV Db rb (s, c s))
    (hu : ∀ s ∈ K, partialU Db rb (s, c s) < 0) :
    (∀ s ∈ K, HasDerivWithinAt c (centreSlope Db rb (s, c s)) K s ∧
      0 < centreSlope Db rb (s, c s)) ∧
    ContDiffOn ℝ k (centreSlope Db rb) {q | q ∈ Db ∧ partialV Db rb q ≠ 0} ∧
    ContDiffOn ℝ (k + 1 : ℕ) c K := by
  have hKU : UniqueDiffOn ℝ K := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hK hKn
  have hr1 : ContDiffOn ℝ 1 rb Db := hr.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hrk : ContDiffOn ℝ ((k : ℕ∞) + 1) rb Db := by exact_mod_cast hr
  have hGc : ContDiffOn ℝ k (centreSlope Db rb) {q | q ∈ Db ∧ partialV Db rb q ≠ 0} := by
    have hUk : ContDiffOn ℝ k (partialU Db rb) Db := contDiffOn_partialU hrk hU
    have hVk : ContDiffOn ℝ k (partialV Db rb) Db := contDiffOn_partialV hrk hU
    exact ((hUk.mono (fun q hq => hq.1)).neg).div (hVk.mono (fun q hq => hq.1))
      (fun q hq => hq.2)
  have hmapsto : MapsTo (fun s => (s, c s)) K {q | q ∈ Db ∧ partialV Db rb q ≠ 0} :=
    fun s hs => ⟨hΓ s hs, (hv s hs).ne'⟩
  have hderiv : ∀ s ∈ K, HasDerivWithinAt c (centreSlope Db rb (s, c s)) K s :=
    fun s hs => centre_hasDerivWithinAt hK hc hmono hΓ hpast hU hr1 hr0 hv hs
  have hdc : DifferentiableOn ℝ c K := fun s hs => (hderiv s hs).differentiableWithinAt
  have heqd : ∀ s ∈ K, derivWithin c K s = centreSlope Db rb (s, c s) :=
    fun s hs => (hderiv s hs).derivWithin (hKU s hs)
  have boot : ∀ j : ℕ, j ≤ k → ContDiffOn ℝ (j + 1 : ℕ) c K := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show ((0 + 1 : ℕ) : WithTop ℕ∞) = 0 + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hKU]
      refine ⟨hdc, fun h => by simp at h, ?_⟩
      rw [contDiffOn_zero]
      exact (hGc.continuousOn.comp (continuousOn_id.prodMk hc) hmapsto).congr heqd
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      rw [show ((j + 1 + 1 : ℕ) : WithTop ℕ∞) = ((j + 1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hKU]
      refine ⟨hdc, fun h => by simp at h, ?_⟩
      have hG' : ContDiffOn ℝ (j + 1 : ℕ) (centreSlope Db rb)
          {q | q ∈ Db ∧ partialV Db rb q ≠ 0} := hGc.of_le (by exact_mod_cast hj)
      exact (hG'.comp (contDiffOn_id.prodMk ih') hmapsto).congr heqd
  refine ⟨fun s hs => ⟨hderiv s hs, ?_⟩, hGc, boot k le_rfl⟩
  exact div_pos (neg_pos.2 (hu s hs)) (hv s hs)

/-- GT-33#c-class-bootstrap for a frozen `C^k` double-null solution in the barred gauge:
the class hypotheses (`UniqueDiffOn`, `r̄ ∈ C^{k+1}`) are read off `IsDoubleNullSolution`. -/
theorem gt33_centreCurve_contDiff_of_isDoubleNullSolution {k : ℕ} {Λ : ℝ}
    {Ω2b φb : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb)
    (hK : K.OrdConnected) (hKn : K.Nontrivial)
    (hc : ContinuousOn c K) (hmono : MonotoneOn c K) (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2})
    (hr0 : ∀ s ∈ K, rb (s, c s) = 0) (hv : ∀ s ∈ K, 0 < partialV Db rb (s, c s))
    (hu : ∀ s ∈ K, partialU Db rb (s, c s) < 0) :
    (∀ s ∈ K, HasDerivWithinAt c (centreSlope Db rb (s, c s)) K s ∧
      0 < centreSlope Db rb (s, c s)) ∧
    ContDiffOn ℝ k (centreSlope Db rb) {q | q ∈ Db ∧ partialV Db rb q ≠ 0} ∧
    ContDiffOn ℝ (k + 1 : ℕ) c K :=
  gt33_centreCurve_contDiff hsol.2.1 hsol.2.2.2.1 hK hKn hc hmono hΓ hpast hr0 hv hu

end DoubleNull
end CriticalCollapse
