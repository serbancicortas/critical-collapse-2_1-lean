module

public import Mathlib

@[expose] public section

/-!
# GG-GOU, Step C (C4): limit of uniformly Cauchy difference quotients

 §2.1, Step C (C4), L.152-160. Let `g` be continuous on the closed
rectangle `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (`u₀ ≠ u₁`). If the `u`-difference quotients of `g` are
uniformly Cauchy as the increment tends to `0` (with admissible one-sided increments at the
endpoints), then `∂_u g` exists on `Q` (one-sided at the endpoints of `uIcc u₀ u₁`) and is continuous
on `Q`. The continuity proof places nearby points in a common forward- or backward-increment strip,
as in the derivation.
-/

namespace CriticalCollapse
namespace GGGou

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every point of a nontrivial compact interval the punctured within-filter is nontrivial. -/
lemma neBot_nhdsWithin_uIcc_diff {u₀ u₁ u : ℝ} (hu : u₀ ≠ u₁) (hu' : u ∈ uIcc u₀ u₁) :
    NeBot (𝓝[uIcc u₀ u₁ \ {u}] u) := by
  have hab : u₀ ⊓ u₁ < u₀ ⊔ u₁ := inf_lt_sup.2 hu
  rcases lt_or_eq_of_le hu'.2 with h | h
  · have hsub : Ioo u (u₀ ⊔ u₁) ⊆ uIcc u₀ u₁ \ {u} :=
      fun x hx => ⟨⟨hu'.1.trans hx.1.le, hx.2.le⟩, ne_of_gt hx.1⟩
    have : NeBot (𝓝[Ioo u (u₀ ⊔ u₁)] u) := by
      rw [nhdsWithin_Ioo_eq_nhdsGT h]; infer_instance
    exact this.mono (nhdsWithin_mono _ hsub)
  · have hsub : Ioo (u₀ ⊓ u₁) u ⊆ uIcc u₀ u₁ \ {u} :=
      fun x hx => ⟨⟨hx.1.le, hx.2.le.trans hu'.2⟩, ne_of_lt hx.2⟩
    have hlt : u₀ ⊓ u₁ < u := h ▸ hab
    have : NeBot (𝓝[Ioo (u₀ ⊓ u₁) u] u) := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hlt]; infer_instance
    exact this.mono (nhdsWithin_mono _ hsub)

/-- (C4), L.152-160: uniformly Cauchy `u`-difference quotients of a function
continuous on `Q` converge to `∂_u g`, which exists on `Q` and is continuous there. -/
theorem exists_continuous_deriv_of_uniformCauchy [CompleteSpace E] {g : ℝ × ℝ → E}
    {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hg : ContinuousOn g (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hUC : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ uIcc u₀ u₁, ∀ v ∈ uIcc v₀ v₁, ∀ x ∈ uIcc u₀ u₁,
      ∀ x' ∈ uIcc u₀ u₁, x ≠ u → x' ≠ u → |x - u| < δ → |x' - u| < δ →
      ‖slope (fun s => g (s, v)) u x - slope (fun s => g (s, v)) u x'‖ ≤ ε) :
    ∃ Y : ℝ × ℝ → E, ContinuousOn Y (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => g (s, p.2)) (Y p) (uIcc u₀ u₁) p.1 := by
  set I := uIcc u₀ u₁ with hI
  set Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hQ
  -- existence of the limit at each point
  have hlim : ∀ p ∈ Q, ∃ L : E,
      Tendsto (slope (fun s => g (s, p.2)) p.1) (𝓝[I \ {p.1}] p.1) (𝓝 L) := by
    intro p hp
    have := neBot_nhdsWithin_uIcc_diff hu hp.1
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨map_neBot, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hC⟩ := hUC (ε / 2) (half_pos hε)
    refine ⟨slope (fun s => g (s, p.2)) p.1 '' ((I \ {p.1}) ∩ ball p.1 δ),
      image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds p.1 hδ)), ?_⟩
    rintro _ ⟨x, ⟨⟨hxI, hxu⟩, hxb⟩, rfl⟩ _ ⟨x', ⟨⟨hx'I, hx'u⟩, hx'b⟩, rfl⟩
    rw [dist_eq_norm]
    have := hC p.1 hp.1 p.2 hp.2 x hxI x' hx'I hxu hx'u (by simpa [Real.dist_eq] using hxb)
      (by simpa [Real.dist_eq] using hx'b)
    linarith
  choose! Y hY using hlim
  -- pointwise uniform estimate `‖Δ_h - Y‖ ≤ ε`
  have hest : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ Q, ∀ x ∈ I, x ≠ p.1 → |x - p.1| < δ →
      ‖slope (fun s => g (s, p.2)) p.1 x - Y p‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hC⟩ := hUC ε hε
    refine ⟨δ, hδ, fun p hp x hxI hxu hxd => ?_⟩
    have := neBot_nhdsWithin_uIcc_diff hu hp.1
    have ht : Tendsto (fun x' => ‖slope (fun s => g (s, p.2)) p.1 x -
        slope (fun s => g (s, p.2)) p.1 x'‖) (𝓝[I \ {p.1}] p.1)
        (𝓝 ‖slope (fun s => g (s, p.2)) p.1 x - Y p‖) :=
      (tendsto_const_nhds.sub (hY p hp)).norm
    refine le_of_tendsto ht ?_
    filter_upwards [inter_mem_nhdsWithin (I \ {p.1}) (ball_mem_nhds p.1 hδ)] with x' hx'
    exact hC p.1 hp.1 p.2 hp.2 x hxI x' hx'.1.1 hxu hx'.1.2 hxd
      (by simpa [Real.dist_eq] using hx'.2)
  refine ⟨Y, ?_, fun p hp => hasDerivWithinAt_iff_tendsto_slope.2 (hY p hp)⟩
  -- continuity of `Y`
  set α := u₀ ⊓ u₁ with hα
  set β := u₀ ⊔ u₁ with hβ
  have hαβ : α < β := inf_lt_sup.2 hu
  set Lw := β - α with hLw
  have hLw0 : 0 < Lw := sub_pos.2 hαβ
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hpt⟩ := hest (ε / 3) (by positivity)
  set s := min (δ / 2) (Lw / 4) with hs
  have hs0 : 0 < s := lt_min (half_pos hδ) (by positivity)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsL : s ≤ Lw / 4 := min_le_right _ _
  set h : ℝ := if p.1 ≤ α + Lw / 2 then s else -s with hh
  have hh0 : h ≠ 0 := by
    rw [hh]; split_ifs
    · exact hs0.ne'
    · exact neg_ne_zero.2 hs0.ne'
  have hhabs : |h| < δ := by
    rw [hh]; split_ifs
    · rw [abs_of_pos hs0]; exact hsδ
    · rw [abs_neg, abs_of_pos hs0]; exact hsδ
  have hshift : ∀ q ∈ Q, |q.1 - p.1| < Lw / 4 → q.1 + h ∈ I := by
    intro q hq hqp
    have hq1 := hq.1
    have hp1 := hp.1
    change q.1 ∈ Icc α β at hq1
    change p.1 ∈ Icc α β at hp1
    change q.1 + h ∈ Icc α β
    rw [abs_lt] at hqp
    rw [hh]; split_ifs with hc
    · constructor <;> linarith [hq1.1, hq1.2]
    · push Not at hc
      constructor <;> linarith [hq1.1, hq1.2]
  -- the quotient with the common increment `h`
  set F : ℝ × ℝ → E := fun q => h⁻¹ • (g (q.1 + h, q.2) - g q) with hF
  have hFslope : ∀ q : ℝ × ℝ, slope (fun s => g (s, q.2)) q.1 (q.1 + h) = F q := by
    intro q
    rw [slope_def_module, add_sub_cancel_left]
  set Q' := Q ∩ {q : ℝ × ℝ | q.1 + h ∈ I} with hQ'
  have hpQ' : p ∈ Q' := ⟨hp, hshift p hp (by rw [sub_self, abs_zero]; positivity)⟩
  have hFc : ContinuousWithinAt F Q' p := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => g (q.1 + h, q.2)) Q' :=
      hg.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1.2⟩)
    exact ((h1.sub (hg.mono inter_subset_left)).const_smul h⁻¹) p hpQ'
  rw [Metric.continuousWithinAt_iff] at hFc
  obtain ⟨η', hη', hFη⟩ := hFc (ε / 3) (by positivity)
  refine ⟨min η' (Lw / 4), lt_min hη' (by positivity), fun {q} hq hqd => ?_⟩
  have hqd1 : dist q p < η' := hqd.trans_le (min_le_left _ _)
  have hqd2 : |q.1 - p.1| < Lw / 4 := by
    have : dist q.1 p.1 ≤ dist q p := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [← Real.dist_eq]; exact this.trans_lt (hqd.trans_le (min_le_right _ _))
  have hqQ' : q ∈ Q' := ⟨hq, hshift q hq hqd2⟩
  have e1 := hpt q hq (q.1 + h) hqQ'.2 (by simpa using hh0) (by simpa using hhabs)
  have e2 := hpt p hp (p.1 + h) hpQ'.2 (by simpa using hh0) (by simpa using hhabs)
  rw [hFslope] at e1 e2
  have e3 := hFη hqQ' hqd1
  rw [dist_eq_norm] at e3 ⊢
  calc ‖Y q - Y p‖ = ‖(F q - Y p) - (F q - Y q)‖ := by congr 1; abel
    _ ≤ ‖F q - Y p‖ + ‖F q - Y q‖ := norm_sub_le _ _
    _ = ‖(F q - F p) + (F p - Y p)‖ + ‖F q - Y q‖ := by congr 2; abel
    _ ≤ ‖F q - F p‖ + ‖F p - Y p‖ + ‖F q - Y q‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end GGGou
end CriticalCollapse
