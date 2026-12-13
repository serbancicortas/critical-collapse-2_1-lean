module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiAux

open Set Filter Topology

/-- The local closed rectangle at C₀⁻ in RII-MAIN-GAPS §5.1, lines 172–176. -/
def closedRectangle (a b V₁ : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc V₁ 0

/-- The same rectangle with its C₀⁻ edge removed (RII-MAIN-GAPS §5.1). -/
def openRectangle (a b V₁ : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Ico V₁ 0

/-- The uniform vertical Cauchy behavior used in RII-LEXT, RII-MAIN-GAPS §5.1,
lines 174–176. The derivative-tail estimate there proves exactly this property. -/
def UniformVerticalCauchy (F : ℝ × ℝ → ℝ) (a b V₁ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Ico V₁ 0, ∀ w ∈ Ico V₁ 0,
    -δ < v → -δ < w → dist (F (u, v)) (F (u, w)) < ε

/-- The continuous interior approximation from below used to prove RII-LEXT
(RII-MAIN-GAPS §5.1). -/
noncomputable def verticalClamp (V₁ : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, min p.2 (V₁ / ((n : ℝ) + 1)))

/-- Graph node RII-LEXT (§5.1): the clamps remain in the source rectangle. -/
theorem verticalClamp_mem {a b V₁ : ℝ} (hV : V₁ < 0) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ closedRectangle a b V₁) :
    verticalClamp V₁ n p ∈ openRectangle a b V₁ := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨hp.1, le_min hp.2.1 ?_, lt_of_le_of_lt (min_le_right _ _) (div_neg_of_neg_of_pos hV hpos)⟩
  exact (le_div_iff₀ hpos).2 (by nlinarith)

/-- Graph node RII-LEXT (§5.1): continuous clamps give continuous approximations. -/
theorem continuousOn_verticalClamp {a b V₁ : ℝ} (hV : V₁ < 0)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (openRectangle a b V₁)) (n : ℕ) :
    ContinuousOn (fun p => F (verticalClamp V₁ n p)) (closedRectangle a b V₁) := by
  apply hF.comp ((continuous_fst.prodMk (continuous_snd.min continuous_const)).continuousOn)
  intro p hp
  exact verticalClamp_mem hV n hp

/-- Graph node RII-LEXT (§5.1): uniform vertical Cauchy behavior makes the clamped
approximations uniformly Cauchy on the closed rectangle. -/
theorem uniformCauchy_verticalClamp {a b V₁ : ℝ} (hV : V₁ < 0)
    {F : ℝ × ℝ → ℝ} (hF : UniformVerticalCauchy F a b V₁) :
    UniformCauchySeqOn (fun n p => F (verticalClamp V₁ n p)) atTop
      (closedRectangle a b V₁) := by
  apply Metric.uniformCauchySeqOn_iff.2
  intro ε hε
  obtain ⟨δ, hδ, htail⟩ := hF ε hε
  have hlim : Tendsto (fun n : ℕ => V₁ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := V₁)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (neg_neg_of_pos hδ)))
  refine ⟨N, fun m hm n hn p hp => ?_⟩
  by_cases hpv : p.2 ≤ min (V₁ / ((m : ℝ) + 1)) (V₁ / ((n : ℝ) + 1))
  · have hm' : p.2 ≤ V₁ / ((m : ℝ) + 1) := hpv.trans (min_le_left _ _)
    have hn' : p.2 ≤ V₁ / ((n : ℝ) + 1) := hpv.trans (min_le_right _ _)
    simp only [verticalClamp, min_eq_left hm', min_eq_left hn', dist_self]
    exact hε
  · have hpm : -δ < p.2 := (lt_min (hN m hm) (hN n hn)).trans (lt_of_not_ge hpv)
    exact htail p.1 hp.1 _ (verticalClamp_mem hV m hp).2
      _ (verticalClamp_mem hV n hp).2 (lt_min hpm (hN m hm)) (lt_min hpm (hN n hn))

/-- Graph node RII-LEXT (RII-MAIN-GAPS §5.1, lines 172–176): a continuous
function, including any derivative field treated as a function, with uniform vertical
Cauchy behavior extends continuously to the closed C₀⁻ edge. -/
theorem riiLext {a b V₁ : ℝ} (hV : V₁ < 0) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (openRectangle a b V₁))
    (hC : UniformVerticalCauchy F a b V₁) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (closedRectangle a b V₁) ∧
      EqOn G F (openRectangle a b V₁) := by
  classical
  have hU := uniformCauchy_verticalClamp hV hC
  have hex : ∀ p ∈ closedRectangle a b V₁, ∃ z : ℝ,
      Tendsto (fun n => F (verticalClamp V₁ n p)) atTop (𝓝 z) := by
    intro p hp
    exact cauchy_map_iff_exists_tendsto.1 (hU.cauchy_map hp)
  choose g hg using hex
  let G : ℝ × ℝ → ℝ := fun p => if hp : p ∈ closedRectangle a b V₁ then g p hp else 0
  have hGlim : ∀ p ∈ closedRectangle a b V₁,
      Tendsto (fun n => F (verticalClamp V₁ n p)) atTop (𝓝 (G p)) := by
    intro p hp
    simpa only [G, dite_eq_left hp] using hg p hp
  refine ⟨G, (hU.tendstoUniformlyOn_of_tendsto hGlim).continuousOn
    (Frequently.of_forall (continuousOn_verticalClamp hV hF)), ?_⟩
  intro p hp
  have hp' : p ∈ closedRectangle a b V₁ := ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hlim : Tendsto (fun n : ℕ => V₁ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := V₁)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_nhds_unique (hGlim p hp')
  apply tendsto_const_nhds.congr'
  filter_upwards [hlim.eventually (lt_mem_nhds hp.2.2)] with n hn
  simp [verticalClamp, min_eq_left hn.le]

end CriticalCollapse.RiiAux
