module

public import CriticalCollapse.Proofs.C3Fwd.NormalSliceLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, rate identification for the same limit
(P52-GAPS L268–270): an ordered power Cauchy estimate passes to a
prescribed pointwise limit with the same coefficient and exponent. -/
theorem p53gConv_rate_of_ordered_Cauchy
    {A Y : Type*} [NormedAddCommGroup Y]
    {S : Set A} {F : ℝ → A → Y} {g : A → Y} {C χ ε₀ : ℝ}
    (hCauchy : ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ → ∀ p ∈ S,
      ‖F δ p-F ε p‖ ≤ C*ε^χ)
    (hg : ∀ p ∈ S, Tendsto (fun ε => F ε p) (𝓝[>] (0:ℝ)) (𝓝 (g p))) :
    ∀ ε ∈ Ioc 0 ε₀, ∀ p ∈ S, ‖F ε p-g p‖ ≤ C*ε^χ := by
  intro ε hε p hp
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < ε := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε.1).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
    exact ⟨hδ,hδε⟩
  have hh := le_of_tendsto_of_tendsto
    (((hg p hp).sub tendsto_const_nhds).norm) tendsto_const_nhds
    (hsmall.mono (fun δ hδ => hCauchy δ ε hδ.1 hδ.2 hε.2 p hp))
  simpa only [norm_sub_rev] using hh

/-- Graph node P53G-CONV, all normal jets of the prescribed classical
limit (P52-GAPS L268–273): the normal Cauchy construction agrees with
any pre-existing pointwise limit on every closed slice, so its full
normal rate applies to that SAME limit. No derivative-identification
hypothesis is introduced. -/
theorem p53gConv_normal_rates_of_value_limit {m : ℕ} {a T C χ : ℝ}
    {X : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : a < 0) (hT : 0 < T) (hχ : 0 < χ)
    (hreg : ∀ ε : ℝ, 0 < ε → ε < -a → ContDiffOn ℝ m (X ε) (exteriorAux a ε T))
    (hCauchy : ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -a → ∀ p ∈ exteriorAux a ε T,
      ∀ j ≤ m, |((partialV (exteriorAux a ε T))^[j] (fun q => X δ q-X ε q)) p| ≤ C*ε^χ)
    (hg : ∀ u ∈ Ico a 0, ∀ V ∈ Icc 0 T,
      Tendsto (fun ε => X ε (u,V)) (𝓝[>] (0:ℝ)) (𝓝 (g (u,V)))) :
    (∀ u ∈ Ico a 0, ContDiffOn ℝ m (fun V => g (u,V)) (Icc 0 T)) ∧
    (∀ ε : ℝ, 0 < ε → ε < -a → ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ m,
      |iteratedDerivWithin j (fun W => X ε (u,W)) (Icc 0 T) V-
        iteratedDerivWithin j (fun W => g (u,W)) (Icc 0 T) V| ≤ C*ε^χ) := by
  obtain ⟨g₀,hg₀,hrate⟩ := p53gConv_normal_slice_limit ha hT hχ hreg hCauchy
  have heq (u : ℝ) (hu : u ∈ Ico a 0) :
      EqOn (fun V => g (u,V)) (fun V => g₀ (u,V)) (Icc 0 T) := by
    intro V hV
    have hh := ((hg₀ u hu).2 0 (Nat.zero_le m)).tendsto_at hV
    have ht : Tendsto (fun ε => X ε (u,V)) (𝓝[>] (0:ℝ)) (𝓝 (g₀ (u,V))) := by
      simpa only [iteratedDerivWithin_zero] using hh
    exact tendsto_nhds_unique (hg u hu V hV) ht
  constructor
  · intro u hu
    exact (hg₀ u hu).1.congr (heq u hu)
  · intro ε hε hεa u hu V hV j hj
    have huE : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
    rw [iteratedDerivWithin_congr (n := j) (heq u huE) hV]
    exact hrate ε hε hεa u hu V hV j hj

end CriticalCollapse.C3Fwd
