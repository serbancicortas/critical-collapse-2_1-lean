module

public import CriticalCollapse.Proofs.Spn249.NbhdMonotone
public import CriticalCollapse.Proofs.Spr247.Near
public import CriticalCollapse.Proofs.Spr247.Ach

@[expose] public section

namespace CriticalCollapse.Spn249
open Set Filter Topology Geom Sst246

/-- Graph node SPB-R0: `r → 0` at every boundary point of
`G ∪ b_Γ`. Standing `Λ < 0 D` a maximal classical `C³`
development with `b_Γ = {(t*,t*)}`, `t* < 2 r_in` (`0 < t*` is derived).
For every `q ∈ 𝓑 ∪ 𝓘_T ∪ b_Γ` (`= G ∪ b_Γ`; `𝓘_T := ((closure D \ D) ∩ I_T) \ (𝓑₀ ∪ b_Γ)`,
L.0.2, `I_T = {v = 2 r_in} ∩ T`, written inline as in `Spr247.spbAch`) and every `δ > 0` there is
`η > 0` such that every `p ∈ D` with `|p - q| < η` (the sup distance of `ℝ × ℝ`) has
`0 ≤ r(p) < δ`. -/
theorem spbR0 {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn) :
    ∀ q ∈ singularBoundary rIn D ∪
        (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D)) ∪ centerEndpoint D,
      ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ p ∈ D, dist p q < η → 0 ≤ r p ∧ r p < δ := by
  classical
  have hd := hm.1
  have h0 : 0 < tS := Spr247.tStar_pos hd hb
  obtain ⟨⟨⟨-, hsl, -⟩, -, -, -, -⟩, uE, hspec, -, -, -, -, -, hB, hIT, -, -, hfs, -⟩ :=
    spbStruct hm hΛ hb h0 htS
  intro q hq δ hδ
  rcases hq with hq | hq
  swap
  · -- case q = b_Γ (L.198)
    rw [hb] at hq
    have hqe : q = ((tS, tS) : ℝ × ℝ) := hq
    subst hqe
    refine ⟨δ, hδ, fun p hp hpd => ?_⟩
    have h := (BpMon4.gt08_complete hd hΛ).2.2.1 p hp
    have h1 : dist p.1 tS < δ := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hpd)
    have h2 : dist p.2 tS < δ := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hpd)
    rw [Real.dist_eq, abs_lt] at h1 h2
    exact ⟨h.2.1, by linarith [h.2.2]⟩
  · -- case q ∈ G (L.199-203)
    have hG : uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1 := by
      rcases hq with hq | hq
      · rw [hB] at hq
        exact ⟨hq.1.le, hq.2.1, hq.2.2⟩
      · rw [hIT] at hq
        exact hq.1
    have hfsp : IsFirstSingularPoint rIn D q := hfs q hG
    have hoff : q.1 < q.2 := by
      have h := hsl q.1 (le_trans hspec.1.le hG.1) hG.2.1
      rw [hG.2.2]
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]; linarith [hG.2.1]
      · linarith [hG.2.1]
    obtain ⟨x, hxD, hxt, hxq1, hxq2, -, htrap⟩ :=
      Tn234.spbTn_trappedNeighbourhood hm hΛ hb h0 htS q hfsp.1 hG.2.1
    set σ : ℝ := min (min ((q.1 - x.1) / 2) ((q.2 - x.2) / 2)) ((q.2 - q.1) / 3) with hσdef
    have hσ : 0 < σ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hσa : σ ≤ (q.1 - x.1) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hσb : σ ≤ (q.2 - x.2) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hσc : σ ≤ (q.2 - q.1) / 3 := min_le_right _ _
    obtain ⟨-, y', hy'D, hy'1, hy'2, hry, hx1, hx2⟩ :=
      Spr247.spbR0_smallRPointNearQ hm hΛ hb htS hspec hG hxD hxt hxq1 hxq2 hδ hσ
        (by linarith) (max_lt (by linarith) (by linarith))
    obtain ⟨hNo, hqN, hmono⟩ := spbR0_neighbourhoodMonotone hm hΛ (x := x) (q := q) (y' := y')
      (σ := σ) (δ := δ) hσ htrap hy'D hy'1 hy'2 hry hx1 hx2 rfl
    obtain ⟨η, hη, hηN⟩ := Metric.isOpen_iff.1 hNo q hqN
    refine ⟨η, hη, fun p hp hpd => ?_⟩
    have h := hmono p ⟨hp, hηN (Metric.mem_ball.2 hpd)⟩
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Graph node SPB-R0, limit form: for every
`q ∈ 𝓑 ∪ 𝓘_T ∪ b_Γ`, `Tendsto r (𝓝[D] q) (𝓝 0)` (the same hypotheses as `spbR0`). -/
theorem spbR0_tendsto {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn) :
    ∀ q ∈ singularBoundary rIn D ∪
        (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D)) ∪ centerEndpoint D,
      Tendsto r (nhdsWithin q D) (nhds 0) := by
  intro q hq
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, h⟩ := spbR0 hm hΛ hb htS q hq δ hδ
  have : ∀ᶠ p in nhdsWithin q D, p ∈ D ∧ dist p q < η :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds q hη))
  filter_upwards [this] with p hp
  obtain ⟨h1, h2⟩ := h p hp.1 hp.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
  exact h2
