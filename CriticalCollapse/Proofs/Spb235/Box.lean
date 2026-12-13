module

public import CriticalCollapse.Proofs.Spb235.Common

@[expose] public section

namespace CriticalCollapse.Spb235
open Set Filter Topology Geom

/-- Graph node SPB-NOJUMP#ell-vanishes-above-b (step 1): under the
node's hypotheses (`Λ < 0` standing, (H), `u₀ ∈ (0,t*)`, `b := β(u₀) < c := β(u₀⁻)`), SPB-TN
at `q₀ = (u₀,b) ∈ T \ D` supplies the trapped box `[u₁,u₀] × [w,c]` with
`0 ≤ u₁ < u₀ < w < b` used as a hypothesis in `spbNojump_ellVanishesAboveB`. -/
theorem spbNojump_trappedBox {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (h0 : 0 < tS)
    (htS : tS < 2 * rIn)
    {u₀ : ℝ} (hu0 : 0 < u₀) (hu0t : u₀ < tS)
    (hbc : sliceBeta rIn D u₀ < sliceBetaLeft rIn D u₀) :
    ∃ u₁ w : ℝ, 0 ≤ u₁ ∧ u₁ < u₀ ∧ u₀ < w ∧ w < sliceBeta rIn D u₀ ∧
      ∀ p ∈ D, p ∈ Icc u₁ u₀ ×ˢ Icc w (sliceBetaLeft rIn D u₀) → partialV D r p < 0 := by
  classical
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  set b := sliceBeta rIn D u₀ with hbdef
  set c := sliceBetaLeft rIn D u₀ with hcdef
  have hcle : ∀ u, 0 ≤ u → u < u₀ → c ≤ sliceBeta rIn D u := by
    intro u hu0' huu0
    have hne : u₀ ≠ 0 := hu0.ne'
    have hbdd : BddBelow (sliceBeta rIn D '' Ico 0 u₀) := by
      refine ⟨tS, ?_⟩
      rintro _ ⟨s, ⟨hs0, hsu⟩, rfl⟩
      exact (slice_beta_bounds hd hb htS hline hs0 (hsu.trans hu0t)).1.le
    simp only [hcdef, sliceBetaLeft, hne, ite_false]
    exact csInf_le hbdd ⟨u, ⟨hu0', huu0⟩, rfl⟩
  have hc2 : c ≤ 2 * rIn :=
    (hcle 0 le_rfl hu0).trans (slice_beta_bounds hd hb htS hline le_rfl (hu0.trans hu0t)).2
  have hbT : tS < b := (slice_beta_bounds hd hb htS hline hu0.le hu0t).1
  have htop : ((u₀, 2 * rIn) : ℝ × ℝ) ∉ D := by
    intro h
    have : b = 2 * rIn := by
      simp [hbdef, sliceBeta, h]
    linarith
  have hq0T : ((u₀, b) : ℝ × ℝ) ∈ domainOfDependence rIn :=
    ⟨hu0.le, by linarith, by linarith⟩
  have hq0D : ((u₀, b) : ℝ × ℝ) ∉ D := by
    intro h
    have := ((slice_mem_iff_of_not_top hd hb htS hline hu0.le hu0t htop).1 h).2
    exact lt_irrefl _ this
  obtain ⟨x, hxD, -, hx1, hx2, -, htr⟩ :=
    Tn234.spbTn_trappedNeighbourhood hm hΛ hb h0 htS (u₀, b) ⟨hq0T, hq0D⟩ hu0t
  have hx0 : 0 ≤ x.1 := (hd.2.1 hxD).1
  simp only at hx1 hx2
  have hu0b : u₀ < b := by linarith
  have hmax := max_lt hx2 hu0b
  refine ⟨(x.1 + u₀) / 2, (max x.2 u₀ + b) / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · have := le_max_right x.2 u₀
    linarith
  · linarith
  · intro p hp hpb
    refine htr p hp ?_ ?_
    · linarith [hpb.1.1]
    · have := le_max_left x.2 u₀
      linarith [hpb.2.1]

/-- Graph node SPB-NOFLAT#M-vanishes-right-of-a (step 1): under the
node's hypotheses (`Λ < 0` standing, (H), `u_e ≤ a < b < t*`, `β = c` on `[a,b]`, `a` minimal),
SPB-TN at `q_a = (a,c) ∈ T \ D` supplies the trapped box `[u₁,b] × [w,c]` with
`0 ≤ u₁ < a`, `b < w < c`, used as a hypothesis in `spbNoflat_mVanishesRightOfA`. -/
theorem spbNoflat_trappedBox {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (h0 : 0 < tS)
    (htS : tS < 2 * rIn)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Ico 0 uE)
    {a b c : ℝ} (hua : uE ≤ a) (hab : a < b) (hbt : b < tS)
    (hβ : ∀ u ∈ Icc a b, sliceBeta rIn D u = c) :
    ∃ u₁ w : ℝ, 0 ≤ u₁ ∧ u₁ < a ∧ b < w ∧ w < c ∧
      ∀ p ∈ D, p ∈ Icc u₁ b ×ˢ Icc w c → partialV D r p < 0 := by
  classical
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  have ha0 : 0 ≤ a := (huE.1.le).trans hua
  have hat : a < tS := hab.trans hbt
  have hca : sliceBeta rIn D a = c := hβ a ⟨le_rfl, hab.le⟩
  have hcb : sliceBeta rIn D b = c := hβ b ⟨hab.le, le_rfl⟩
  obtain ⟨hcT, hc2⟩ := slice_beta_bounds hd hb htS hline ha0 hat
  rw [hca] at hcT hc2
  have hnottop : ((a, 2 * rIn) : ℝ × ℝ) ∉ D := by
    intro hmem
    have : a ∈ {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} := ⟨⟨ha0, hat⟩, hmem⟩
    rw [huE.2.2] at this
    exact absurd this.2 (not_lt.2 hua)
  have hqaT : ((a, c) : ℝ × ℝ) ∈ domainOfDependence rIn := ⟨ha0, by linarith, hc2⟩
  have hqaD : ((a, c) : ℝ × ℝ) ∉ D := by
    intro h
    have := ((slice_mem_iff_of_not_top hd hb htS hline ha0 hat hnottop).1 h).2
    rw [hca] at this
    exact lt_irrefl _ this
  obtain ⟨x, hxD, -, hx1, hx2, -, htr⟩ :=
    Tn234.spbTn_trappedNeighbourhood hm hΛ hb h0 htS (a, c) ⟨hqaT, hqaD⟩ hat
  have hx0 : 0 ≤ x.1 := (hd.2.1 hxD).1
  simp only at hx1 hx2
  have hbc : b < c := by linarith
  have hmax := max_lt hx2 hbc
  refine ⟨(x.1 + a) / 2, (max x.2 b + c) / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · have := le_max_right x.2 b
    linarith
  · linarith
  · intro p hp hpb
    refine htr p hp ?_ ?_
    · linarith [hpb.1.1]
    · have := le_max_left x.2 b
      linarith [hpb.2.1]

end CriticalCollapse.Spb235
