module

public import CriticalCollapse.Proofs.Ms237.Monotone
public import CriticalCollapse.Proofs.Spb235.Box

@[expose] public section

namespace CriticalCollapse.Ms237
open Set Filter Topology Geom Spb235

/-- Graph node SPB-NOJUMP: no outgoing null pieces.
Standing setting `Λ < 0 D` is a maximal development with
`b_Γ = {(t*,t*)}`, `0 < t* < 2 r_in`.  Then `β(u⁻) = β(u)` for every `u ∈ (0,t*)`
(here `β(u⁻)` is the landed `sliceBetaLeft`, `= lim_{s↑u} β(s)`, with the convention
`β(u_e⁻) = 2 r_in`); if `u_e < t*` (`u_e` the unique number of SPB-SLICE(b),
`{u ∈ [0,t*) : (u,2 r_in) ∈ D} = [0,u_e)`) then `β(u_e) = 2 r_in`; and with SPB-SLICE(c)
`β` is continuous on `[0,t*)`. -/
theorem spbNojump {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (h0 : 0 < tS)
    (htS : tS < 2 * rIn) :
    (∀ u, 0 < u → u < tS → sliceBetaLeft rIn D u = sliceBeta rIn D u) ∧
    (∀ uE : ℝ, 0 < uE → uE ≤ tS →
      {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Ico 0 uE → uE < tS →
        sliceBeta rIn D uE = 2 * rIn) ∧
    ContinuousOn (sliceBeta rIn D) (Ico 0 tS) := by
  classical
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  have hD := spbSlice_partD hd hb htS hline
  -- clause 1
  have hleft : ∀ u₀, 0 < u₀ → u₀ < tS → sliceBetaLeft rIn D u₀ = sliceBeta rIn D u₀ := by
    intro u₀ hu0 hu0t
    refine le_antisymm ?_ (hD.1 u₀ hu0 hu0t).2
    by_contra hbc
    push Not at hbc
    set b := sliceBeta rIn D u₀ with hbdef
    set c := sliceBetaLeft rIn D u₀ with hcdef
    obtain ⟨u₁, w, hu₁, hu₁u₀, hu₀w, hwb, htrap⟩ :=
      spbNojump_trappedBox hm hΛ hb h0 htS hu0 hu0t hbc
    have hell := spbNojump_ellVanishesAboveB hm hΛ hb h0 htS hu0 hu0t hbc hu₁ hu₁u₀ hu₀w hwb htrap
    have hcle : ∀ u, 0 ≤ u → u < u₀ → c ≤ sliceBeta rIn D u := by
      intro u hu0' huu0
      have hne : u₀ ≠ 0 := hu0.ne'
      have hbdd : BddBelow (sliceBeta rIn D '' Ico 0 u₀) := by
        refine ⟨tS, ?_⟩
        rintro _ ⟨s, ⟨hs0, hsu⟩, rfl⟩
        exact (slice_beta_bounds hd hb htS hline hs0 (hsu.trans hu0t)).1.le
      simp only [hcdef, sliceBetaLeft, hne, ite_false]
      exact csInf_le hbdd ⟨u, ⟨hu0', huu0⟩, rfl⟩
    have hDlt : ∀ u, u₁ ≤ u → u < u₀ → ∀ v, u ≤ v → v < c → ((u, v) : ℝ × ℝ) ∈ D := by
      intro u hu1 huu0 v huv hvc'
      exact slice_mem_of_lt hd hb htS hline (hu₁.trans hu1) (huu0.trans hu0t) huv
        (lt_of_lt_of_le hvc' (hcle u (hu₁.trans hu1) huu0))
    -- v' < v'' in (b,c)
    set v' := b + (c - b) / 3 with hv'
    set v'' := b + 2 * (c - b) / 3 with hv''
    have hbv' : b < v' := by rw [hv']; linarith
    have hv'v'' : v' < v'' := by rw [hv', hv'']; linarith
    have hv''c : v'' < c := by rw [hv'']; linarith
    have hv'c : v' < c := hv'v''.trans hv''c
    have h1 := (hell v' hbv' hv'c).2.2.2.2.2.2.2.2
    have h2 := (hell v'' (hbv'.trans hv'v'') hv''c).2.2.2.2.2.2.2.2
    -- the strict decrease at u₁
    have hseg1 : ∀ t ∈ Icc v' v'', ((u₁, t) : ℝ × ℝ) ∈ D := fun t ht =>
      hDlt u₁ le_rfl hu₁u₀ t (by linarith [ht.1]) (by linarith [ht.2])
    have hneg1 : ∀ t ∈ Icc v' v'', partialV D r (u₁, t) < 0 := fun t ht =>
      htrap _ (hseg1 t ht) ⟨⟨le_rfl, hu₁u₀.le⟩, by linarith [ht.1], by linarith [ht.2]⟩
    have hκ : r (u₁, v'') < r (u₁, v') :=
      r_strictAntiOn_v hd hseg1 hneg1 ⟨le_rfl, hv'v''.le⟩ ⟨hv'v''.le, le_rfl⟩ hv'v''
    -- the increment bound for s in (u₁,u₀)
    have hbound : ∀ᶠ s in 𝓝[<] u₀, r (s, v'') - r (s, v') ≤ r (u₁, v'') - r (u₁, v') := by
      filter_upwards [Ioo_mem_nhdsLT hu₁u₀] with s hs
      refine r_increment_antitone_u hd hΛ hs.1.le hv'v''.le ?_
      intro t ht v hv
      exact hDlt t ht.1 (lt_of_le_of_lt ht.2 hs.2) v (by linarith [ht.2, hs.2, hv.1])
        (by linarith [hv.2])
    have hlim : Tendsto (fun s => r (s, v'') - r (s, v')) (𝓝[<] u₀) (𝓝 (0 - 0)) :=
      h2.sub h1
    have := le_of_tendsto hlim hbound
    linarith
  refine ⟨hleft, ?_, ?_⟩
  · -- clause 2
    intro uE huE0 huEt hset huEl
    have hne : uE ≠ 0 := huE0.ne'
    have himg : sliceBeta rIn D '' Ico 0 uE = {2 * rIn} := by
      apply Set.eq_singleton_iff_unique_mem.2
      refine ⟨⟨0, ⟨le_rfl, huE0⟩, ?_⟩, ?_⟩
      · have h00 : ((0 : ℝ) ∈ {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D}) := by
          rw [hset]; exact ⟨le_rfl, huE0⟩
        simp [sliceBeta, h00.2]
      · rintro _ ⟨s, hs, rfl⟩
        have hs' : s ∈ {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} := by
          rw [hset]; exact hs
        simp [sliceBeta, hs'.2]
    have := hleft uE huE0 huEl
    rw [← this]
    simp only [sliceBetaLeft, hne, ite_false, himg, csInf_singleton]
  · -- clause 3
    intro u hu
    have hR := (spbSlice_partsABC hd hb htS hline).2.2 u hu.1 hu.2
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h
      exact hR.mono Ico_subset_Ici_self
    · have hL : ContinuousWithinAt (sliceBeta rIn D) (Iic u) u := by
        have h1 : ContinuousWithinAt (sliceBeta rIn D) (Iio u) u := by
          have := (hD.1 u h hu.2).1
          rwa [hleft u h hu.2] at this
        rw [← Iio_insert]
        exact continuousWithinAt_insert_self.2 h1
      have hat : ContinuousAt (sliceBeta rIn D) u :=
        continuousAt_iff_continuous_left_right.2 ⟨hL, hR⟩
      exact hat.continuousWithinAt

end CriticalCollapse.Ms237
