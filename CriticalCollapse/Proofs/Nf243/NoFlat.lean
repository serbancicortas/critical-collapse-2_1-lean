module

public import CriticalCollapse.Proofs.Ms237.NoJump
public import CriticalCollapse.Proofs.Spb235.NoFlat

@[expose] public section

namespace CriticalCollapse.Nf243
open Set Filter Topology Geom Spb235 Ms237

variable {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

/-- Helper (GT-08(b), `∂_u r < 0`): along a horizontal segment of
`D`, `r(·, v)` is strictly decreasing (`Λ < 0`). -/
theorem r_strictAntiOn_u (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0) {v a b : ℝ}
    (hseg : ∀ s ∈ Icc a b, ((s, v) : ℝ × ℝ) ∈ D) :
    StrictAntiOn (fun s => r (s, v)) (Icc a b) := by
  have hmaps : MapsTo (fun s : ℝ => ((s, v) : ℝ × ℝ)) (Icc a b) D := fun t ht => hseg t ht
  have hcont : ContinuousOn (fun s => r (s, v)) (Icc a b) :=
    (r_continuousOn hd).comp (by fun_prop) hmaps
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hcont
    (f' := fun s => partialU D r (s, v)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact hasDerivWithinAt_uslice (r_diffWithinAt hd (hseg x (Ioo_subset_Icc_self hx)))
      (fun s hs => hseg s (Ioo_subset_Icc_self hs))
  · intro x hx
    rw [interior_Icc] at hx
    exact (BpMon4.gt08_complete hd hΛ).2.1 _ (hseg x (Ioo_subset_Icc_self hx))

/-- Helper (the level-set argument of SPB-NOFLAT): if
`u_e ≤ a < b < t*`, `β = c` on `[a,b]` and `β(u) ≠ c` for `u ∈ [u_e,a)`, we reach a contradiction
(steps 1-4: trapped box below `q_a = (a,c)`, `M ≡ 0` on `(a,b]` by the landed
`spbNoflat_mVanishesRightOfA`, and the GT-08(a) increment bound gives `0 ≤ -κ < 0`). -/
theorem noflat_noLevelInterval (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (h0 : 0 < tS)
    (htS : tS < 2 * rIn)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Ico 0 uE)
    {a b c : ℝ} (hua : uE ≤ a) (hab : a < b) (hbt : b < tS)
    (hβ : ∀ u ∈ Icc a b, sliceBeta rIn D u = c)
    (hmin : ∀ u, uE ≤ u → u < a → sliceBeta rIn D u ≠ c) : False := by
  classical
  have hd := hm.1
  obtain ⟨u₁, w, hu₁, hu₁a, hbw, hwc, htrap⟩ :=
    spbNoflat_trappedBox hm hΛ hb h0 htS huE hua hab hbt hβ
  have hmain := spbNoflat_mVanishesRightOfA hm hΛ hb h0 htS huE hua hab hbt hβ hmin
    hu₁ hu₁a hbw hwc htrap
  -- the box [u₁,b] × [w,c) lies in D
  have hbox : ∀ t, u₁ ≤ t → t ≤ b → ∀ v, w ≤ v → v < c → ((t, v) : ℝ × ℝ) ∈ D := by
    intro t h1 h2 v hv1 hv2
    have hb' := hmain b hab le_rfl
    have hRt : ((t, v) : ℝ × ℝ) ∈ Icc u₁ b ×ˢ Icc w c := ⟨⟨h1, h2⟩, hv1, hv2.le⟩
    have : ((t, v) : ℝ × ℝ) ∈ (Icc u₁ b ×ˢ Icc w c) \ (Icc a b ×ˢ {c}) :=
      ⟨hRt, fun h => hv2.ne h.2⟩
    rw [← hb'.2.2.2.1] at this
    exact this.2
  -- a < u' < u'' := b
  set u' := (a + b) / 2 with hu'
  have hau' : a < u' := by rw [hu']; linarith
  have hu'b : u' < b := by rw [hu']; linarith
  have hu'1 : u₁ ≤ u' := (hu₁a.trans hau').le
  -- strict decrease at height w
  have hκ : r (b, w) < r (u', w) := by
    have hseg : ∀ t ∈ Icc u' b, ((t, w) : ℝ × ℝ) ∈ D := fun t ht =>
      hbox t (hu'1.trans ht.1) ht.2 w le_rfl hwc
    exact r_strictAntiOn_u hd hΛ hseg ⟨le_rfl, hu'b.le⟩ ⟨hu'b.le, le_rfl⟩ hu'b
  -- limits
  have h1 := (hmain u' hau' hu'b.le).2.2.2.2.2.2.2.2
  have h2 := (hmain b hab le_rfl).2.2.2.2.2.2.2.2
  have hbound : ∀ᶠ s in 𝓝[<] c, r (b, s) - r (u', s) ≤ r (b, w) - r (u', w) := by
    filter_upwards [Ioo_mem_nhdsLT hwc] with s hs
    have := r_increment_antitone_u hd hΛ (u₁ := u') (s := b) hu'b.le hs.1.le
      (v' := w) (v'' := s) (fun t ht v hv =>
        hbox t (hu'1.trans ht.1) ht.2 v hv.1 (lt_of_le_of_lt hv.2 hs.2))
    linarith
  have hlim : Tendsto (fun s => r (b, s) - r (u', s)) (𝓝[<] c) (𝓝 (0 - 0)) := h2.sub h1
  have := le_of_tendsto hlim hbound
  linarith

/-- Graph node SPB-NOFLAT: no incoming null pieces.
Standing setting `Λ < 0 D` is a maximal classical `C³` development (`IsMaximalDevelopment 3`) with
`b_Γ = {(t*,t*)}`, `0 < t* < 2 r_in`; and `u_e < t*`, where `u_e` is the number of SPB-SLICE(b)
(`0 < u_e ≤ t*`, `{u ∈ [0,t*) : (u,2 r_in) ∈ D} = [0,u_e)`).  Then `β` is strictly decreasing on
`[u_e,t*)`; in particular `β(u) < 2 r_in` for `u ∈ (u_e,t*)`. -/
theorem spbNoflat {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (h0 : 0 < tS)
    (htS : tS < 2 * rIn)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Ico 0 uE)
    (huEt : uE < tS) :
    StrictAntiOn (sliceBeta rIn D) (Ico uE tS) ∧
      ∀ u ∈ Ioo uE tS, sliceBeta rIn D u < 2 * rIn := by
  classical
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  have hanti := (spbSlice_partsABC hd hb htS hline).1.2.2
  obtain ⟨-, hjump2, hcont⟩ := spbNojump hm hΛ hb h0 htS
  have hstrict : StrictAntiOn (sliceBeta rIn D) (Ico uE tS) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := huE.1.le.trans hx.1
    have hle : sliceBeta rIn D y ≤ sliceBeta rIn D x :=
      hanti ⟨hx0, hx.2⟩ ⟨huE.1.le.trans hy.1, hy.2⟩ hxy.le
    refine lt_of_le_of_ne hle fun heq => ?_
    -- level set S = {u ∈ [uE,y] | β u = c}
    set c := sliceBeta rIn D y with hc
    set S : Set ℝ := {u | u ∈ Icc uE y ∧ sliceBeta rIn D u = c} with hS
    have hcontIcc : ContinuousOn (sliceBeta rIn D) (Icc uE y) :=
      hcont.mono (fun u hu => ⟨huE.1.le.trans hu.1, lt_of_le_of_lt hu.2 hy.2⟩)
    have hSclosed : IsClosed S := by
      have := hcontIcc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := c))
      convert this using 1
      ext u; simp [hS]
    have hySS : y ∈ S := ⟨⟨hy.1, le_rfl⟩, rfl⟩
    have hSne : S.Nonempty := ⟨y, hySS⟩
    have hSbdd : BddBelow S := ⟨uE, fun u hu => hu.1.1⟩
    set a := sInf S with ha
    have haS : a ∈ S := hSclosed.csInf_mem hSne hSbdd
    have hua : uE ≤ a := haS.1.1
    have hay : a ≤ y := haS.1.2
    have hax : a ≤ x := by
      have : x ∈ S := ⟨⟨hx.1, hxy.le⟩, heq.symm⟩
      exact csInf_le hSbdd this
    have hay' : a < y := lt_of_le_of_lt hax hxy
    have hβ : ∀ u ∈ Icc a y, sliceBeta rIn D u = c := by
      intro u hu
      have hu0 : 0 ≤ u := (huE.1.le.trans hua).trans hu.1
      have hut : u < tS := lt_of_le_of_lt hu.2 hy.2
      have h1 : sliceBeta rIn D y ≤ sliceBeta rIn D u :=
        hanti ⟨hu0, hut⟩ ⟨huE.1.le.trans hy.1, hy.2⟩ hu.2
      have h2 : sliceBeta rIn D u ≤ sliceBeta rIn D a :=
        hanti ⟨huE.1.le.trans hua, hay.trans_lt hy.2⟩ ⟨hu0, hut⟩ hu.1
      have h3 : sliceBeta rIn D a = c := haS.2
      exact le_antisymm (h3 ▸ h2) h1
    have hmin : ∀ u, uE ≤ u → u < a → sliceBeta rIn D u ≠ c := by
      intro u hu1 hu2 hcu
      have : u ∈ S := ⟨⟨hu1, (hu2.trans hay').le⟩, hcu⟩
      exact absurd (csInf_le hSbdd this) (not_le.2 hu2)
    exact noflat_noLevelInterval hm hΛ hb h0 htS huE hua hay' hy.2 hβ hmin
  refine ⟨hstrict, fun u hu => ?_⟩
  have h1 := hstrict ⟨le_rfl, huEt⟩ ⟨hu.1.le, hu.2⟩ hu.1
  rwa [hjump2 uE huE.1 huE.2.1 huE.2.2 huEt] at h1

end CriticalCollapse.Nf243
