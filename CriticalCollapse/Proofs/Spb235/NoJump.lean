module

public import CriticalCollapse.Proofs.Spb235.Common

@[expose] public section

namespace CriticalCollapse.Spb235
open Set Filter Topology Geom

/-- Graph node SPB-NOJUMP#ell-vanishes-above-b (steps 2-3):
rectangle extension (GT-23) applied with a missing segment.  Standing setting `Λ < 0`
 and (H): `D` a maximal development with `b_Γ = {(t*,t*)}`,
`0 < t* < 2 r_in`.  Let `u₀ ∈ (0,t*)` with `b := β(u₀) < c := β(u₀⁻)` and let
`[u₁,u₀] × [w,c]` be the trapped box of SPB-TN below `q₀ = (u₀,b)`
(`0 ≤ u₁ < u₀ < w < b`; `∂_v r < 0` on `D ∩ ([u₁,u₀] × [w,c])`).  Put
`ℓ(v) := inf_{s ∈ [u₁,u₀)} r(s,v) (= lim_{s ↑ u₀} r(s,v))`.  Then for every `v'' ∈ (b,c)`
and `R := [u₁,u₀] × [w,v'']`: `R ⊆ T`; the left edge `{u₁} × [w,v'']` and the bottom edge
`[u₁,u₀] × {w}` lie in `D`; `R ∩ D = R \ ({u₀} × [b,v''])` and `q₀ ∈ R \ D`; `inf_{R∩D} r = 0`
(GT-23); `r ≥ ℓ(v'')` on `R ∩ D`; and `ℓ(v'') = 0`, both as the infimum and as the limit
`lim_{s ↑ u₀} r(s,v'') = 0`. -/
theorem spbNojump_ellVanishesAboveB {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (_h0 : 0 < tS)
    (htS : tS < 2 * rIn)
    {u₀ : ℝ} (hu0 : 0 < u₀) (hu0t : u₀ < tS)
    (hbc : sliceBeta rIn D u₀ < sliceBetaLeft rIn D u₀)
    {u₁ w : ℝ} (hu₁ : 0 ≤ u₁) (hu₁u₀ : u₁ < u₀) (hu₀w : u₀ < w) (hwb : w < sliceBeta rIn D u₀)
    (htrap : ∀ p ∈ D, p ∈ Icc u₁ u₀ ×ˢ Icc w (sliceBetaLeft rIn D u₀) → partialV D r p < 0) :
    ∀ v'', sliceBeta rIn D u₀ < v'' → v'' < sliceBetaLeft rIn D u₀ →
      Icc u₁ u₀ ×ˢ Icc w v'' ⊆ domainOfDependence rIn ∧
      {u₁} ×ˢ Icc w v'' ⊆ D ∧ Icc u₁ u₀ ×ˢ {w} ⊆ D ∧
      (Icc u₁ u₀ ×ˢ Icc w v'') ∩ D =
        (Icc u₁ u₀ ×ˢ Icc w v'') \ ({u₀} ×ˢ Icc (sliceBeta rIn D u₀) v'') ∧
      ((u₀, sliceBeta rIn D u₀) ∈ (Icc u₁ u₀ ×ˢ Icc w v'') \ D) ∧
      sInf (r '' ((Icc u₁ u₀ ×ˢ Icc w v'') ∩ D)) = 0 ∧
      (∀ p ∈ (Icc u₁ u₀ ×ˢ Icc w v'') ∩ D,
        sInf ((fun s => r (s, v'')) '' Ico u₁ u₀) ≤ r p) ∧
      sInf ((fun s => r (s, v'')) '' Ico u₁ u₀) = 0 ∧
      Tendsto (fun s => r (s, v'')) (𝓝[<] u₀) (𝓝 0) := by
  classical
  intro v'' hbv hvc
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  set b := sliceBeta rIn D u₀ with hbdef
  set c := sliceBetaLeft rIn D u₀ with hcdef
  have hr0 : ∀ p ∈ D, 0 ≤ r p := fun p hp => (hd.2.2.2.2.2.2.1 p hp).1
  -- the left limit is at most each earlier value, and at most 2 r_in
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
  -- slices
  have hDlt : ∀ u, u₁ ≤ u → u < u₀ → ∀ v, u ≤ v → v < c → ((u, v) : ℝ × ℝ) ∈ D := by
    intro u hu1 huu0 v huv hvc'
    exact slice_mem_of_lt hd hb htS hline (hu₁.trans hu1) (huu0.trans hu0t) huv
      (lt_of_lt_of_le hvc' (hcle u (hu₁.trans hu1) huu0))
  have hD0 : ∀ v, u₀ ≤ v → v < b → ((u₀, v) : ℝ × ℝ) ∈ D := fun v h1 h2 =>
    slice_mem_of_lt hd hb htS hline hu0.le hu0t h1 h2
  have htop : ((u₀, 2 * rIn) : ℝ × ℝ) ∉ D := by
    intro h
    have : b = 2 * rIn := by
      simp [hbdef, sliceBeta, h]
    linarith
  have hnD0 : ∀ v, b ≤ v → ((u₀, v) : ℝ × ℝ) ∉ D := by
    intro v hv hmem
    have := (slice_mem_iff_of_not_top hd hb htS hline hu0.le hu0t htop).1 hmem
    linarith [this.2]
  -- the rectangle
  set R : Set (ℝ × ℝ) := Icc u₁ u₀ ×ˢ Icc w v'' with hR
  have hRT : R ⊆ domainOfDependence rIn := by
    rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨hu₁.trans h1, by linarith, by linarith⟩
  have hRD : ∀ u v, ((u, v) : ℝ × ℝ) ∈ R → (((u, v) : ℝ × ℝ) ∈ D ↔ ¬ (u = u₀ ∧ b ≤ v)) := by
    rintro u v ⟨⟨h1, h2⟩, h3, h4⟩
    rcases lt_or_eq_of_le h2 with hlt | heq
    · refine ⟨fun _ h => by linarith [h.1], fun _ => hDlt u h1 hlt v (by linarith) (by linarith)⟩
    · subst heq
      constructor
      · intro hmem h
        exact hnD0 v h.2 hmem
      · intro hn
        exact hD0 v (by linarith) (lt_of_not_ge fun h => hn ⟨rfl, h⟩)
  have hL : {u₁} ×ˢ Icc w v'' ⊆ D := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu : u = u₁ := hu
    subst hu
    exact hDlt u le_rfl hu₁u₀ v (by linarith [hv.1]) (by linarith [hv.2])
  have hB : Icc u₁ u₀ ×ˢ {w} ⊆ D := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hv : v = w := hv
    subst hv
    have : ((u, v) : ℝ × ℝ) ∈ R := ⟨hu, le_rfl, by linarith⟩
    exact (hRD u v this).2 (fun h => by linarith [h.2])
  have hset : R ∩ D = R \ ({u₀} ×ˢ Icc b v'') := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hp, hpD⟩
      refine ⟨hp, fun h => ?_⟩
      exact ((hRD u v hp).1 hpD) ⟨h.1, h.2.1⟩
    · rintro ⟨hp, hn⟩
      refine ⟨hp, (hRD u v hp).2 fun h => hn ⟨h.1, h.2, hp.2.2⟩⟩
  have hq0R : ((u₀, b) : ℝ × ℝ) ∈ R := ⟨⟨hu₁u₀.le, le_rfl⟩, hwb.le, hbv.le⟩
  have hq0D : ((u₀, b) : ℝ × ℝ) ∉ D := hnD0 b le_rfl
  -- monotonicity of r(u,.) on trapped segments
  have hvanti : ∀ u, u₁ ≤ u → u < u₀ → ∀ v, w ≤ v → v ≤ v'' → r (u, v'') ≤ r (u, v) := by
    intro u hu1 huu0 v hwv hvv
    have hseg : ∀ t ∈ Icc v v'', ((u, t) : ℝ × ℝ) ∈ D := fun t ht =>
      hDlt u hu1 huu0 t (by linarith [ht.1]) (by linarith [ht.2])
    have hneg : ∀ t ∈ Icc v v'', partialV D r (u, t) ≤ 0 := fun t ht =>
      (htrap _ (hseg t ht) ⟨⟨hu1, huu0.le⟩, by linarith [ht.1], by linarith [ht.2]⟩).le
    exact r_antitoneOn_v hd hseg hneg ⟨le_rfl, hvv⟩ ⟨hvv, le_rfl⟩ hvv
  -- the infimum ℓ(v'')
  set ℓ := sInf ((fun s => r (s, v'')) '' Ico u₁ u₀) with hℓ
  have hbdd : BddBelow ((fun s => r (s, v'')) '' Ico u₁ u₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    exact hr0 _ (hDlt s hs1 hs2 v'' (by linarith) hvc)
  have hℓle : ∀ s, u₁ ≤ s → s < u₀ → ℓ ≤ r (s, v'') := fun s hs1 hs2 =>
    csInf_le hbdd ⟨s, ⟨hs1, hs2⟩, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    apply Real.sInf_nonneg
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    exact hr0 _ (hDlt s hs1 hs2 v'' (by linarith) hvc)
  -- continuity at the points (u₀, v), v ∈ [w, b)
  have hcont : ∀ v, w ≤ v → v < b → ℓ ≤ r (u₀, v) := by
    intro v hwv hvb
    have hmem : ((u₀, v) : ℝ × ℝ) ∈ D := hD0 v (by linarith) hvb
    have h1 : Tendsto (fun s : ℝ => ((s, v) : ℝ × ℝ)) (𝓝[<] u₀) (𝓝[D] ((u₀, v) : ℝ × ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(((continuous_id.prodMk continuous_const).tendsto u₀)).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hu₁u₀] with s hs
      exact hDlt s hs.1.le hs.2 v (by linarith [hs.2]) (by linarith)
    have h2 := (r_continuousOn hd _ hmem).tendsto.comp h1
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hu₁u₀] with s hs
    exact (hℓle s hs.1.le hs.2).trans (hvanti s hs.1.le hs.2 v hwv (by linarith))
  have hrℓ : ∀ p ∈ R ∩ D, ℓ ≤ r p := by
    rintro ⟨u, v⟩ ⟨hp, hpD⟩
    rcases lt_or_eq_of_le hp.1.2 with hlt | heq
    · exact (hℓle u hp.1.1 hlt).trans (hvanti u hp.1.1 hlt v hp.2.1 hp.2.2)
    · subst heq
      have hvb : v < b := lt_of_not_ge fun h => ((hRD _ v hp).1 hpD) ⟨rfl, h⟩
      exact hcont v hp.2.1 hvb
  -- GT-23
  have hsup_le : sInf (r '' (R ∩ D)) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hall := (Gt214.gt23 hm hΛ hRT hL hB hpos).1
    exact hq0D (hall hq0R)
  have hne : (r '' (R ∩ D)).Nonempty :=
    ⟨r (u₁, w), mem_image_of_mem r
      ⟨⟨⟨le_rfl, hu₁u₀.le⟩, le_rfl, by linarith⟩, hL ⟨rfl, le_rfl, by linarith⟩⟩⟩
  have hge : 0 ≤ sInf (r '' (R ∩ D)) := by
    apply Real.sInf_nonneg
    rintro _ ⟨p, hp, rfl⟩
    exact hr0 p hp.2
  have hsInf : sInf (r '' (R ∩ D)) = 0 := le_antisymm hsup_le hge
  have hℓs : ℓ ≤ sInf (r '' (R ∩ D)) := by
    apply le_csInf hne
    rintro _ ⟨p, hp, rfl⟩
    exact hrℓ p hp
  have hℓeq : ℓ = 0 := le_antisymm (by linarith) hℓ0
  -- the limit
  have hlim : Tendsto (fun s => r (s, v'')) (𝓝[<] u₀) (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [Ioo_mem_nhdsLT hu₁u₀] with s hs
      exact lt_of_lt_of_le ha (hr0 _ (hDlt s hs.1.le hs.2 v'' (by linarith [hs.2]) hvc))
    · intro a ha
      have hne' : ((fun s => r (s, v'')) '' Ico u₁ u₀).Nonempty :=
        ⟨_, mem_image_of_mem _ (show u₁ ∈ Ico u₁ u₀ from ⟨le_rfl, hu₁u₀⟩)⟩
      obtain ⟨_, ⟨s0, hs0, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne' (by rw [← hℓ, hℓeq]; exact ha)
      filter_upwards [Ioo_mem_nhdsLT hs0.2] with s hs
      have hseg : ∀ t ∈ Icc s0 s, ((t, v'') : ℝ × ℝ) ∈ D := fun t ht =>
        hDlt t (hs0.1.trans ht.1) (lt_of_le_of_lt ht.2 hs.2) v'' (by linarith [ht.2, hs.2])
          hvc
      have := r_antitoneOn_u hd hΛ hseg ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
      exact lt_of_le_of_lt this hlt
  exact ⟨hRT, hL, hB, hset, ⟨hq0R, hq0D⟩, hsInf, hrℓ, hℓeq, hlim⟩

end CriticalCollapse.Spb235
