module

public import CriticalCollapse.Proofs.Spb235.Common

@[expose] public section

namespace CriticalCollapse.Spb235
open Set Filter Topology Geom

/-- Graph node SPB-NOFLAT#M-vanishes-right-of-a (steps 1-3):
rectangle extension (GT-23) applied with a missing horizontal segment.  Standing setting `Λ < 0`
 and (H): `D` a maximal development with `b_Γ = {(t*,t*)}`,
`0 < t* < 2 r_in`; `u_e` is the number of SPB-SLICE(b) (`uE`, `0 < u_e ≤ t*`,
`{u ∈ [0,t*) : (u,2 r_in) ∈ D} = [0,u_e)`).  Let `u_e ≤ a < b < t*` with `β = c` on `[a,b]`
and `a` minimal (`β(u) ≠ c` for `u ∈ [u_e,a)`), and let `[u₁,b] × [w,c]` be the trapped box of
SPB-TN below `q_a = (a,c)` (`0 ≤ u₁ < a`, `b < w < c`; `∂_v r < 0` on `D ∩ ([u₁,b] × [w,c])`).
Put `M(u) := inf_{v ∈ [w,c)} r(u,v) (= lim_{v ↑ c} r(u,v))`.  Then for every `u' ∈ (a,b]`
and `R := [u₁,u'] × [w,c]`: `R ⊆ T`; the left edge `{u₁} × [w,c]` and the bottom edge
`[u₁,u'] × {w}` lie in `D`; `R ∩ D = R \ ([a,u'] × {c})` and `q_a ∈ R \ D`; `inf_{R∩D} r = 0`
(GT-23); `r ≥ M(u')` on `R ∩ D`; and `M(u') = 0`, both as the infimum and as the limit
`lim_{v ↑ c} r(u',v) = 0`. -/
theorem spbNoflat_mVanishesRightOfA {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (_h0 : 0 < tS)
    (htS : tS < 2 * rIn)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Ico 0 uE)
    {a b c : ℝ} (hua : uE ≤ a) (hab : a < b) (hbt : b < tS)
    (hβ : ∀ u ∈ Icc a b, sliceBeta rIn D u = c)
    (hmin : ∀ u, uE ≤ u → u < a → sliceBeta rIn D u ≠ c)
    {u₁ w : ℝ} (hu₁ : 0 ≤ u₁) (hu₁a : u₁ < a) (hbw : b < w) (hwc : w < c)
    (htrap : ∀ p ∈ D, p ∈ Icc u₁ b ×ˢ Icc w c → partialV D r p < 0) :
    ∀ u', a < u' → u' ≤ b →
      Icc u₁ u' ×ˢ Icc w c ⊆ domainOfDependence rIn ∧
      {u₁} ×ˢ Icc w c ⊆ D ∧ Icc u₁ u' ×ˢ {w} ⊆ D ∧
      (Icc u₁ u' ×ˢ Icc w c) ∩ D = (Icc u₁ u' ×ˢ Icc w c) \ (Icc a u' ×ˢ {c}) ∧
      ((a, c) ∈ (Icc u₁ u' ×ˢ Icc w c) \ D) ∧
      sInf (r '' ((Icc u₁ u' ×ˢ Icc w c) ∩ D)) = 0 ∧
      (∀ p ∈ (Icc u₁ u' ×ˢ Icc w c) ∩ D,
        sInf ((fun v => r (u', v)) '' Ico w c) ≤ r p) ∧
      sInf ((fun v => r (u', v)) '' Ico w c) = 0 ∧
      Tendsto (fun v => r (u', v)) (𝓝[<] c) (𝓝 0) := by
  classical
  intro u' hau' hu'b
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  have hr0 : ∀ p ∈ D, 0 ≤ r p := fun p hp => (hd.2.2.2.2.2.2.1 p hp).1
  have ha0 : 0 ≤ a := (huE.1.le).trans hua
  have hat : a < tS := hab.trans hbt
  have hca : sliceBeta rIn D a = c := hβ a ⟨le_rfl, hab.le⟩
  obtain ⟨hcT, hc2⟩ := slice_beta_bounds hd hb htS hline ha0 hat
  rw [hca] at hcT hc2
  -- slices
  have hmemtop : ∀ u, 0 ≤ u → u < uE → ((u, 2 * rIn) : ℝ × ℝ) ∈ D := by
    intro u h0 h1
    have : u ∈ {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} := by
      rw [huE.2.2]; exact ⟨h0, h1⟩
    exact this.2
  have hnottop : ∀ u, uE ≤ u → u < tS → ((u, 2 * rIn) : ℝ × ℝ) ∉ D := by
    intro u h1 h2 hmem
    have : u ∈ {u | u ∈ Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} := ⟨⟨huE.1.le.trans h1, h2⟩, hmem⟩
    rw [huE.2.2] at this
    exact absurd this.2 (not_lt.2 h1)
  have hanti := (spbSlice_partsABC hd hb htS hline).1.2.2
  have hDa : ∀ u, a ≤ u → u ≤ b → ∀ v, ((u, v) : ℝ × ℝ) ∈ D ↔ u ≤ v ∧ v < c := by
    intro u h1 h2 v
    have := slice_mem_iff_of_not_top hd hb htS hline (ha0.trans h1) (h2.trans_lt hbt)
      (hnottop u (hua.trans h1) (h2.trans_lt hbt)) (v := v)
    rwa [hβ u ⟨h1, h2⟩] at this
  have hDbefore : ∀ u, u₁ ≤ u → u < a → ∀ v, u ≤ v → v ≤ c → ((u, v) : ℝ × ℝ) ∈ D := by
    intro u hu1 hua' v huv hvc
    have hu0 : 0 ≤ u := hu₁.trans hu1
    rcases lt_or_ge u uE with hlt | hge
    · exact hd.2.2.2.1 _ (hmemtop u hu0 hlt) (u, v) ⟨hu0, huv, hvc.trans hc2⟩ le_rfl
        (hvc.trans hc2)
    · have hle : sliceBeta rIn D a ≤ sliceBeta rIn D u :=
        hanti ⟨hu0, hua'.trans hat⟩ ⟨ha0, hat⟩ hua'.le
      have hne := hmin u hge hua'
      rw [hca] at hle
      exact slice_mem_of_lt hd hb htS hline hu0 (hua'.trans hat) huv
        (lt_of_le_of_lt hvc (lt_of_le_of_ne hle (Ne.symm hne)))
  have hDrow : ∀ t, u₁ ≤ t → t ≤ b → ∀ v, w ≤ v → v < c → ((t, v) : ℝ × ℝ) ∈ D := by
    intro t h1 h2 v hwv hvc
    rcases lt_or_ge t a with hlt | hge
    · exact hDbefore t h1 hlt v (by linarith) hvc.le
    · exact (hDa t hge h2 v).2 ⟨by linarith, hvc⟩
  -- the rectangle
  set R : Set (ℝ × ℝ) := Icc u₁ u' ×ˢ Icc w c with hR
  have hRT : R ⊆ domainOfDependence rIn := by
    rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨hu₁.trans h1, by linarith, by linarith⟩
  have hRD : ∀ u v, ((u, v) : ℝ × ℝ) ∈ R → (((u, v) : ℝ × ℝ) ∈ D ↔ ¬ (a ≤ u ∧ v = c)) := by
    rintro u v ⟨⟨h1, h2⟩, h3, h4⟩
    rcases lt_or_ge u a with hlt | hge
    · exact ⟨fun _ h => by linarith [h.1], fun _ => hDbefore u h1 hlt v (by linarith) h4⟩
    · constructor
      · intro hmem h
        have := ((hDa u hge (h2.trans hu'b) v).1 hmem).2
        exact absurd h.2 this.ne
      · intro hn
        exact (hDa u hge (h2.trans hu'b) v).2 ⟨by linarith, lt_of_le_of_ne h4 fun h => hn ⟨hge, h⟩⟩
  have hL : {u₁} ×ˢ Icc w c ⊆ D := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu : u = u₁ := hu
    subst hu
    exact hDbefore u le_rfl hu₁a v (by linarith [hv.1]) hv.2
  have hB : Icc u₁ u' ×ˢ {w} ⊆ D := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hv : v = w := hv
    subst hv
    have : ((u, v) : ℝ × ℝ) ∈ R := ⟨hu, le_rfl, hwc.le⟩
    exact (hRD u v this).2 (fun h => by linarith [h.2])
  have hset : R ∩ D = R \ (Icc a u' ×ˢ {c}) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hp, hpD⟩
      refine ⟨hp, fun h => ?_⟩
      exact ((hRD u v hp).1 hpD) ⟨h.1.1, h.2⟩
    · rintro ⟨hp, hn⟩
      exact ⟨hp, (hRD u v hp).2 fun h => hn ⟨⟨h.1, hp.1.2⟩, h.2⟩⟩
  have hqaR : ((a, c) : ℝ × ℝ) ∈ R := ⟨⟨hu₁a.le, hau'.le⟩, hwc.le, le_rfl⟩
  have hqaD : ((a, c) : ℝ × ℝ) ∉ D := fun h => (hRD a c hqaR).1 h ⟨le_rfl, rfl⟩
  -- M(u')
  set M := sInf ((fun v => r (u', v)) '' Ico w c) with hM
  have hbdd : ∀ u, u₁ ≤ u → u ≤ b → BddBelow ((fun v => r (u, v)) '' Ico w c) := by
    intro u h1 h2
    refine ⟨0, ?_⟩
    rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    exact hr0 _ (hDrow u h1 h2 v hv1 hv2)
  have hM0 : 0 ≤ M := by
    apply Real.sInf_nonneg
    rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    exact hr0 _ (hDrow u' (hu₁a.le.trans hau'.le) hu'b v hv1 hv2)
  have hMr : ∀ u, u₁ ≤ u → u ≤ u' → ∀ v, w ≤ v → v < c → M ≤ r (u, v) := by
    intro u h1 h2 v hv1 hv2
    have hseg : ∀ t ∈ Icc u u', ((t, v) : ℝ × ℝ) ∈ D := fun t ht =>
      hDrow t (h1.trans ht.1) (ht.2.trans hu'b) v hv1 hv2
    have := r_antitoneOn_u hd hΛ hseg ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2
    exact (csInf_le (hbdd u' (hu₁a.le.trans hau'.le) hu'b) ⟨v, ⟨hv1, hv2⟩, rfl⟩).trans this
  have hrM : ∀ p ∈ R ∩ D, M ≤ r p := by
    rintro ⟨u, v⟩ ⟨hp, hpD⟩
    rcases lt_or_eq_of_le hp.2.2 with hlt | heq
    · exact hMr u hp.1.1 hp.1.2 v hp.2.1 hlt
    · rw [show v = c from heq] at hpD hp ⊢
      have hua' : u < a := lt_of_not_ge fun h => ((hRD u _ hp).1 hpD) ⟨h, rfl⟩
      have h1 : Tendsto (fun v : ℝ => ((u, v) : ℝ × ℝ)) (𝓝[<] c) (𝓝[D] ((u, c) : ℝ × ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuous_const.prodMk continuous_id).tendsto c).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hwc] with v hv
        exact hDbefore u hp.1.1 hua' v (by linarith [hv.1]) hv.2.le
      have h2 := (r_continuousOn hd _ hpD).tendsto.comp h1
      refine ge_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsLT hwc] with v hv
      exact hMr u hp.1.1 hp.1.2 v hv.1.le hv.2
  -- GT-23
  have hsup_le : sInf (r '' (R ∩ D)) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hall := (Gt214.gt23 hm hΛ hRT hL hB hpos).1
    exact hqaD (hall hqaR)
  have hne : (r '' (R ∩ D)).Nonempty :=
    ⟨r (u₁, w), mem_image_of_mem r
      ⟨⟨⟨le_rfl, (hu₁a.trans hau').le⟩, le_rfl, hwc.le⟩, hL ⟨rfl, le_rfl, hwc.le⟩⟩⟩
  have hge : 0 ≤ sInf (r '' (R ∩ D)) := by
    apply Real.sInf_nonneg
    rintro _ ⟨p, hp, rfl⟩
    exact hr0 p hp.2
  have hsInf : sInf (r '' (R ∩ D)) = 0 := le_antisymm hsup_le hge
  have hMs : M ≤ sInf (r '' (R ∩ D)) := by
    apply le_csInf hne
    rintro _ ⟨p, hp, rfl⟩
    exact hrM p hp
  have hMeq : M = 0 := le_antisymm (by linarith) hM0
  -- the limit
  have hu'1 : u₁ ≤ u' := (hu₁a.trans hau').le
  have hlim : Tendsto (fun v => r (u', v)) (𝓝[<] c) (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a' ha'
      filter_upwards [Ioo_mem_nhdsLT hwc] with v hv
      exact lt_of_lt_of_le ha' (hr0 _ (hDrow u' hu'1 hu'b v hv.1.le hv.2))
    · intro a' ha'
      have hne' : ((fun v => r (u', v)) '' Ico w c).Nonempty :=
        ⟨_, mem_image_of_mem _ (show w ∈ Ico w c from ⟨le_rfl, hwc⟩)⟩
      obtain ⟨_, ⟨v0, hv0, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne' (by rw [← hM, hMeq]; exact ha')
      filter_upwards [Ioo_mem_nhdsLT hv0.2] with v hv
      have hseg : ∀ t ∈ Icc v0 v, ((u', t) : ℝ × ℝ) ∈ D := fun t ht =>
        hDrow u' hu'1 hu'b t (hv0.1.trans ht.1) (lt_of_le_of_lt ht.2 hv.2)
      have hneg : ∀ t ∈ Icc v0 v, partialV D r (u', t) ≤ 0 := fun t ht =>
        (htrap _ (hseg t ht) ⟨⟨hu'1, hu'b⟩, hv0.1.trans ht.1, (ht.2.trans hv.2.le)⟩).le
      have := r_antitoneOn_v hd hseg hneg ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1.le
      exact lt_of_le_of_lt this hlt
  exact ⟨hRT, hL, hB, hset, ⟨hqaR, hqaD⟩, hsInf, hrM, hMeq, hlim⟩

end CriticalCollapse.Spb235
