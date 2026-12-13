module

public import CriticalCollapse.Proofs.Reg41b.Geometry

@[expose] public section

namespace CriticalCollapse.B0

open Set Filter Topology Elem

/-- Region II with its curved edge removed and its cone edge included
: transport uses only V strictly above the curve. -/
noncomputable def reg41Strip (n : ℕ) (Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VC n Λ p.1 < p.2 ∧ p.2 ≤ 0}

/-- Graph node B0-REG41#R0-order01: continuity on a
vertical slice only requires continuity above the curved edge. -/
theorem reg41_strip_slice_continuousOn {n : ℕ} {Λ uIn : ℝ} {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (reg41Strip n Λ uIn)) {u : ℝ} (hu : uIn ≤ u) (hu0 : u < 0) :
    ContinuousOn (fun s => H (u, s)) (Ioc (b0VC n Λ u) 0) :=
  hH.comp (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨hu, hu0, hs⟩

/-- Graph node B0-REG41#R0-order01: slice FTC with the
transport equation assumed only strictly above the curved edge. -/
theorem reg41_ftc_slice {n : ℕ} (_hn : 1 ≤ n) {Λ uIn : ℝ} (_hΛ : Λ < 0)
    {g H : ℝ × ℝ → ℝ}
    (hder : ∀ u, uIn ≤ u → u < 0 → ∀ s, b0VC n Λ u < s → s < 0 →
      HasDerivAt (fun t => g (u, t)) (H (u, s)) s)
    (hH : ContinuousOn H (reg41Strip n Λ uIn))
    {u a b : ℝ} (hu : uIn ≤ u) (hu0 : u < 0) (ha : b0VC n Λ u < a) (ha0 : a < 0)
    (hb : b0VC n Λ u < b) (hb0 : b < 0) :
    ∫ s in a..b, H (u, s) = g (u, b) - g (u, a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (u, t))
  · intro x hx
    have hx' : b0VC n Λ u < x ∧ x < 0 := by
      rcases Set.mem_uIcc.1 hx with h | h
      · exact ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb0⟩
      · exact ⟨lt_of_lt_of_le hb h.1, lt_of_le_of_lt h.2 ha0⟩
    exact hder u hu hu0 x hx'.1 hx'.2
  · exact ((reg41_strip_slice_continuousOn hH hu hu0).mono
      (Set.ordConnected_Ioc.uIcc_subset ⟨ha, ha0.le⟩ ⟨hb, hb0.le⟩)).intervalIntegrable

/-- Graph node B0-REG41#R0-order01 and S2:
continuous slice transport above the curve gives a continuous extension to the cone.
No regularity of the transport coefficient at the curved edge is required. -/
theorem reg41_extend_of_slice {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {g H : ℝ × ℝ → ℝ}
    (hgc : ContinuousOn g (toUV n '' regionII n Λ uIn))
    (hder : ∀ u, uIn ≤ u → u < 0 → ∀ s, b0VC n Λ u < s → s < 0 →
      HasDerivAt (fun t => g (u, t)) (H (u, s)) s)
    (hH : ContinuousOn H (reg41Strip n Λ uIn)) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn G g (toUV n '' regionII n Λ uIn) := by
  classical
  let G : ℝ × ℝ → ℝ := fun p => if p.2 = 0 then
      g (p.1, b0VC n Λ p.1 / 2) + ∫ s in (b0VC n Λ p.1 / 2)..0, H (p.1, s) else g p
  refine ⟨G, ?_, ?_⟩
  swap
  · intro p hp
    have := (reg41_R_props hp).2.2
    simp [G, this.ne]
  intro p hp
  by_cases hp2 : p.2 = 0
  · have hpC : uIn ≤ p.1 ∧ p.1 < 0 := by
      rcases hp with hp | hp
      · exact absurd hp2 (reg41_R_props hp).2.2.ne
      · exact ⟨hp.1, hp.2.1⟩
    have hu01 : p.1 < p.1 / 2 := by linarith [hpC.2]
    have hu1 : p.1 / 2 < 0 := by linarith [hpC.2]
    have hVC1 : b0VC n Λ (p.1 / 2) < 0 := b0Vchart_neg (b0vC_neg n hΛ hu1)
    have hV1a : b0VC n Λ (p.1 / 2) < b0VC n Λ (p.1 / 2) / 2 := by linarith
    have hV10 : b0VC n Λ (p.1 / 2) / 2 < 0 := by linarith
    have huu : uIn ≤ p.1 / 2 := by linarith [hpC.1]
    obtain ⟨u1, hu1_def⟩ : ∃ u1, u1 = p.1 / 2 := ⟨_, rfl⟩
    obtain ⟨V1, hV1_def⟩ : ∃ V1, V1 = b0VC n Λ (p.1 / 2) / 2 := ⟨_, rfl⟩
    rw [← hu1_def] at hu01 hu1 hVC1 hV1a hV10 huu
    rw [← hu1_def] at hV1_def
    rw [← hV1_def] at hV1a hV10
    have hVCle : ∀ u ∈ Icc uIn u1, b0VC n Λ u < V1 := fun u hu =>
      lt_of_le_of_lt ((b0VC_strictMonoOn hn hΛ).monotoneOn
        (show u ∈ Iio 0 from lt_of_le_of_lt hu.2 hu1) (show u1 ∈ Iio 0 from hu1) hu.2) hV1a
    have hK : ∀ u ∈ Icc uIn u1, ∀ V ∈ Icc V1 0,
        ((u, V) : ℝ × ℝ) ∈ reg41Strip n Λ uIn := by
      intro u hu V hV
      exact ⟨hu.1, lt_of_le_of_lt hu.2 hu1,
        lt_of_lt_of_le (hVCle u hu) hV.1, hV.2⟩
    -- clamped (globally continuous) versions of the data on the compact rectangle
    have hcu : Continuous fun x : ℝ => (projIcc uIn u1 huu x : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    have hcV : Continuous fun x : ℝ => (projIcc V1 0 hV10.le x : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    have hHt : Continuous fun q : (ℝ × ℝ) × ℝ =>
        H ((projIcc uIn u1 huu q.1.1 : ℝ), (projIcc V1 0 hV10.le q.2 : ℝ)) := by
      refine hH.comp_continuous ((hcu.comp (continuous_fst.comp continuous_fst)).prodMk
        (hcV.comp continuous_snd)) fun q => ?_
      exact hK _ (projIcc uIn u1 huu q.1.1).2 _ (projIcc V1 0 hV10.le q.2).2
    have hg1 : Continuous fun x : ℝ => g ((projIcc uIn u1 huu x : ℝ), V1) := by
      refine hgc.comp_continuous (hcu.prodMk continuous_const) fun x => ?_
      have hm := (projIcc uIn u1 huu x).2
      exact reg41_mem_R_of hn hΛ hm.1 (lt_of_le_of_lt hm.2 hu1) (hVCle _ hm) hV10
    have hint : Continuous fun x : ℝ × ℝ =>
        ∫ s in V1..x.2, H ((projIcc uIn u1 huu x.1 : ℝ), (projIcc V1 0 hV10.le s : ℝ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (x : ℝ × ℝ) (s : ℝ) =>
          H ((projIcc uIn u1 huu x.1 : ℝ), (projIcc V1 0 hV10.le s : ℝ))) hHt continuous_snd
    have hΦ := (hg1.comp continuous_fst).add hint
    have hev : ∀ᶠ x in 𝓝[toUV n '' regionII n Λ uIn ∪ coneC0minus uIn] p,
        G x = g ((projIcc uIn u1 huu x.1 : ℝ), V1) +
          ∫ s in V1..x.2, H ((projIcc uIn u1 huu x.1 : ℝ), (projIcc V1 0 hV10.le s : ℝ)) := by
      have hopen : {x : ℝ × ℝ | x.1 < u1 ∧ V1 < x.2} ∈ 𝓝 p := by
        apply IsOpen.mem_nhds
        · exact (isOpen_lt continuous_fst continuous_const).inter
            (isOpen_lt continuous_const continuous_snd)
        · exact ⟨hu01, by rw [hp2]; exact hV10⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with x hx hxo
      have hx1 : uIn ≤ x.1 ∧ x.1 < 0 := by
        rcases hx with hx | hx
        · exact ⟨(reg41_R_props hx).1, (reg41_R_props hx).2.1⟩
        · exact ⟨hx.1, hx.2.1⟩
      have hx20 : x.2 ≤ 0 := by
        rcases hx with hx | hx
        · exact (reg41_R_props hx).2.2.le
        · exact hx.2.2.le
      have hxu : x.1 ∈ Icc uIn u1 := ⟨hx1.1, hxo.1.le⟩
      have hcux : (projIcc uIn u1 huu x.1 : ℝ) = x.1 := by rw [projIcc_of_mem huu hxu]
      have hVCx : b0VC n Λ x.1 < V1 := hVCle _ hxu
      have hb0 : b0VC n Λ x.1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hx1.2)
      have hcongr : ∫ s in V1..x.2, H ((projIcc uIn u1 huu x.1 : ℝ), (projIcc V1 0 hV10.le s : ℝ))
          = ∫ s in V1..x.2, H (x.1, s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc V1 0 := by
          rcases Set.mem_uIcc.1 hs with h | h
          · exact ⟨h.1, h.2.trans hx20⟩
          · exact absurd (lt_of_lt_of_le hxo.2 h.1) (not_lt.2 h.2)
        simp only [hcux, projIcc_of_mem hV10.le hs']
      rw [hcongr, hcux]
      by_cases h0 : x.2 = 0
      · have hGx : G x = g (x.1, b0VC n Λ x.1 / 2) +
            ∫ s in (b0VC n Λ x.1 / 2)..0, H (x.1, s) := by simp [G, h0]
        rw [hGx, h0]
        have hftc := reg41_ftc_slice hn hΛ hder hH (a := V1) (b := b0VC n Λ x.1 / 2) hx1.1 hx1.2
          hVCx hV10 (by linarith) (by linarith)
        have hsl := reg41_strip_slice_continuousOn hH hx1.1 hx1.2
        have hI1 : IntervalIntegrable (fun s => H (x.1, s)) MeasureTheory.volume V1
            (b0VC n Λ x.1 / 2) :=
          (hsl.mono (Set.ordConnected_Ioc.uIcc_subset ⟨hVCx, hV10.le⟩
            ⟨by linarith, by linarith⟩)).intervalIntegrable
        have hI2 : IntervalIntegrable (fun s => H (x.1, s)) MeasureTheory.volume
            (b0VC n Λ x.1 / 2) 0 :=
          (hsl.mono (Set.ordConnected_Ioc.uIcc_subset ⟨by linarith, by linarith⟩
            ⟨hb0, le_rfl⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hftc]
        ring
      · have hGx : G x = g x := by simp [G, h0]
        have hlt : x.2 < 0 := lt_of_le_of_ne hx20 h0
        rw [hGx, reg41_ftc_slice hn hΛ hder hH (a := V1) (b := x.2) hx1.1 hx1.2 hVCx hV10
          (lt_trans hVCx hxo.2) hlt]
        ring
    exact (hΦ.continuousWithinAt).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)
  · have hpR : p ∈ toUV n '' regionII n Λ uIn := by
      rcases hp with hp | hp
      · exact hp
      · exact absurd hp.2.2 hp2
    have hev : G =ᶠ[𝓝 p] g := by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp2] with x hx
      simp [G, hx]
    have hnc : p ∉ closure (coneC0minus uIn) := by
      intro hcl
      have hsub : closure (coneC0minus uIn) ⊆ {q : ℝ × ℝ | q.2 = 0} :=
        closure_minimal (fun q hq => hq.2.2) (isClosed_eq continuous_snd continuous_const)
      exact hp2 (hsub hcl)
    have hgw : ContinuousWithinAt g (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) p :=
      continuousWithinAt_union.2 ⟨hgc p hpR, continuousWithinAt_of_notMem_closure hnc⟩
    exact hgw.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

/-- Graph node B0-REG41#R0-order01 and S2:
a continuous formula on the strip can supply the cone values of an already continuous field
on Region II. This permits division by a radius known positive only above the curve. -/
theorem reg41_extend_of_strip {n : ℕ} (_hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {g F : ℝ × ℝ → ℝ} (hg : ContinuousOn g (toUV n '' regionII n Λ uIn))
    (hF : ContinuousOn F (reg41Strip n Λ uIn))
    (heq : ∀ p ∈ toUV n '' regionII n Λ uIn, b0VC n Λ p.1 < p.2 → F p = g p) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn G g (toUV n '' regionII n Λ uIn) := by
  classical
  let G := fun p : ℝ × ℝ => if p.2 = 0 then F p else g p
  refine ⟨G, ?_, fun p hp => by simp [G, (reg41_R_props hp).2.2.ne]⟩
  intro p hp
  by_cases hp0 : p.2 = 0
  · have hpC : p ∈ coneC0minus uIn := by
      rcases hp with hp | hp
      · exact False.elim ((reg41_R_props hp).2.2.ne hp0)
      · exact hp
    have hpVC : b0VC n Λ p.1 < p.2 := by
      rw [hp0]
      exact b0Vchart_neg (b0vC_neg n hΛ hpC.2.1)
    have hnear : ∀ᶠ q in 𝓝[toUV n '' regionII n Λ uIn ∪ coneC0minus uIn] p,
        q ∈ reg41Strip n Λ uIn ∧ G q = F q := by
      have ho := (isOpen_lt ((b0VC_continuous n Λ).comp continuous_fst) continuous_snd).mem_nhds hpVC
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ho] with q hq hqVC
      have hqS : q ∈ reg41Strip n Λ uIn := by
        rcases hq with hq | hq
        · have hqp := reg41_R_props hq
          exact ⟨hqp.1, hqp.2.1, hqVC, hqp.2.2.le⟩
        · exact ⟨hq.1, hq.2.1, hqVC, hq.2.2.le⟩
      refine ⟨hqS, ?_⟩
      by_cases hq0 : q.2 = 0
      · simp [G, hq0]
      · have hqR : q ∈ toUV n '' regionII n Λ uIn := by
          rcases hq with hq | hq
          · exact hq
          · exact False.elim (hq0 hq.2.2)
        simp [G, hq0, heq q hqR hqVC]
    have hc : ContinuousWithinAt F (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) p :=
      (hF p ⟨hpC.1, hpC.2.1, hpVC, hp0.le⟩).mono_of_mem_nhdsWithin
        (hnear.mono fun _ hq => hq.1)
    exact hc.congr_of_eventuallyEq (hnear.mono fun _ hq => hq.2) (by simp [G, hp0])
  · have hpR : p ∈ toUV n '' regionII n Λ uIn := by
      rcases hp with hp | hp
      · exact hp
      · exact False.elim (hp0 hp.2.2)
    have hnc : p ∉ closure (coneC0minus uIn) := by
      intro hcl
      exact hp0 (closure_minimal (fun q hq => hq.2.2)
        (isClosed_eq continuous_snd continuous_const) hcl)
    have hc : ContinuousWithinAt g (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) p :=
      continuousWithinAt_union.2 ⟨hg p hpR, continuousWithinAt_of_notMem_closure hnc⟩
    have hev : G =ᶠ[𝓝 p] g := by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp0] with q hq
      simp [G, hq]
    exact hc.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

/-- Graph node B0-REG41#R0-order01, R0.4:
the rectangle lower bound persists at the cone, so every continuous radius extension is
positive on the strip (including the cone). -/
theorem reg41_radiusExtension_pos_strip {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ r' : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ)
    (hrc : ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hre : EqOn r' r (toUV n '' regionII n Λ uIn)) :
    ∀ p ∈ reg41Strip n Λ uIn, 0 < r' p := by
  intro p hp
  rcases lt_or_eq_of_le hp.2.2.2 with hp0 | hp0
  · obtain ⟨c, hc, hcr⟩ := h.radiusLowerBoundOnRectangles p.1 hp.2.1 p.2 ⟨hp.2.2.1, hp0⟩
    rw [hre ((reg41_region_iff hn hΛ).2 ⟨hp.1, hp.2.1, hp.2.2.1.le, hp0⟩)]
    exact hc.trans_le (hcr p ⟨⟨hp.1, le_rfl⟩, le_rfl, hp0⟩)
  · have hVC0 : b0VC n Λ p.1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hp.2.1)
    let V1 := b0VC n Λ p.1 / 2
    have hV1 : b0VC n Λ p.1 < V1 := by dsimp [V1]; linarith
    have hV10 : V1 < 0 := by dsimp [V1]; linarith
    obtain ⟨c, hc, hcr⟩ := h.radiusLowerBoundOnRectangles p.1 hp.2.1 V1 ⟨hV1, hV10⟩
    have hsl := reg41_slice_continuousOn hn hΛ hrc hp.1 hp.2.1
    have hbound : ∀ s ∈ Ico V1 0, c ≤ r' (p.1, s) := by
      intro s hs
      rw [hre (reg41_mem_R_of hn hΛ hp.1 hp.2.1 (hV1.trans_le hs.1) hs.2)]
      exact hcr _ ⟨⟨hp.1, le_rfl⟩, hs⟩
    have hcl : closure (Ico V1 0) = Icc V1 0 := closure_Ico hV10.ne
    have hcont : ContinuousOn (fun s => r' (p.1, s)) (closure (Ico V1 0)) := by
      rw [hcl]
      exact hsl.mono fun s hs => ⟨hV1.trans_le hs.1, hs.2⟩
    have hle := le_on_closure hbound continuousOn_const hcont
      (show (0 : ℝ) ∈ closure (Ico V1 0) by rw [hcl]; exact ⟨hV10.le, le_rfl⟩)
    have he : (p.1, (0 : ℝ)) = p := Prod.ext rfl hp0.symm
    rw [he] at hle
    exact hc.trans_le hle

end CriticalCollapse.B0
