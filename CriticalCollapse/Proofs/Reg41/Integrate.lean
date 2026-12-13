module

public import CriticalCollapse.Proofs.Reg41.Inputs

@[expose] public section

/-!
# B0-REG41, step R0: extension to `C₀⁻` by `V`-integration from inside `ℛ^II`

 (R0.1: "ℓ(u,V) = ℓ(u,V₁) + ∫_{V₁}^V ∂_Vℓ extends continuously, and
similarly φ"; "Integrations start at V₁ inside ℛ^II").  The general integration lemma
`reg41_extend_of_partialV` is also the integration step of R0.4, R0.5 and S2 (L.316-317,
L.350-353).  Region `ℛ^II = toUV n '' regionII n Λ uIn` (chart `(u,V)`), `C₀⁻ = coneC0minus uIn`.
-/

namespace CriticalCollapse
namespace B0

open Set Filter Topology Elem

section Integrate

variable {n : ℕ} {Λ uIn : ℝ}

/-- Points `(u,V)` with `u_in ≤ u < 0`, `V_𝒞(u) < V < 0` lie in `ℛ^II` (chart `(u,V)`). -/
theorem reg41_mem_R_of (hn : 1 ≤ n) (hΛ : Λ < 0) {u V : ℝ} (hu : uIn ≤ u) (hu0 : u < 0)
    (hV : b0VC n Λ u < V) (hV0 : V < 0) : ((u, V) : ℝ × ℝ) ∈ toUV n '' regionII n Λ uIn :=
  product_subset_regionII hn hΛ hu0 ⟨hV, hV0⟩ ⟨⟨hu, le_rfl⟩, ⟨le_rfl, hV0⟩⟩

/-- Points of `ℛ^II` (chart `(u,V)`) have `u_in ≤ u < 0` and `V < 0`. -/
theorem reg41_R_props {p : ℝ × ℝ} (hp : p ∈ toUV n '' regionII n Λ uIn) :
    uIn ≤ p.1 ∧ p.1 < 0 ∧ p.2 < 0 := by
  obtain ⟨q, ⟨h1, h2, _, h4⟩, rfl⟩ := hp
  exact ⟨h1, h2, b0Vchart_neg h4⟩

/-- The vertical slice `t ↦ g(u,t)` has derivative `∂_V g` (within `ℛ^II`) at interior points. -/
theorem reg41_slice_hasDerivAt (hn : 1 ≤ n) (hΛ : Λ < 0) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn)) {u s : ℝ} (hu : uIn ≤ u)
    (hu0 : u < 0) (hs : b0VC n Λ u < s) (hs0 : s < 0) :
    HasDerivAt (fun t => g (u, t)) (partialV (toUV n '' regionII n Λ uIn) g (u, s)) s := by
  have hmem := reg41_mem_R_of hn hΛ hu hu0 hs hs0
  have hF := (hg _ hmem).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun t : ℝ => ((u, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
      (Ioo (b0VC n Λ u) 0) s :=
    ((hasDerivAt_const s u).prodMk (hasDerivAt_id' s)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => ((u, t) : ℝ × ℝ)) (Ioo (b0VC n Λ u) 0)
      (toUV n '' regionII n Λ uIn) :=
    fun t ht => reg41_mem_R_of hn hΛ hu hu0 ht.1 ht.2
  exact (hF.comp_hasDerivWithinAt s hl hmaps).hasDerivAt (Ioo_mem_nhds hs hs0)

/-- A function continuous on `ℛ^II ∪ C₀⁻` is continuous on each vertical slice
`{u} × (V_𝒞(u), 0]`. -/
theorem reg41_slice_continuousOn (hn : 1 ≤ n) (hΛ : Λ < 0) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn)) {u : ℝ}
    (hu : uIn ≤ u) (hu0 : u < 0) :
    ContinuousOn (fun s => H (u, s)) (Ioc (b0VC n Λ u) 0) := by
  refine hH.comp (Continuous.continuousOn (by fun_prop)) fun s hs => ?_
  rcases lt_or_eq_of_le hs.2 with h | h
  · exact Or.inl (reg41_mem_R_of hn hΛ hu hu0 hs.1 h)
  · exact Or.inr ⟨hu, hu0, h⟩

/-- Fundamental theorem of calculus on a vertical slice of `ℛ^II`. -/
theorem reg41_ftc (hn : 1 ≤ n) (hΛ : Λ < 0) {g H : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn))
    (hH : ContinuousOn H (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hHg : EqOn H (partialV (toUV n '' regionII n Λ uIn) g) (toUV n '' regionII n Λ uIn))
    {u a b : ℝ} (hu : uIn ≤ u) (hu0 : u < 0) (ha : b0VC n Λ u < a) (ha0 : a < 0)
    (hb : b0VC n Λ u < b) (hb0 : b < 0) :
    ∫ s in a..b, H (u, s) = g (u, b) - g (u, a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (u, t))
  · intro x hx
    have hx' : b0VC n Λ u < x ∧ x < 0 := by
      rcases Set.mem_uIcc.1 hx with h | h
      · exact ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb0⟩
      · exact ⟨lt_of_lt_of_le hb h.1, lt_of_le_of_lt h.2 ha0⟩
    exact (reg41_slice_hasDerivAt hn hΛ hg hu hu0 hx'.1 hx'.2).congr_deriv
      (hHg (reg41_mem_R_of hn hΛ hu hu0 hx'.1 hx'.2)).symm
  · exact ((reg41_slice_continuousOn hn hΛ hH hu hu0).mono
      (Set.ordConnected_Ioc.uIcc_subset ⟨ha, ha0.le⟩ ⟨hb, hb0.le⟩)).intervalIntegrable

/-- R0 integration lemma: if `g` is
differentiable on `ℛ^II` and `∂_V g` (within `ℛ^II`) extends continuously to `ℛ^II ∪ C₀⁻`,
then `g` extends continuously to `ℛ^II ∪ C₀⁻`.  (On `C₀⁻` the extension is
`g(u,V₁) + ∫_{V₁}^0 ∂_V g`, for any `V₁ ∈ (V_𝒞(u), 0)`.) -/
theorem reg41_extend_of_partialV (hn : 1 ≤ n) (hΛ : Λ < 0) {g H : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn))
    (hH : ContinuousOn H (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hHg : EqOn H (partialV (toUV n '' regionII n Λ uIn) g) (toUV n '' regionII n Λ uIn)) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn G g (toUV n '' regionII n Λ uIn) := by
  classical
  have hgc := hg.continuousOn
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
        ((u, V) : ℝ × ℝ) ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn := by
      intro u hu V hV
      rcases lt_or_eq_of_le hV.2 with h | h
      · exact Or.inl (reg41_mem_R_of hn hΛ hu.1 (lt_of_le_of_lt hu.2 hu1)
          (lt_of_lt_of_le (hVCle u hu) hV.1) h)
      · exact Or.inr ⟨hu.1, lt_of_le_of_lt hu.2 hu1, h⟩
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
        have hftc := reg41_ftc hn hΛ hg hH hHg (a := V1) (b := b0VC n Λ x.1 / 2) hx1.1 hx1.2
          hVCx hV10 (by linarith) (by linarith)
        have hsl := reg41_slice_continuousOn hn hΛ hH hx1.1 hx1.2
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
        rw [hGx, reg41_ftc hn hΛ hg hH hHg (a := V1) (b := x.2) hx1.1 hx1.2 hVCx hV10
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

end Integrate

end B0
end CriticalCollapse
