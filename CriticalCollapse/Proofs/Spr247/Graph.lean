module

public import CriticalCollapse.Proofs.Sst246.Struct

@[expose] public section

namespace CriticalCollapse.Spr247
open Set Filter Topology Geom Sst246

/-- Auxiliary (no graph node of its own): under (H) the centre endpoint `b_Γ = {(t*,t*)}` has
`t* > 0`, because `(0,0) ∈ C ⊆ D ∩ Γ` is not in `closure (D ∩ Γ) \ (D ∩ Γ)` while `D ⊆ T` forces
`t* ≥ 0`. -/
theorem tStar_pos {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) : 0 < tS := by
  have hmem : ((tS, tS) : ℝ × ℝ) ∈ centerEndpoint D := by rw [hb]; exact mem_singleton _
  have hcl : closure (D ∩ centerLine) ⊆ domainOfDependence rIn :=
    closure_minimal (fun p hp => hd.2.1 hp.1) (isClosed_domainOfDependence rIn)
  have hT : ((tS, tS) : ℝ × ℝ) ∈ domainOfDependence rIn := hcl hmem.1
  have h0 : 0 ≤ tS := hT.1
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hmem.2
    have hr := hd.1
    have : ((0, 0) : ℝ × ℝ) ∈ D := hd.2.2.2.2.1 ⟨rfl, le_rfl, by linarith⟩
    rw [← h]
    exact ⟨this, rfl⟩

/-- Auxiliary: the inverse of a strictly decreasing `β` on `[uE,tS)` which maps it onto
`(b0, top]` is a bijection `(b0, top] → [uE,tS)`, continuous and strictly decreasing, with the
two inverse identities (used for SPB-GRAPH; "a continuous strictly decreasing map of an interval
is a homeomorphism onto its image"). -/
theorem inverse_of_strictAnti {β : ℝ → ℝ} {uE tS b0 top : ℝ}
    (hanti : StrictAntiOn β (Ico uE tS)) (hbij : BijOn β (Ico uE tS) (Ioc b0 top)) :
    ∃ f : ℝ → ℝ, BijOn f (Ioc b0 top) (Ico uE tS) ∧ ContinuousOn f (Ioc b0 top) ∧
      StrictAntiOn f (Ioc b0 top) ∧ (∀ u ∈ Ico uE tS, f (β u) = u) ∧
      (∀ v ∈ Ioc b0 top, β (f v) = v) := by
  classical
  set f := Function.invFunOn β (Ico uE tS) with hf
  have hinv : InvOn f β (Ico uE tS) (Ioc b0 top) := hbij.invOn_invFunOn
  have hmaps : MapsTo f (Ioc b0 top) (Ico uE tS) := hbij.surjOn.mapsTo_invFunOn
  have hL : ∀ u ∈ Ico uE tS, f (β u) = u := fun u hu => hinv.1 hu
  have hR : ∀ v ∈ Ioc b0 top, β (f v) = v := fun v hv => hinv.2 hv
  have hsanti : StrictAntiOn f (Ioc b0 top) := by
    intro v hv v' hv' hvv'
    by_contra hcon
    have hle : f v ≤ f v' := not_lt.1 hcon
    have := hanti.antitoneOn (hmaps hv) (hmaps hv') hle
    rw [hR v hv, hR v' hv'] at this
    exact absurd hvv' (not_lt.2 this)
  refine ⟨f, ⟨hmaps, hsanti.injOn, ?_⟩, ?_, hsanti, hL, hR⟩
  · intro u hu
    exact ⟨β u, hbij.mapsTo hu, hL u hu⟩
  · intro a ha
    have hfa := hmaps ha
    have hba : β (f a) = a := hR a ha
    refine tendsto_order.2 ⟨fun a' h' => ?_, fun a' h' => ?_⟩
    · by_cases h : a' < uE
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact lt_of_lt_of_le h (hmaps hv).1
      · have ha' : a' ∈ Ico uE tS := ⟨not_lt.1 h, lt_trans h' hfa.2⟩
        have hc : a < β a' := by
          have := hanti ha' hfa h'
          rwa [hba] at this
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hc),
          self_mem_nhdsWithin] with v hv hvs
        by_contra hcon
        have hle : f v ≤ a' := not_lt.1 hcon
        have := hanti.antitoneOn (hmaps hvs) ha' hle
        rw [hR v hvs] at this
        exact absurd hv (not_lt.2 this)
    · by_cases h : tS ≤ a'
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact lt_of_lt_of_le (hmaps hv).2 h
      · have ha' : a' ∈ Ico uE tS := ⟨le_trans hfa.1 h'.le, not_le.1 h⟩
        have hc : β a' < a := by
          have := hanti hfa ha' h'
          rwa [hba] at this
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hc),
          self_mem_nhdsWithin] with v hv hvs
        by_contra hcon
        have hle : a' ≤ f v := not_lt.1 hcon
        have := hanti.antitoneOn ha' (hmaps hvs) hle
        rw [hR v hvs] at this
        exact absurd hv (not_lt.2 this)

/-- Graph node SPB-GRAPH: standing `Λ < 0`,
(H) = `D` a maximal classical `C³` development with `b_Γ = {(t*,t*)}`, `t* < 2 r_in` (and `t* > 0`,
derived), and `u_e < t*` where `u_e` is the number of SPB-SLICE(b). With `β₀ = lim_{u ↑ t*} β(u)`:
`f := β⁻¹ : (β₀, 2 r_in] → [u_e, t*)` is well defined (a bijection, with `β∘f = id`, `f∘β = id`),
continuous, strictly decreasing, `G = {(f(v), v) : β₀ < v ≤ 2 r_in}`; when `β₀ = t*`
(`𝓑₀ = ∅`), `f : (t*, 2 r_in] → [u_e, t*)` is a bijection and `f(v) → t*` as `v ↓ t*`. -/
theorem spbGraph {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE)
    (hlt : uE < tS) :
    ∃ β₀ : ℝ, Filter.Tendsto (sliceBeta rIn D) (nhdsWithin tS (Set.Iio tS)) (nhds β₀) ∧
      ∃ f : ℝ → ℝ,
        BijOn f (Ioc β₀ (2 * rIn)) (Ico uE tS) ∧
        ContinuousOn f (Ioc β₀ (2 * rIn)) ∧
        StrictAntiOn f (Ioc β₀ (2 * rIn)) ∧
        (∀ u ∈ Ico uE tS, f (sliceBeta rIn D u) = u) ∧
        (∀ v ∈ Ioc β₀ (2 * rIn), sliceBeta rIn D (f v) = v) ∧
        {q : ℝ × ℝ | uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1} =
          (fun v => ((f v, v) : ℝ × ℝ)) '' Ioc β₀ (2 * rIn) ∧
        (β₀ = tS →
          BijOn f (Ioc tS (2 * rIn)) (Ico uE tS) ∧
          Tendsto f (nhdsWithin tS (Ioi tS)) (nhds tS)) := by
  classical
  have h0 : 0 < tS := tStar_pos hm.1 hb
  obtain ⟨⟨-, ⟨uE0, -, huniq⟩, -, -, -⟩, uE1, hspec1, hcont, hanti, htop, -,
    ⟨β₀, hlim, -⟩, -⟩ := spbStruct hm hΛ hb h0 htS
  have e1 : uE = uE0 := huniq uE huE
  have e2 : uE1 = uE0 := huniq uE1 ⟨hspec1.1, hspec1.2.1, hspec1.2.2⟩
  have e3 : uE1 = uE := e2.trans e1.symm
  subst e3
  set β := sliceBeta rIn D with hβ
  have hβuE : β uE1 = 2 * rIn := htop uE1 huE.1.le le_rfl hlt
  have hcontI : ContinuousOn β (Ico uE1 tS) :=
    hcont.mono (Ico_subset_Ico huE.1.le le_rfl)
  have hgt : ∀ u ∈ Ico uE1 tS, β₀ < β u := by
    intro u hu
    have hu' : (u + tS) / 2 ∈ Ico uE1 tS :=
      ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
    have hlt' : β ((u + tS) / 2) < β u := hanti hu hu' (by linarith [hu.2])
    have hge : β₀ ≤ β ((u + tS) / 2) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (show (u + tS) / 2 < tS by linarith [hu.2])] with w hw
      exact (hanti hu' ⟨by linarith [hu.1, hw.1, hu.2], hw.2⟩ hw.1).le
    linarith
  have hle : ∀ u ∈ Ico uE1 tS, β u ≤ 2 * rIn := by
    intro u hu
    rw [← hβuE]
    exact hanti.antitoneOn (left_mem_Ico.2 hlt) hu hu.1
  have hmaps : MapsTo β (Ico uE1 tS) (Ioc β₀ (2 * rIn)) := fun u hu => ⟨hgt u hu, hle u hu⟩
  have hsurj : SurjOn β (Ico uE1 tS) (Ioc β₀ (2 * rIn)) := by
    intro v hv
    have hev : ∀ᶠ w in nhdsWithin tS (Iio tS), β w < v :=
      hlim.eventually (eventually_lt_nhds hv.1)
    obtain ⟨w, hw1, hw2⟩ := (hev.and (Ioo_mem_nhdsLT (show uE1 < tS from hlt))).exists
    have hwI : Icc uE1 w ⊆ Ico uE1 tS := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hw2.2⟩
    have hivt := intermediate_value_Icc' hw2.1.le (hcontI.mono hwI)
    obtain ⟨u, hu, hu'⟩ := hivt (⟨hw1.le, by rw [hβuE]; exact hv.2⟩ : v ∈ Icc (β w) (β uE1))
    exact ⟨u, hwI hu, hu'⟩
  have hbij : BijOn β (Ico uE1 tS) (Ioc β₀ (2 * rIn)) := ⟨hmaps, hanti.injOn, hsurj⟩
  obtain ⟨f, hfb, hfc, hfa, hfL, hfR⟩ := inverse_of_strictAnti hanti hbij
  refine ⟨β₀, hlim, f, hfb, hfc, hfa, hfL, hfR, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hq : q.1 ∈ Ico uE1 tS := ⟨h1, h2⟩
      refine ⟨q.2, by rw [h3]; exact hmaps hq, ?_⟩
      ext
      · show f q.2 = q.1
        rw [h3]; exact hfL _ hq
      · rfl
    · rintro ⟨v, hv, rfl⟩
      have hq := hfb.mapsTo hv
      exact ⟨hq.1, hq.2, (hfR v hv).symm⟩
  · intro hβ0
    subst hβ0
    refine ⟨hfb, ?_⟩
    refine tendsto_order.2 ⟨fun a' h' => ?_, fun a' h' => ?_⟩
    · have hIoo : Ioo β₀ (2 * rIn) ∈ nhdsWithin β₀ (Ioi β₀) := Ioo_mem_nhdsGT htS
      by_cases h : a' < uE1
      · filter_upwards [hIoo] with v hv
        exact lt_of_lt_of_le h (hfb.mapsTo ⟨hv.1, hv.2.le⟩).1
      · have ha' : a' ∈ Ico uE1 β₀ := ⟨not_lt.1 h, h'⟩
        have hc : β₀ < β a' := hgt a' ha'
        filter_upwards [Ioo_mem_nhdsGT hc] with v hv
        have hvI : v ∈ Ioc β₀ (2 * rIn) := ⟨hv.1, hv.2.le.trans (hle a' ha')⟩
        by_contra hcon
        have hle' : f v ≤ a' := not_lt.1 hcon
        have := hanti.antitoneOn (hfb.mapsTo hvI) ha' hle'
        rw [hfR v hvI] at this
        exact absurd hv.2 (not_lt.2 this)
    · filter_upwards [Ioo_mem_nhdsGT htS] with v hv
      exact lt_trans (hfb.mapsTo ⟨hv.1, hv.2.le⟩).2 h'

end CriticalCollapse.Spr247
