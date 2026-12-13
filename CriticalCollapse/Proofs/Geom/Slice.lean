module

public import CriticalCollapse.Proofs.Geom.FirstSingular
public import CriticalCollapse.Model.CentralSingularBoundary
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace CriticalCollapse
namespace Geom

open Metric

open scoped Classical in
/--: the slice function `β(u)`: `β(u) := 2 r_in` if
`D_u = [u, 2 r_in]` (i.e. `(u, 2 r_in) ∈ D`), and otherwise `β(u) := sup D_u`, where
`D_u := {v : (u, v) ∈ D}` (so that `D_u = [u, β(u))`). -/
noncomputable def sliceBeta (rIn : ℝ) (D : Set (ℝ × ℝ)) (u : ℝ) : ℝ :=
  if ((u, 2 * rIn) : ℝ × ℝ) ∈ D then 2 * rIn else sSup {v | ((u, v) : ℝ × ℝ) ∈ D}

/-- Relative openness of a development in `T`, metric form. -/
theorem dev_relOpen {D U : Set (ℝ × ℝ)} {rIn : ℝ} (hU : IsOpen U)
    (hDU : D = U ∩ domainOfDependence rIn) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ ε > 0, ∀ q ∈ domainOfDependence rIn, dist q p < ε → q ∈ D := by
  rw [hDU] at hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp.1
  exact ⟨ε, hε, fun q hq hd => hDU ▸ ⟨hball (Metric.mem_ball.mpr hd), hq⟩⟩

theorem dist_shift_v (u v ε : ℝ) (hε : 0 ≤ ε) :
    dist ((u, v + ε) : ℝ × ℝ) (u, v) = ε := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    show v + ε - v = ε by ring, abs_of_nonneg hε, max_eq_right hε]

theorem dist_shift_u (u v ε : ℝ) (hε : 0 ≤ ε) :
    dist ((u + ε, v) : ℝ × ℝ) (u, v) = ε := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    show u + ε - u = ε by ring, abs_of_nonneg hε, max_eq_left hε]

/-- Graph node SPB-SLICE, parts (a)-(c): let `D` be a
development with `b_Γ = {(t*, t*)}`, `t* < 2 r_in`, and `[0, t*) × {t*} ⊆ D`. Then
(a) `D ⊆ {u < t*}`; for `u ∈ [0, t*)` the slice `D_u` is `[u, 2 r_in]` (and then
`β(u) = 2 r_in`) or `[u, β(u))` with `t* < β(u) ≤ 2 r_in`; `β` is non-increasing on `[0, t*)`;
(b) `U := {u ∈ [0, t*) : (u, 2 r_in) ∈ D} = [0, u_e)` for a unique `u_e ∈ (0, t*]`;
(c) `β` is right-continuous on `[0, t*)`. -/
theorem spbSlice_partsABC {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) :
    (D ⊆ {q | q.1 < tS} ∧
      (∀ u, 0 ≤ u → u < tS →
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Icc u (2 * rIn) ∧ sliceBeta rIn D u = 2 * rIn) ∨
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Ico u (sliceBeta rIn D u) ∧
          tS < sliceBeta rIn D u ∧ sliceBeta rIn D u ≤ 2 * rIn)) ∧
      AntitoneOn (sliceBeta rIn D) (Set.Ico 0 tS)) ∧
    (∃! uE : ℝ, 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE) ∧
    (∀ u₀, 0 ≤ u₀ → u₀ < tS → ContinuousWithinAt (sliceBeta rIn D) (Set.Ici u₀) u₀) := by
  obtain ⟨hrIn, hDT, ⟨U, hU, hDU⟩, hpast, hC, -⟩ := hD
  -- facts about b_Γ
  have hbmem : ((tS, tS) : ℝ × ℝ) ∈ centerEndpoint D := hb ▸ rfl
  have hbT : ((tS, tS) : ℝ × ℝ) ∈ domainOfDependence rIn := by
    have : closure (D ∩ centerLine) ⊆ domainOfDependence rIn :=
      closure_minimal (fun x hx => hDT hx.1) (isClosed_domainOfDependence rIn)
    exact this hbmem.1
  have hbD : ((tS, tS) : ℝ × ℝ) ∉ D := fun h => hbmem.2 ⟨h, rfl⟩
  have htS0 : 0 ≤ tS := hbT.1
  -- (a) first claim
  have hA1 : D ⊆ {q | q.1 < tS} := by
    intro q hq
    by_contra h
    simp only [Set.mem_ofPred_eq, not_lt] at h
    exact hbD (hpast q hq _ hbT h (le_trans h (hDT hq).2.1))
  -- slice facts
  have hdown : ∀ u v v', ((u, v) : ℝ × ℝ) ∈ D → u ≤ v' → v' ≤ v → ((u, v') : ℝ × ℝ) ∈ D :=
    fun u v v' h h1 h2 => hpast _ h _ ⟨(hDT h).1, h1, by linarith [(hDT h).2.2]⟩ le_rfl h2
  have hsliceT : ∀ u v, ((u, v) : ℝ × ℝ) ∈ D → u ≤ v ∧ v ≤ 2 * rIn :=
    fun u v h => ⟨(hDT h).2.1, (hDT h).2.2⟩
  have hbdd : ∀ u, BddAbove {v | ((u, v) : ℝ × ℝ) ∈ D} :=
    fun u => ⟨2 * rIn, fun v hv => (hsliceT u v hv).2⟩
  have hle_beta : ∀ u v, ((u, v) : ℝ × ℝ) ∈ D → v ≤ sliceBeta rIn D u := by
    intro u v hv
    unfold sliceBeta
    split_ifs with h
    · exact (hsliceT u v hv).2
    · exact le_csSup (hbdd u) hv
  have hbeta_le : ∀ u, 0 ≤ u → u < tS → sliceBeta rIn D u ≤ 2 * rIn := by
    intro u hu0 hut
    unfold sliceBeta
    split_ifs with h
    · exact le_rfl
    · exact csSup_le ⟨tS, hline u hu0 hut⟩ (fun v hv => (hsliceT u v hv).2)
  have hslice : ∀ u, 0 ≤ u → u < tS →
      ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Icc u (2 * rIn) ∧ sliceBeta rIn D u = 2 * rIn) ∨
      ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Ico u (sliceBeta rIn D u) ∧
        tS < sliceBeta rIn D u ∧ sliceBeta rIn D u ≤ 2 * rIn) := by
    intro u hu0 hut
    by_cases h2 : ((u, 2 * rIn) : ℝ × ℝ) ∈ D
    · left
      refine ⟨?_, by unfold sliceBeta; rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]⟩
      ext v
      exact ⟨fun hv => hsliceT u v hv, fun hv => hdown u _ v h2 hv.1 hv.2⟩
    · right
      have hβ : sliceBeta rIn D u = sSup {v | ((u, v) : ℝ × ℝ) ∈ D} := by
        unfold sliceBeta; rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hne : ({v | ((u, v) : ℝ × ℝ) ∈ D}).Nonempty := ⟨tS, hline u hu0 hut⟩
      -- β ∉ D_u by relative openness
      have hnot : ((u, sliceBeta rIn D u) : ℝ × ℝ) ∉ D := by
        intro hin
        have hlt : sliceBeta rIn D u < 2 * rIn :=
          lt_of_le_of_ne (hsliceT u _ hin).2 (fun h => h2 (h ▸ hin))
        obtain ⟨ε, hε, hball⟩ := dev_relOpen hU hDU hin
        set η := min (ε / 2) (2 * rIn - sliceBeta rIn D u) with hη
        have hη0 : 0 < η := lt_min (by linarith) (by linarith)
        have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hη2 : η ≤ 2 * rIn - sliceBeta rIn D u := min_le_right _ _
        have hin' : ((u, sliceBeta rIn D u + η) : ℝ × ℝ) ∈ D := by
          refine hball _ ⟨hu0, ?_, ?_⟩ ?_
          · show u ≤ sliceBeta rIn D u + η
            linarith [(hsliceT u _ hin).1]
          · show sliceBeta rIn D u + η ≤ 2 * rIn
            linarith
          · rw [dist_shift_v _ _ _ hη0.le]; exact hηε
        have := hle_beta u _ hin'
        linarith
      have htSlt : tS < sliceBeta rIn D u := by
        rcases lt_or_eq_of_le (hle_beta u tS (hline u hu0 hut)) with h | h
        · exact h
        · exact absurd (h ▸ hline u hu0 hut) hnot
      refine ⟨?_, htSlt, hbeta_le u hu0 hut⟩
      ext v
      constructor
      · intro hv
        exact ⟨(hsliceT u v hv).1, lt_of_le_of_ne (hle_beta u v hv)
          (fun h => hnot (h ▸ hv))⟩
      · rintro ⟨h1, h2'⟩
        rw [hβ] at h2'
        obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hne h2'
        exact hdown u w v hw h1 hvw.le
  -- monotonicity
  have hanti : AntitoneOn (sliceBeta rIn D) (Set.Ico 0 tS) := by
    intro u hu u' hu' huu'
    by_cases h2 : ((u, 2 * rIn) : ℝ × ℝ) ∈ D
    · unfold sliceBeta at *
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact hbeta_le u' hu'.1 hu'.2
    · have h2' : ((u', 2 * rIn) : ℝ × ℝ) ∉ D := fun h =>
        h2 (hpast _ h _ ⟨hu.1, by linarith [hu.2], le_rfl⟩ huu' le_rfl)
      show sliceBeta rIn D u' ≤ sliceBeta rIn D u
      unfold sliceBeta
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2')]
      refine csSup_le_csSup (hbdd u) ⟨tS, hline u' hu'.1 hu'.2⟩ (fun v hv => ?_)
      exact hpast _ hv _ ⟨hu.1, by linarith [(hsliceT u' v hv).1], (hsliceT u' v hv).2⟩
        huu' le_rfl
  refine ⟨⟨hA1, hslice, hanti⟩, ?_, ?_⟩
  · -- (b)
    set Us := {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} with hUs
    have h0 : (0 : ℝ) ∈ Us := by
      refine ⟨⟨le_rfl, ?_⟩, hC ⟨rfl, by linarith, le_rfl⟩⟩
      rcases lt_or_eq_of_le htS0 with h | h
      · exact h
      · exfalso; apply hbD; rw [← h]; exact hC ⟨rfl, le_rfl, by linarith⟩
    have hopen : ∀ u ∈ Us, ∃ ε > 0, ∀ s, 0 ≤ s → s < ε → u + s ∈ Us := by
      rintro u ⟨⟨hu0, hut⟩, hu⟩
      obtain ⟨ε, hε, hball⟩ := dev_relOpen hU hDU hu
      refine ⟨min ε (tS - u), lt_min hε (by linarith), fun s hs hsε => ?_⟩
      have hs1 : s < ε := lt_of_lt_of_le hsε (min_le_left _ _)
      have hs2 : s < tS - u := lt_of_lt_of_le hsε (min_le_right _ _)
      refine ⟨⟨by linarith, by linarith⟩, hball _ ⟨by show 0 ≤ u + s; linarith,
        by show u + s ≤ 2 * rIn; linarith, le_rfl⟩ ?_⟩
      rw [dist_shift_u _ _ _ hs]; exact hs1
    have hdownU : ∀ u ∈ Us, ∀ u', 0 ≤ u' → u' ≤ u → u' ∈ Us := by
      rintro u ⟨⟨hu0, hut⟩, hu⟩ u' h0' hle
      exact ⟨⟨h0', by linarith⟩, hpast _ hu _ ⟨h0', by linarith, le_rfl⟩ hle le_rfl⟩
    have hbddU : BddAbove Us := ⟨tS, fun u hu => hu.1.2.le⟩
    have hneU : Us.Nonempty := ⟨0, h0⟩
    set uE := sSup Us with huE
    have huEle : uE ≤ tS := csSup_le hneU (fun u hu => hu.1.2.le)
    have huEpos : 0 < uE := by
      obtain ⟨ε, hε, hε'⟩ := hopen 0 h0
      have : (0 : ℝ) + ε / 2 ∈ Us := hε' _ (by linarith) (by linarith)
      have := le_csSup hbddU this
      linarith
    have huEnot : uE ∉ Us := by
      intro h
      obtain ⟨ε, hε, hε'⟩ := hopen uE h
      have := le_csSup hbddU (hε' (ε / 2) (by linarith) (by linarith))
      linarith
    have hEq : Us = Set.Ico 0 uE := by
      ext u
      constructor
      · intro hu
        exact ⟨hu.1.1, lt_of_le_of_ne (le_csSup hbddU hu) (fun h => huEnot (h ▸ hu))⟩
      · rintro ⟨hu0, hu⟩
        obtain ⟨w, hw, huw⟩ := exists_lt_of_lt_csSup hneU hu
        exact hdownU w hw u hu0 huw.le
    refine ⟨uE, ⟨huEpos, huEle, hEq⟩, fun u' ⟨hu'0, _, hu'⟩ => ?_⟩
    rw [hEq] at hu'
    exact ((Set.Ico_eq_Ico_iff (Or.inl huEpos)).mp hu').2.symm
  · -- (c)
    intro u₀ hu₀ hu₀t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hβt : tS < sliceBeta rIn D u₀ ∨ sliceBeta rIn D u₀ = 2 * rIn := by
      rcases hslice u₀ hu₀ hu₀t with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2.1
    have hβt' : tS < sliceBeta rIn D u₀ := by
      rcases hβt with h | h
      · exact h
      · rw [h]; exact htS
    set v := max (sliceBeta rIn D u₀ - ε / 2) ((tS + sliceBeta rIn D u₀) / 2) with hv
    have hv1 : v < sliceBeta rIn D u₀ := max_lt (by linarith) (by linarith)
    have hv2 : tS < v := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hv3 : sliceBeta rIn D u₀ - ε / 2 ≤ v := le_max_left _ _
    have hvD : ((u₀, v) : ℝ × ℝ) ∈ D := by
      rcases hslice u₀ hu₀ hu₀t with h | h
      · have : v ∈ {v | ((u₀, v) : ℝ × ℝ) ∈ D} := by
          rw [h.1]; exact ⟨by linarith, by linarith [h.2]⟩
        exact this
      · have : v ∈ {v | ((u₀, v) : ℝ × ℝ) ∈ D} := by
          rw [h.1]; exact ⟨by linarith, hv1⟩
        exact this
    obtain ⟨δ, hδ, hball⟩ := dev_relOpen hU hDU hvD
    refine ⟨min δ (tS - u₀), lt_min hδ (by linarith), fun {x} hx hdx => ?_⟩
    have hx0 : u₀ ≤ x := hx
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdx
    have hxδ : x - u₀ < δ := lt_of_lt_of_le hdx (min_le_left _ _)
    have hxt : x < tS := by linarith [lt_of_lt_of_le hdx (min_le_right _ _)]
    have hxD : ((x, v) : ℝ × ℝ) ∈ D := by
      refine hball _ ⟨by linarith, by linarith, by linarith [(hsliceT u₀ v hvD).2]⟩ ?_
      rw [show x = u₀ + (x - u₀) by ring, dist_shift_u _ _ _ (by linarith)]
      linarith
    have h1 := hle_beta x v hxD
    have h2 := hanti ⟨hu₀, hu₀t⟩ ⟨by linarith, hxt⟩ hx0
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith

/-- Graph node SPB-SLICE, part (e): under the hypotheses of
SPB-SLICE, the left limit `β₀ := lim_{u ↑ t*} β(u)` exists, `β₀ ∈ [t*, 2 r_in]`,
`𝓑₀ = {t*} × (t*, β₀]`, and `𝓑₀ = ∅ ↔ β₀ = t*`. -/
theorem spbSlice_partE {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) :
    ∃ β₀ : ℝ, Filter.Tendsto (sliceBeta rIn D) (nhdsWithin tS (Set.Iio tS)) (nhds β₀) ∧
      tS ≤ β₀ ∧ β₀ ≤ 2 * rIn ∧
      centralSingularBoundary D = {tS} ×ˢ Set.Ioc tS β₀ ∧
      (centralSingularBoundary D = ∅ ↔ β₀ = tS) := by
  obtain ⟨⟨hA1, hslice, hanti⟩, ⟨uE, ⟨huE0, huEt, -⟩, -⟩, -⟩ :=
    spbSlice_partsABC hD hb htS hline
  have htS0 : 0 < tS := lt_of_lt_of_le huE0 huEt
  have hβgt : ∀ u, 0 ≤ u → u < tS → tS < sliceBeta rIn D u := by
    intro u h0 h1
    rcases hslice u h0 h1 with h | h
    · rw [h.2]; exact htS
    · exact h.2.1
  have hβle : ∀ u, 0 ≤ u → u < tS → sliceBeta rIn D u ≤ 2 * rIn := by
    intro u h0 h1
    rcases hslice u h0 h1 with h | h
    · rw [h.2]
    · exact h.2.2
  have hmemD : ∀ u v, 0 ≤ u → u < tS → tS < v → v < sliceBeta rIn D u →
      ((u, v) : ℝ × ℝ) ∈ D := by
    intro u v h0 h1 h2 h3
    rcases hslice u h0 h1 with h | h
    · have : v ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
        rw [h.1]; exact ⟨by linarith, by linarith [h.2]⟩
      exact this
    · have : v ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
        rw [h.1]; exact ⟨by linarith, h3⟩
      exact this
  have hbeta_ge : ∀ u v, ((u, v) : ℝ × ℝ) ∈ D → v ≤ sliceBeta rIn D u := by
    intro u v hv
    have hu0 : 0 ≤ u := (hD.2.1 hv).1
    have hut : u < tS := hA1 hv
    by_contra hc
    rw [not_le] at hc
    rcases hslice u hu0 hut with h | h
    · have : v ∈ Set.Icc u (2 * rIn) := by rw [← h.1]; exact hv
      linarith [this.2, h.2]
    · have : v ∈ Set.Ico u (sliceBeta rIn D u) := by rw [← h.1]; exact hv
      linarith [this.2]
  set B := sliceBeta rIn D '' Set.Ico 0 tS with hB
  have hBne : B.Nonempty := ⟨_, 0, ⟨le_rfl, htS0⟩, rfl⟩
  have hBbdd : BddBelow B := ⟨tS, by rintro _ ⟨u, ⟨h0, h1⟩, rfl⟩; exact (hβgt u h0 h1).le⟩
  set β₀ := sInf B with hβ₀
  have hβ₀le : ∀ u, 0 ≤ u → u < tS → β₀ ≤ sliceBeta rIn D u :=
    fun u h0 h1 => csInf_le hBbdd ⟨u, ⟨h0, h1⟩, rfl⟩
  have hβ₀ge : tS ≤ β₀ := le_csInf hBne (by rintro _ ⟨u, ⟨h0, h1⟩, rfl⟩; exact (hβgt u h0 h1).le)
  have hβ₀2 : β₀ ≤ 2 * rIn := le_trans (hβ₀le 0 le_rfl htS0) (hβle 0 le_rfl htS0)
  have hcs : ∀ q, q ∈ centralSingularBoundary D ↔ q ∈ closure D ∧ q.1 = tS ∧ tS < q.2 := by
    intro q
    simp only [centralSingularBoundary, Set.mem_ofPred_eq, hb, Set.mem_singleton_iff,
      exists_eq_left]
  have hEq : centralSingularBoundary D = {tS} ×ˢ Set.Ioc tS β₀ := by
    ext q
    rw [hcs]
    constructor
    · rintro ⟨hqc, hq1, hq2⟩
      refine ⟨hq1, hq2, le_csInf hBne ?_⟩
      rintro _ ⟨u, ⟨h0, h1⟩, rfl⟩
      refine le_of_forall_pos_lt_add (fun η hη => ?_)
      obtain ⟨z, hzD, hdz⟩ := Metric.mem_closure_iff.mp hqc (min η (tS - u)) (lt_min hη (by linarith))
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdz
      obtain ⟨hd1, hd2⟩ := hdz
      have hd1' := lt_of_lt_of_le hd1 (min_le_right _ _)
      have hd2' := lt_of_lt_of_le hd2 (min_le_left _ _)
      rw [abs_lt] at hd1' hd2'
      have hz1 : u ≤ z.1 := by rw [hq1] at hd1'; linarith
      have hzt : z.1 < tS := hA1 hzD
      have h3 := hbeta_ge z.1 z.2 hzD
      have h4 := hanti ⟨h0, h1⟩ ⟨by linarith, hzt⟩ hz1
      linarith
    · rintro ⟨hq1, hq2, hq3⟩
      simp only [Set.mem_singleton_iff] at hq1
      refine ⟨?_, hq1, hq2⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      set w := max (q.2 - ε / 2) ((tS + q.2) / 2) with hw
      have hw1 : w < q.2 := max_lt (by linarith) (by linarith)
      have hw2 : tS < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hw3 : q.2 - ε / 2 ≤ w := le_max_left _ _
      set u := max 0 (tS - ε / 2) with hu
      have hu0 : 0 ≤ u := le_max_left _ _
      have hut : u < tS := max_lt htS0 (by linarith)
      have hu3 : tS - ε / 2 ≤ u := le_max_right _ _
      refine ⟨(u, w), hmemD u w hu0 hut hw2 (by linarith [hβ₀le u hu0 hut]), ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hq1]
      exact ⟨by rw [abs_lt]; constructor <;> simp only <;> linarith,
        by rw [abs_lt]; constructor <;> simp only <;> linarith⟩
  refine ⟨β₀, ?_, hβ₀ge, hβ₀2, hEq, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨_, ⟨u₁, ⟨h0, h1⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hBne
      (show β₀ < β₀ + ε by linarith)
    refine ⟨tS - u₁, by linarith, fun {x} hx hdx => ?_⟩
    have hx : x < tS := hx
    rw [Real.dist_eq, abs_lt] at hdx
    have hx0 : u₁ ≤ x := by linarith [hdx.1]
    have h2 := hanti ⟨h0, h1⟩ ⟨by linarith, hx⟩ hx0
    have h3 := hβ₀le x (by linarith) hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [hEq]
    constructor
    · intro h
      by_contra hne
      have hlt : tS < β₀ := lt_of_le_of_ne hβ₀ge (Ne.symm hne)
      have : ((tS, β₀) : ℝ × ℝ) ∈ ({tS} ×ˢ Set.Ioc tS β₀ : Set (ℝ × ℝ)) :=
        ⟨rfl, hlt, le_rfl⟩
      rw [h] at this
      exact this
    · intro h
      rw [h, Set.Ioc_self, Set.prod_empty]

open scoped Classical in
/--: the left limit `β(u⁻) := lim_{s ↑ u} β(s)`, which for the
non-increasing `β` is `inf_{0 ≤ s < u} β(s)`; with `β(0⁻) := β(0)`. -/
noncomputable def sliceBetaLeft (rIn : ℝ) (D : Set (ℝ × ℝ)) (u : ℝ) : ℝ :=
  if u = 0 then sliceBeta rIn D 0 else sInf (sliceBeta rIn D '' Set.Ico 0 u)

/-- Graph node SPB-SLICE, part (d): under the hypotheses
of SPB-SLICE, for `u ∈ (0, t*)` the left limit `β(u⁻) = lim_{s ↑ u} β(s)` exists and
`β(u⁻) ≥ β(u)`; `β(0⁻) = β(0) = 2 r_in`; and
`closure(D) ∩ {u < t*} = {(u,v) ∈ T : u < t*, v ≤ β(u⁻)}`. -/
theorem spbSlice_partD {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) :
    (∀ u, 0 < u → u < tS →
      Filter.Tendsto (sliceBeta rIn D) (nhdsWithin u (Set.Iio u))
        (nhds (sliceBetaLeft rIn D u)) ∧ sliceBeta rIn D u ≤ sliceBetaLeft rIn D u) ∧
    sliceBetaLeft rIn D 0 = sliceBeta rIn D 0 ∧ sliceBeta rIn D 0 = 2 * rIn ∧
    closure D ∩ {q | q.1 < tS} =
      {q | q ∈ domainOfDependence rIn ∧ q.1 < tS ∧ q.2 ≤ sliceBetaLeft rIn D q.1} := by
  obtain ⟨⟨hA1, hslice, hanti⟩, ⟨uE, ⟨huE0, huEt, -⟩, -⟩, -⟩ :=
    spbSlice_partsABC hD hb htS hline
  obtain ⟨hrIn, hDT, -, -, hC, -⟩ := hD
  have htS0 : 0 < tS := lt_of_lt_of_le huE0 huEt
  have hβgt : ∀ u, 0 ≤ u → u < tS → tS < sliceBeta rIn D u := by
    intro u h0 h1
    rcases hslice u h0 h1 with h | h
    · rw [h.2]; exact htS
    · exact h.2.1
  have hmemD : ∀ u v, 0 ≤ u → u < tS → u ≤ v → v < sliceBeta rIn D u →
      ((u, v) : ℝ × ℝ) ∈ D := by
    intro u v h0 h1 h2 h3
    rcases hslice u h0 h1 with h | h
    · have : v ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
        rw [h.1]; exact ⟨h2, by linarith [h.2]⟩
      exact this
    · have : v ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
        rw [h.1]; exact ⟨h2, h3⟩
      exact this
  have hbeta_ge : ∀ u v, ((u, v) : ℝ × ℝ) ∈ D → v ≤ sliceBeta rIn D u := by
    intro u v hv
    have hu0 : 0 ≤ u := (hDT hv).1
    have hut : u < tS := hA1 hv
    by_contra hc
    rw [not_le] at hc
    rcases hslice u hu0 hut with h | h
    · have : v ∈ Set.Icc u (2 * rIn) := by rw [← h.1]; exact hv
      linarith [this.2, h.2]
    · have : v ∈ Set.Ico u (sliceBeta rIn D u) := by rw [← h.1]; exact hv
      linarith [this.2]
  have hβ0 : sliceBeta rIn D 0 = 2 * rIn := by
    unfold sliceBeta
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hC ⟨rfl, by linarith, le_rfl⟩))]
  -- left limits for 0 < u < tS
  have hL : ∀ u, 0 < u → u < tS →
      sliceBetaLeft rIn D u = sInf (sliceBeta rIn D '' Set.Ico 0 u) := by
    intro u hu _
    unfold sliceBetaLeft
    rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hu))]
  have hBne : ∀ u, 0 < u → (sliceBeta rIn D '' Set.Ico 0 u).Nonempty :=
    fun u hu => ⟨_, 0, ⟨le_rfl, hu⟩, rfl⟩
  have hBbdd : ∀ u, u ≤ tS → BddBelow (sliceBeta rIn D '' Set.Ico 0 u) :=
    fun u hu => ⟨tS, by rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩; exact (hβgt s h0 (by linarith)).le⟩
  have hLle : ∀ u, 0 < u → u < tS → ∀ s, 0 ≤ s → s < u →
      sliceBetaLeft rIn D u ≤ sliceBeta rIn D s := by
    intro u hu hut s h0 h1
    rw [hL u hu hut]
    exact csInf_le (hBbdd u hut.le) ⟨s, ⟨h0, h1⟩, rfl⟩
  have hLge : ∀ u, 0 < u → u < tS → ∀ c, (∀ s, 0 ≤ s → s < u → c ≤ sliceBeta rIn D s) →
      c ≤ sliceBetaLeft rIn D u := by
    intro u hu hut c hc
    rw [hL u hu hut]
    exact le_csInf (hBne u hu) (by rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩; exact hc s h0 h1)
  refine ⟨fun u hu hut => ⟨?_, ?_⟩, by unfold sliceBetaLeft; simp, hβ0, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlt : sliceBetaLeft rIn D u < sliceBetaLeft rIn D u + ε := by linarith
    rw [hL u hu hut] at hlt
    obtain ⟨_, ⟨u₁, ⟨h0, h1⟩, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (hBne u hu) hlt
    rw [← hL u hu hut] at hlt'
    refine ⟨u - u₁, by linarith, fun {x} hx hdx => ?_⟩
    have hx : x < u := hx
    rw [Real.dist_eq, abs_lt] at hdx
    have hx0 : u₁ ≤ x := by linarith [hdx.1]
    have h2 := hanti ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ hx0
    have h3 := hLle u hu hut x (by linarith) hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · exact hLge u hu hut _ (fun s h0 h1 => hanti ⟨h0, by linarith⟩ ⟨hu.le, hut⟩ h1.le)
  · ext q
    constructor
    · rintro ⟨hqc, hq1⟩
      have hq1 : q.1 < tS := hq1
      have hqT : q ∈ domainOfDependence rIn :=
        closure_minimal hDT (isClosed_domainOfDependence rIn) hqc
      refine ⟨hqT, hq1, ?_⟩
      rcases eq_or_lt_of_le hqT.1 with h0 | hpos
      · unfold sliceBetaLeft
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0.symm), hβ0]
        exact hqT.2.2
      · refine hLge q.1 hpos hq1 _ (fun s hs0 hs1 => ?_)
        refine le_of_forall_pos_lt_add (fun η hη => ?_)
        obtain ⟨z, hzD, hdz⟩ :=
          Metric.mem_closure_iff.mp hqc (min η (q.1 - s)) (lt_min hη (by linarith))
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdz
        obtain ⟨hd1, hd2⟩ := hdz
        have hd1' := lt_of_lt_of_le hd1 (min_le_right _ _)
        have hd2' := lt_of_lt_of_le hd2 (min_le_left _ _)
        rw [abs_lt] at hd1' hd2'
        have hz1 : s ≤ z.1 := by linarith
        have hzt : z.1 < tS := hA1 hzD
        have h3 := hbeta_ge z.1 z.2 hzD
        have h4 := hanti ⟨hs0, by linarith⟩ ⟨by linarith, hzt⟩ hz1
        linarith
    · rintro ⟨hqT, hq1, hq2⟩
      refine ⟨?_, hq1⟩
      rcases eq_or_lt_of_le hqT.1 with h0 | hpos
      · exact subset_closure (hC ⟨h0.symm, by linarith [hqT.2.1], hqT.2.2⟩)
      · rw [Metric.mem_closure_iff]
        intro ε hε
        set s := max 0 (q.1 - ε / 2) with hs
        have hs0 : 0 ≤ s := le_max_left _ _
        have hs1 : s < q.1 := max_lt hpos (by linarith)
        have hs2 : q.1 - ε / 2 ≤ s := le_max_right _ _
        set w := max s (q.2 - ε / 4) with hw
        have hw1 : s ≤ w := le_max_left _ _
        have hw2 : q.2 - ε / 4 ≤ w := le_max_right _ _
        have hw3 : w ≤ q.2 := max_le (by linarith [hqT.2.1]) (by linarith)
        have hβs : sliceBetaLeft rIn D q.1 ≤ sliceBeta rIn D s := hLle q.1 hpos hq1 s hs0 hs1
        have hw4 : w < sliceBeta rIn D s :=
          max_lt (by linarith [hβgt s hs0 (by linarith)]) (by linarith)
        refine ⟨(s, w), hmemD s w hs0 (by linarith) hw1 hw4, ?_⟩
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by rw [abs_lt]; constructor <;> simp only <;> linarith,
          by rw [abs_lt]; constructor <;> simp only <;> linarith⟩

/-- Graph node SPB-SLICE: let `D` be a development with
`b_Γ = {(t*, t*)}`, `t* < 2 r_in` and `[0, t*) × {t*} ⊆ D`. Then (a) `D ⊆ {u < t*}`, each slice
`D_u` (`u ∈ [0, t*)`) is `[u, 2 r_in]` or `[u, β(u))` with `t* < β(u) ≤ 2 r_in`, and `β` is
non-increasing; (b) `U = [0, u_e)` for a unique `u_e ∈ (0, t*]`; (c) `β` is right-continuous;
(d) the left limits `β(u⁻) ≥ β(u)` exist, `β(0⁻) = β(0) = 2 r_in`, and
`closure(D) ∩ {u < t*} = {(u,v) ∈ T : u < t*, v ≤ β(u⁻)}`; (e) `β₀ = lim_{u ↑ t*} β(u)` exists,
`β₀ ∈ [t*, 2 r_in]`, `𝓑₀ = {t*} × (t*, β₀]`, and `𝓑₀ = ∅ ↔ β₀ = t*`. -/
theorem spbSlice_sliceStructure {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) :
    -- (a)
    (D ⊆ {q | q.1 < tS} ∧
      (∀ u, 0 ≤ u → u < tS →
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Icc u (2 * rIn) ∧ sliceBeta rIn D u = 2 * rIn) ∨
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Ico u (sliceBeta rIn D u) ∧
          tS < sliceBeta rIn D u ∧ sliceBeta rIn D u ≤ 2 * rIn)) ∧
      AntitoneOn (sliceBeta rIn D) (Set.Ico 0 tS)) ∧
    -- (b)
    (∃! uE : ℝ, 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE) ∧
    -- (c)
    (∀ u₀, 0 ≤ u₀ → u₀ < tS → ContinuousWithinAt (sliceBeta rIn D) (Set.Ici u₀) u₀) ∧
    -- (d)
    ((∀ u, 0 < u → u < tS →
      Filter.Tendsto (sliceBeta rIn D) (nhdsWithin u (Set.Iio u))
        (nhds (sliceBetaLeft rIn D u)) ∧ sliceBeta rIn D u ≤ sliceBetaLeft rIn D u) ∧
      sliceBetaLeft rIn D 0 = sliceBeta rIn D 0 ∧ sliceBeta rIn D 0 = 2 * rIn ∧
      closure D ∩ {q | q.1 < tS} =
        {q | q ∈ domainOfDependence rIn ∧ q.1 < tS ∧ q.2 ≤ sliceBetaLeft rIn D q.1}) ∧
    -- (e)
    (∃ β₀ : ℝ, Filter.Tendsto (sliceBeta rIn D) (nhdsWithin tS (Set.Iio tS)) (nhds β₀) ∧
      tS ≤ β₀ ∧ β₀ ≤ 2 * rIn ∧
      centralSingularBoundary D = {tS} ×ˢ Set.Ioc tS β₀ ∧
      (centralSingularBoundary D = ∅ ↔ β₀ = tS)) :=
  ⟨(spbSlice_partsABC hD hb htS hline).1, (spbSlice_partsABC hD hb htS hline).2.1,
    (spbSlice_partsABC hD hb htS hline).2.2, spbSlice_partD hD hb htS hline,
    spbSlice_partE hD hb htS hline⟩

end Geom
end CriticalCollapse
