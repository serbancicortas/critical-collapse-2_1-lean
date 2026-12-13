module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.Gcc258.Pasting
public import CriticalCollapse.Proofs.Riabc272.LocalTransfer

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set Filter Topology Geom LocRi191 Gcc258 Riabc272 CentreExt

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1–6.3): a compact-cutoff
development and the complete Region I solution agree on their overlap by
centre-triangle uniqueness. Their fields therefore extend to a genuine
classical solution on the union needed by the source improvement exports.
This is an internal gluing lemma, not a conditional graph-node root. -/
theorem riiBc_extend_regionI {Λ c uIn s t η : ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2)
    (hus : uIn < s) (hst : s < t) (ht : t < 0) (hη : 0 < η)
    (d : BackwardDevelopment 2 Λ (kM uIn t (t + η)) (dataM uIn t (t + η))
      centerLine (phiCenterLog c)
      (fun p => Real.exp (mixedDatum t (phiCenterLog c) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).2.2))
    {ΩI rI φI : ℝ × ℝ → ℝ}
    (hSolI : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI)
    (hposI : ∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < rI p)
    (hcentreI : ∀ t, (t,t) ∈ regionI c Λ uIn → rI (t,t) = 0 ∧
      partialV (regionI c Λ uIn) rI (t,t) = 1 / 2 ∧ ΩI (t,t) = 1 ∧
      φI (t,t) = phiCenterLog c t)
    (hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u)
    (hknown : ∀ p ∈ regionI c Λ uIn, p.2 ≤ s → p ∈ d.domain) :
    let P := centreTriangle uIn s
    let T := regionI c Λ uIn ∪ (d.domain ∩ P)
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ T Ω r φ ∧
      (EqOn Ω ΩI (regionI c Λ uIn) ∧ EqOn r rI (regionI c Λ uIn) ∧
        EqOn φ φI (regionI c Λ uIn)) ∧
      (EqOn Ω d.lapse (d.domain ∩ P) ∧ EqOn r d.radius (d.domain ∩ P) ∧
        EqOn φ d.scalar (d.domain ∩ P)) := by
  intro P T
  have hs : s < 0 := hst.trans ht
  let B := d.domain ∩ {p : ℝ × ℝ | p.2 < t}
  have hB : UniqueDiffOn ℝ B := d.solution.2.1.inter (isOpen_lt continuous_snd continuous_const)
  have hSolB : IsDoubleNullSolution 2 Λ B d.lapse d.radius d.scalar :=
    Model2.isDoubleNullSolution_mono d.solution inter_subset_left hB
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hRIeq : regionI c Λ uIn = Ri211.regionK (c ^ 2) (Riid288.curveK c Λ) uIn :=
    Ria279.regionI_eq_regionK hc
  have htriI {p : ℝ × ℝ} (hp : p ∈ regionI c Λ uIn) :
      centreTriangle p.1 p.2 ⊆ regionI c Λ uIn := by
    rw [hRIeq] at hp ⊢
    exact Ri211.riaEs_region_triangle (sq_nonneg c) hK hp
  have htriD {p : ℝ × ℝ} (hp : p ∈ B) :
      centreTriangle p.1 p.2 ⊆ d.domain := by
    intro q hq
    have hpK := d.sub hp.1
    exact d.past.2 p hp.1 q
      ⟨hpK.1.trans hq.1, hq.2.1.trans (hq.2.2.trans hp.2.le),
        hq.2.1, hq.2.2.trans hpK.2.2.2⟩ ⟨hq.1, hq.2.2⟩
  have hagree : EqOn ΩI d.lapse (regionI c Λ uIn ∩ B) ∧
      EqOn rI d.radius (regionI c Λ uIn ∩ B) ∧
      EqOn φI d.scalar (regionI c Λ uIn ∩ B) := by
    have H (p : ℝ × ℝ) (hp : p ∈ regionI c Λ uIn ∩ B) :=
      gtContC_compareAt hΛ hSolI d.solution hp.1.2.2.1 (htriI hp.1) (htriD hp.2)
        hposI (fun q hq hlt => d.positive q hq hlt.ne)
        (fun t ht => hcentreI t (htriI hp.1 ⟨ht.1, le_rfl, ht.2⟩))
        (fun t ht => d.centre (t,t) ⟨htriD hp.2 ⟨ht.1, le_rfl, ht.2⟩, rfl⟩)
    exact ⟨fun p hp => (H p hp).1, fun p hp => (H p hp).2.1,
      fun p hp => (H p hp).2.2⟩
  obtain ⟨O, hO, hdO⟩ := d.relativeOpen
  have hPK : P ⊆ kM uIn t (t + η) := by
    intro p hp
    exact ⟨hp.1, hp.2.1.trans (hp.2.2.trans hst.le), hp.2.1, by linarith [hp.2.2]⟩
  have hT : UniqueDiffOn ℝ T := by
    intro p hp
    rcases hp with hp | hp
    · exact (hSolI.2.1 p hp).mono subset_union_left
    · have hpO : p ∈ O := (hdO ▸ hp.1).1
      exact ((uniqueDiffOn_centreTriangle hus).inter hO p ⟨hp.2, hpO⟩).mono
        (fun q hq => Or.inr ⟨hdO.symm ▸ ⟨hq.2, hPK hq.1⟩, hq.1⟩)
  have hTbase : ∀ p ∈ T, uIn ≤ p.1 ∧ p.1 ≤ p.2 := by
    intro p hp
    rcases hp with hp | hp
    · exact ⟨hp.1, hp.2.2.1⟩
    · exact ⟨hp.2.1, hp.2.2.1⟩
  have hvC : Continuous (vCurve c Λ) := by
    unfold vCurve
    have ha : 0 ≤ 1 + alphaC c / c ^ 2 := by
      have : 0 ≤ alphaC c := by unfold alphaC; positivity
      positivity
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr ha))).neg
  let S : Fin 2 → Set (ℝ × ℝ) := ![regionI c Λ uIn, B]
  let Ωs : Fin 2 → (ℝ × ℝ → ℝ) := ![ΩI, d.lapse]
  let rs : Fin 2 → (ℝ × ℝ → ℝ) := ![rI, d.radius]
  let φs : Fin 2 → (ℝ × ℝ → ℝ) := ![φI, d.scalar]
  have hcov : ∀ p ∈ T, ∃ i, p ∈ S i ∧ S i ∈ 𝓝[T] p := by
    intro p hp
    by_cases hv : s < p.2
    · have hpI : p ∈ regionI c Λ uIn := by
        rcases hp with hp | hp
        · exact hp
        · exact (not_lt_of_ge hp.2.2.2 hv).elim
      refine ⟨0, hpI, ?_⟩
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      refine ⟨{q : ℝ × ℝ | s < q.2}, (isOpen_lt continuous_const continuous_snd).mem_nhds hv, ?_⟩
      rintro q ⟨hq, hqT⟩
      rcases hqT with hqT | hqT
      · exact hqT
      · exact (not_lt_of_ge hqT.2.2.2 hq).elim
    · by_cases hb : p.2 < vCurve c Λ p.1
      · have hpI : p ∈ regionI c Λ uIn := by
          rcases hp with hp | hp
          · exact hp
          · exact ⟨hp.2.1, (hp.2.2.1.trans hp.2.2.2).trans_lt hs,
              hp.2.2.1, hb.le⟩
        refine ⟨0, hpI, ?_⟩
        have ho : IsOpen ({q : ℝ × ℝ | q.2 < vCurve c Λ q.1} ∩ {q | q.1 < 0}) := (isOpen_lt continuous_snd (hvC.comp continuous_fst)).inter
          (isOpen_lt continuous_fst continuous_const)
        have hpi : p ∈ {q : ℝ × ℝ | q.2 < vCurve c Λ q.1} ∩ {q | q.1 < 0} :=
          ⟨hb, hpI.2.1⟩
        apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        refine ⟨_, ho.mem_nhds hpi, ?_⟩
        rintro q ⟨hq, hqT⟩
        exact ⟨(hTbase q hqT).1, hq.2, (hTbase q hqT).2, hq.1.le⟩
      · have hpD : p ∈ d.domain := by
          rcases hp with hp | hp
          · exact hknown p hp (le_of_not_gt hv)
          · exact hp.1
        have hpK := d.sub hpD
        have hp0 : p.1 < 0 := (hpK.2.2.1.trans (le_of_not_gt hv)).trans_lt hs
        have hpu : p.1 < s :=
          (hcurve p.1 ⟨hpK.1, hp0⟩).trans_le ((le_of_not_gt hb).trans (le_of_not_gt hv))
        have hvo : p.2 < t := (le_of_not_gt hv).trans_lt hst
        let V := O ∩ ({q : ℝ × ℝ | q.1 < t} ∩ {q | q.2 < t})
        have hV : IsOpen V := hO.inter ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd continuous_const))
        have hpV : p ∈ V := ⟨(hdO ▸ hpD).1, hpu.trans hst, hvo⟩
        refine ⟨1, ⟨hpD, hvo⟩, ?_⟩
        apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        refine ⟨V, hV.mem_nhds hpV, ?_⟩
        rintro q ⟨hq, hqT⟩
        refine ⟨?_, hq.2.2⟩
        rw [hdO]
        exact ⟨hq.1, (hTbase q hqT).1, hq.2.1.le, (hTbase q hqT).2, (show q.2 < t from hq.2.2).le.trans (le_add_of_nonneg_right hη.le)⟩
  have hss : ∀ i, IsDoubleNullSolution 2 Λ (S i) (Ωs i) (rs i) (φs i) := by
    intro i
    fin_cases i
    · exact hSolI
    · exact hSolB
  have hag : ∀ i j, EqOn (Ωs i) (Ωs j) (S i ∩ S j) ∧
      EqOn (rs i) (rs j) (S i ∩ S j) ∧ EqOn (φs i) (φs j) (S i ∩ S j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · exact hagree
    · exact ⟨fun p hp => (hagree.1 ⟨hp.2,hp.1⟩).symm,
        fun p hp => (hagree.2.1 ⟨hp.2,hp.1⟩).symm,
        fun p hp => (hagree.2.2 ⟨hp.2,hp.1⟩).symm⟩
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨Ω, r, φ, hsol, he, _⟩ := gtContC_paste (by norm_num) hT S Ωs rs φs hss hcov hag
  exact ⟨Ω, r, φ, hsol,
    ⟨fun p hp => (he 0).1 ⟨Or.inl hp, hp⟩,
      fun p hp => (he 0).2.1 ⟨Or.inl hp, hp⟩,
      fun p hp => (he 0).2.2 ⟨Or.inl hp, hp⟩⟩,
    ⟨fun p hp => (he 1).1 ⟨Or.inr hp, hp.1, hp.2.2.2.trans_lt hst⟩,
      fun p hp => (he 1).2.1 ⟨Or.inr hp, hp.1, hp.2.2.2.trans_lt hst⟩,
      fun p hp => (he 1).2.2 ⟨Or.inr hp, hp.1, hp.2.2.2.trans_lt hst⟩⟩⟩

end CriticalCollapse.RiiOwnerA
