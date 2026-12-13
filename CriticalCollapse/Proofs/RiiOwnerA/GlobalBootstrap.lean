module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGlobal
public import CriticalCollapse.Proofs.RiiOwnerA.ApproximateCongruence
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyCongruence

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull CentreExt Riixi300 Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4): all four compact bootstrap
half-bounds transfer to the actual global centre-data solution and its full
source chart. Uniqueness identifies cutoff fields, RI agreement identifies
the frozen approximate scalar, and the energy congruence theorem transports
both within-domain energy functionals. -/
theorem riiBc_global_bootstrap (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let Q := regionIIV n c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCenterData RI (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn RI A Ω r φ →
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      (∀ u ∈ Ico uIn 0, u < vCurve c Λ u) →
      ∀ p ∈ regionII c Λ uIn, ∀ i, bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1/2 := by
  obtain ⟨UX,hUX,HX⟩ := riiBc_cut_from_regionI n hn Λ hΛ A hA
  obtain ⟨UA,hUA,HA⟩ := approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨UC,hUC,HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UX,UA,UC] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ RI D Q θC φC φa hRI hCentreRI hCurve hSol hCentre hcurve p hp i
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1,HU UX (by simp)],huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith [huIn.1,HU UA (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hn1 : 1 ≤ n := by omega
  have hC : curveC c Λ uIn ⊆ RI := fun q hq => (HC c hc uIn huC Ω r φ hCurve q hq).1
  have hR : UniqueDiffOn ℝ (regionII c Λ uIn) := Phias301.regionII_uniqueDiffOn hcne hΛ
  have hQ : UniqueDiffOn ℝ Q := Rii283.regionIIV_uniqueDiffOn hn hc hΛ
  have hRID : RI ⊆ D := fun q hq => ⟨hq.1,hq.2.2.1,
    hq.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcne hΛ hq.2.1)⟩
  have hRD : regionII c Λ uIn ⊆ D := fun q hq => ⟨hq.1,
    (hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hQR : MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hneg : ∀ q ∈ Q, q.2 < 0 :=
    fun q hq => ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq).2.2.2
  have hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn) := HA c hc uIn huA Ω r φ hRI hCurve
  have hψ := (mixed_pullback_sub hQ hSol.2.1 hR hneg (fun q hq => hRD (hQR hq)) hQR
    hSol.2.2.2.2.1 hφa).1
  let s := max (p.2/2) (max (uIn/2) (vCurve c Λ uIn/2))
  have hv0 := xi_vCurve_neg_of_neg hcne hΛ huIn.2
  have hs : s < 0 := max_lt (by linarith [hp.2.2.2]) (max_lt (by linarith [huIn.2]) (by linarith))
  have hps : p.2 < s := (by linarith [hp.2.2.2] : p.2 < p.2/2).trans_le (le_max_left _ _)
  have hus : uIn < s := (by linarith [huIn.2] : uIn < uIn/2).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hvs : vCurve c Λ uIn < s := (by linarith : vCurve c Λ uIn < vCurve c Λ uIn/2).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Ωs,rs,φs,Qs,hS,heRI,hrad,hQs,hQsD,hQsR,hns,hNQs,hhalf⟩ :=
    HX c hc uIn huX Ω r φ hRI hCentreRI hCurve s hus hs hvs
  let P := centreTriangle uIn s
  let Ds := RI ∪ P
  let N := regionIIBootXi c Λ uIn uIn s
  let θs : ℝ → ℝ := fun v => Real.sqrt (rs (uCurve c Λ v,v)) *
    partialV RI φs (uCurve c Λ v,v) / partialV RI rs (uCurve c Λ v,v)
  let φCs : ℝ → ℝ := fun u => φs (u,vCurve c Λ u)
  let a := phiA c Λ θs φCs
  change IsDoubleNullSolution 2 Λ Ds Ωs rs φs at hS
  change ∀ j, ∀ z ∈ N, bootstrapQII n c Λ Ds Qs Ωs rs φs a j z ≤ 1/2 at hhalf
  have hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q := by
    intro q hq hlt
    have H := hCentre.1 q hq
    exact lt_of_le_of_ne H.1 (fun hz => hlt.ne (H.2.mp hz.symm))
  have hposS : ∀ q ∈ Ds, q.1 < q.2 → 0 < rs q := by
    intro q hq hlt
    rcases hq with hq | hq
    · rw [heRI.2.1 hq]
      exact hpos q (hRID hq) hlt
    · exact (by linarith : (0:ℝ) < (q.2-q.1)/4).trans_le (hrad q hq)
  have hcentreD (t : ℝ) (htu : uIn ≤ t) (ht0 : t < 0) :
      r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    have htD : (t,t) ∈ D := ⟨htu,le_rfl,ht0⟩
    have H := hCentre.2 (t,t) htD rfl
    exact ⟨(hCentre.1 (t,t) htD).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  have heP (q : ℝ × ℝ) (hq : q ∈ P) : Ω q = Ωs q ∧ r q = rs q ∧ φ q = φs q := by
    have htD : centreTriangle q.1 q.2 ⊆ D :=
      fun z hz => ⟨hq.1.trans hz.1,hz.2.1,hz.2.2.trans_lt (hq.2.2.trans_lt hs)⟩
    have htS : centreTriangle q.1 q.2 ⊆ Ds :=
      fun z hz => Or.inr ⟨hq.1.trans hz.1,hz.2.1,hz.2.2.trans hq.2.2⟩
    exact Gcc258.gtContC_compareAt hΛ hSol hS hq.2.1 htD htS hpos hposS
      (fun t ht => hcentreD t (hq.1.trans ht.1) (ht.2.trans_lt (hq.2.2.trans_lt hs)))
      (fun t ht => riiBc_centre_of_regionI hS hRI hCentreRI subset_union_left
        heRI.1 heRI.2.1 heRI.2.2
        ⟨hq.1.trans ht.1,ht.2.trans_lt (hq.2.2.trans_lt hs),le_rfl,
          (hcurve t ⟨hq.1.trans ht.1,ht.2.trans_lt (hq.2.2.trans_lt hs)⟩).le⟩)
  have ha : EqOn φa a (regionII c Λ uIn) := riiBc_phiA_congr hcne hΛ huIn.2 hC
    heRI.2.1.symm heRI.2.2.symm
  have hCurveS : HasCurveCData c Λ uIn RI A Ωs rs φs :=
    riiBc_curveData_congr hC heRI.1 heRI.2.1 heRI.2.2 hCurve
  have hRIs : IsDoubleNullSolution 2 Λ RI Ωs rs φs :=
    Model2.isDoubleNullSolution_mono hS subset_union_left hRI.2.1
  have has : ContDiffOn ℝ 2 a (regionII c Λ uIn) := HA c hc uIn huA Ωs rs φs hRIs hCurveS
  have hψs := (mixed_pullback_sub hQs hS.2.1 hR hns hQsD hQsR hS.2.2.2.2.1 has).1
  have hNP : N ⊆ P := fun q hq => ⟨hq.1.1,
    (hcurve q.1 ⟨hq.1.1,hq.1.2.1⟩).le.trans hq.1.2.2.1,hq.2.2.2⟩
  have hpN : p ∈ N := ⟨hp,hp.1,
    (xi_vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hs).1 (hp.2.2.1.trans hps.le),hps.le⟩
  have hpSelf : p ∈ regionIIBootXi c Λ uIn p.1 p.2 :=
    ⟨hp,le_rfl,(xi_vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1,le_rfl⟩
  have hEN : regionIIBootXi c Λ uIn p.1 p.2 ⊆ N :=
    Rii283.Bulk.sourceBoot_subset hcne hΛ ⟨le_rfl,huIn.2,hvs.le,hs⟩ hpN
  let L := RI ∪ regionIIBootXi c Λ uIn p.1 p.2
  have hL := riiBc_source_union_uniqueDiff hcne hΛ hp hRI.2.1 hcurve
  have hLD : L ⊆ D := union_subset hRID (fun q hq => hRD hq.1)
  have hLS : L ⊆ Ds := union_subset subset_union_left (fun q hq => Or.inr (hNP (hEN hq)))
  have her : EqOn r rs L := by
    intro q hq
    rcases hq with hq | hq
    · exact (heRI.2.1 hq).symm
    · exact (heP q (hNP (hEN hq))).2.1
  have hrv := (Riabc272.riaBc_firstDerivatives_agree hL hLD hLS
    (hSol.2.2.2.1.of_le (by norm_num)) (hS.2.2.2.1.of_le (by norm_num)) her).2 (Or.inr hpSelf)
  have hΩp := (heP p (hNP hpN)).1
  let R := regionIIRect n c Λ uIn p.1 (coordV n p.2)
  have hmapN : MapsTo (Eiib299.chartW n) R N := fun q hq => hEN
    (Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hp hpSelf hq)
  have hRQ : R ⊆ Q := fun q hq => hq.1
  have hRQs : R ⊆ Qs := by
    intro q hq
    have H := hNQs (hmapN hq)
    have hqn : q.2 < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1).2.2.2
    simpa only [Eiib299.chartW,SmallB151.coordV_negPow hn1 hqn.le] using H
  have heψ : EqOn (fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q))
      (fun q => φs (Eiib299.chartW n q) - a (Eiib299.chartW n q)) R := by
    intro q hq
    exact congrArg₂ (·-·) (heP _ (hNP (hmapN hq))).2.2 (ha (hmapN hq).1)
  have hE := bootstrapQII_energy_congr_local hn hc hΛ hp hψ hψs hRQ hRQs heψ
    (D₀ := D) (D₁ := Ds) (Ω₀ := Ω) (r₀ := r) (Ω₁ := Ωs) (r₁ := rs)
  fin_cases i
  · change bootstrapQII n c Λ D Q Ω r φ φa 0 p ≤ 1/2
    rw [hE.1]
    exact hhalf 0 p hpN
  · change bootstrapQII n c Λ D Q Ω r φ φa 1 p ≤ 1/2
    rw [hE.2]
    exact hhalf 1 p hpN
  · have H := hhalf 2 p hpN
    change |p.1| ^ (-(2-alphaC c)/2) *
      (|p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ)) *
      |Ω p / max (partialV D r p) (1/8) - gammaA c Λ p| ≤ _
    rw [hΩp,hrv]
    exact H
  · have H := hhalf 3 p hpN
    change |p.1| ^ (-(2-alphaC c)/2) *
      (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2))⁻¹ * |partialV D r p-dvRA c Λ p| ≤ _
    rw [hrv]
    exact H

end CriticalCollapse.RiiOwnerA
