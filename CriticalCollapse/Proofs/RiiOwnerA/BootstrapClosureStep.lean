module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapCarrier
public import CriticalCollapse.Proofs.RiiOwnerA.ApproxRegularity

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300 Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS2): all four actual
normalized functionals improve from one to one half on every source-past
set. Local solution restriction, approximate-field regularity, source energy
hypotheses and both carrier transfers are discharged internally. This is the
quantitative bootstrap step, not an assumption of the graph-node conclusion. -/
theorem bootstrapQII_improves (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D Q S : Set (ℝ × ℝ),
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ D Ω r φ → RI ⊆ D →
      HasCurveCData c Λ uIn RI A Ω r φ →
      (∀ t ∈ Ico uIn 0, t < vCurve c Λ t) →
      UniqueDiffOn ℝ Q → MapsTo (Eiib299.chartW n) Q D →
      MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) →
      (∀ q ∈ Q, q.2 < 0) → S ⊆ D → S ⊆ regionII c Λ uIn →
      MapsTo (fun p => (p.1,coordV n p.2)) S Q →
      (∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S) →
      (∀ i, ∀ p ∈ S, bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1) →
      ∀ i, ∀ p ∈ S, bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1 / 2 := by
  obtain ⟨UI, hUI, HI⟩ := bootstrap_improvements_all_orders n hn Λ hΛ A hA
  obtain ⟨UG, hUG, HG⟩ := bootstrapQII_geometric_sublevels n hn Λ hΛ
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UA, hUA, HA⟩ := approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UI,UG,UR,UA] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn D Q S Ω r φ RI θC φC φa hSol hRID hData hcurve
    hQ hmapD hmapR hneg hSD hSR hSQ hpast hsub
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,HU UI (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith [huIn.1,HU UA (by simp)],huIn.2⟩
  have hRI := HR c hc uIn huR D Ω r φ hRID hSol
  have hφa := HA c hc uIn huA Ω r φ hRI hData
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hR : UniqueDiffOn ℝ (regionII c Λ uIn) := Phias301.regionII_uniqueDiffOn hcne hΛ
  have hψ := (mixed_pullback_sub hQ hSol.2.1 hR hneg hmapD hmapR
    hSol.2.2.2.2.1 hφa).1
  have hgeo (p : ℝ × ℝ) (hp : p ∈ S) :=
    HG c hc uIn huG D Q Ω r φ φa p (hSR hp) (hsub 2 p hp) (hsub 3 p hp)
  have hself (p : ℝ × ℝ) (hp : p ∈ regionII c Λ uIn) :
      p ∈ regionIIBootXi c Λ uIn p.1 p.2 :=
    ⟨hp,le_rfl,(xi_vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1,le_rfl⟩
  have hPQ (p : ℝ × ℝ) (hp : p ∈ S) :
      regionIIRect n c Λ uIn p.1 (coordV n p.2) ⊆ Q := by
    intro q hq
    have hm := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ (hSR hp) (hself p (hSR hp)) hq
    have hmq := hSQ (hpast p hp hm)
    have hqn : q.2 < 0 := ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn q).1 hq.1).2.2.2
    simpa only [Eiib299.chartW,SmallB151.coordV_negPow (by omega : 1 ≤ n) hqn.le] using hmq
  intro i p hp
  let E := regionIIBootXi c Λ uIn p.1 p.2
  let L := RI ∪ E
  have hES : E ⊆ S := hpast p hp
  have hLD : L ⊆ D := union_subset hRID (hES.trans hSD)
  have hL := riiBc_source_union_uniqueDiff hcne hΛ (hSR hp) hRI.2.1 hcurve
  have hSolL : IsDoubleNullSolution 2 Λ L Ω r φ := Model2.isDoubleNullSolution_mono hSol hLD hL
  have hvEq (q : ℝ × ℝ) (hq : q ∈ E) : partialV L r q = partialV D r q :=
    Model2.partialV_subset hLD hL (Or.inr hq)
      (hSol.2.2.2.1.differentiableOn (by norm_num) q (hSD (hES hq)))
  have hboot : ∀ q ∈ E,
      |Ω q / partialV L r q - gammaA c Λ q| ≤
        |q.1| ^ ((2-alphaC c)/2) * (|q.2| ^ (c^2) * |q.1| ^ (-c^2) + |q.1| ^ (2:ℕ))⁻¹ ∧
      |partialV L r q - dvRA c Λ q| ≤ |q.1| ^ ((2-alphaC c)/2) *
        (1 + |q.1| ^ (c^2+2) * |q.2| ^ (-c^2)) := by
    intro q hq
    have H := hgeo q (hES hq)
    simpa only [hvEq q hq,Real.rpow_two] using H.2.2
  have henergy := bootstrapQII_energy_sublevels hn hc hΛ (hSR hp) hQ hψ
    (fun q hq => hSQ (hES hq)) (fun q hq => ⟨hsub 0 q (hES hq),hsub 1 q (hES hq)⟩)
  have H := HI c hc uIn huI 2 Ω r φ p.1 p.2 (hSR hp) hSolL hData hboot henergy p (hself p (hSR hp))
  have hx : 0 < |p.1| := abs_pos.mpr (hSR hp).2.1.ne
  obtain ⟨he1,he2⟩ := bootstrapQII_energy_eq hn hc hΛ hψ (hSR hp) (hPQ p hp) (D := D) (Ω := Ω) (r := r)
  have hVp : coordV n p.2 ∈ Icc (coordV n (vCurve c Λ p.1)) (coordV n p.2) :=
    ⟨((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (p.1,coordV n p.2)).1 ⟨p,hSR hp,rfl⟩).2.2.1,le_rfl⟩
  have hT : 0 < 1 + |p.1| ^ (c^2+2) * |p.2| ^ (-c^2) := by positivity
  have hG : 0 < |p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ) := by positivity
  fin_cases i
  · change bootstrapQII n c Λ D Q Ω r φ φa 0 p ≤ 1/2
    change bootstrapQII n c Λ D Q Ω r φ φa 0 p = _ at he1
    rw [he1]
    have HH := (normalized_source_bound_iff hx one_pos).2
      (by simpa only [mul_one] using H.1)
    simpa only [inv_one,mul_one] using HH
  · change bootstrapQII n c Λ D Q Ω r φ φa 1 p ≤ 1/2
    change bootstrapQII n c Λ D Q Ω r φ φa 1 p = _ at he2
    rw [he2]
    have HH := (normalized_source_bound_iff hx one_pos).2
      (by simpa only [mul_one] using H.2.1 _ hVp)
    simpa only [inv_one,mul_one] using HH
  · have HH := H.2.2.1
    rw [hvEq p (hself p (hSR hp))] at HH
    have HK := (normalized_source_bound_iff hx (inv_pos.mpr hG)).2 HH
    change |p.1| ^ (-(2-alphaC c)/2) *
      (|p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ)) *
      |Ω p / max (partialV D r p) (1/8) - gammaA c Λ p| ≤ _
    simpa only [neg_div,inv_inv,(hgeo p hp).2.1] using HK
  · have HH := H.2.2.2
    rw [hvEq p (hself p (hSR hp))] at HH
    have HK := (normalized_source_bound_iff hx hT).2 HH
    change |p.1| ^ (-(2-alphaC c)/2) *
      (1 + |p.1| ^ (c^2+2) * |p.2| ^ (-c^2))⁻¹ * |partialV D r p - dvRA c Λ p| ≤ _
    simpa only [neg_div] using HK

end CriticalCollapse.RiiOwnerA
