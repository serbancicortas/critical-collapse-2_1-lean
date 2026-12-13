module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCutClosure
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationData

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Geom LocRi191 Gcc258 CentreExt Riixi300 Riabc272

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1–6.4): bare Region I
centre-data fields extend over every compact centre cutoff. The artificial
development, its RI extension, all four functionals and BS0–BS3 are
constructed internally. The cutoff U is chosen before either sign, fields,
the artificial cone and the target cutoff. This proves the compact existence
and radius clauses; the global quantitative bounds are assembled separately. -/
theorem riiBc_cut_from_regionI (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ ΩI rI φI : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) ΩI rI φI →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A ΩI rI φI →
      ∀ s : ℝ, uIn < s → s < 0 → vCurve c Λ uIn < s →
      let P := centreTriangle uIn s
      let D := regionI c Λ uIn ∪ P
      let N := regionIIBootXi c Λ uIn uIn s
      ∃ Ω r φ : ℝ × ℝ → ℝ, ∃ Q : Set (ℝ × ℝ),
        IsDoubleNullSolution 2 Λ D Ω r φ ∧
        (EqOn Ω ΩI (regionI c Λ uIn) ∧ EqOn r rI (regionI c Λ uIn) ∧
          EqOn φ φI (regionI c Λ uIn)) ∧
        (∀ p ∈ P, (p.2-p.1)/4 ≤ r p) ∧
        UniqueDiffOn ℝ Q ∧ MapsTo (Eiib299.chartW n) Q D ∧
        MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) ∧ (∀ q ∈ Q, q.2 < 0) ∧
        MapsTo (fun p => (p.1,coordV n p.2)) N Q ∧
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
        let φa := phiA c Λ θC φC
        ∀ i, ∀ p ∈ N, bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1/2 := by
  obtain ⟨UX,hUX,HX⟩ := riiBc_close_cut_of_extension n hn Λ hΛ A hA
  obtain ⟨UB,hUB,C,hC,HB⟩ := bootstrapQII_continuation_bounds n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2*n)
  let K : ℝ := (4 : ℝ) ^ (-2-1/(2*q)) * |Λ| ^ (1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  let U₀ := bootstrapThreshold Λ q K
  have hU₀ : 0 < U₀ := riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UX,UB,U₀] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn ΩI rI φI hSolI hCentreI hDataI s hus hs hstrict P D N
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcpos : 0 < c^2 := sq_pos_of_ne_zero hcB.2.2
  have hKc : Riid288.curveK c Λ = K := by unfold Riid288.curveK zC K; rw [hc]
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) (Riid288.curveK c Λ) := by
    rw [hKc,hc,abs_of_neg huIn.2]
    exact le_trans (by linarith [huIn.1] : -uIn ≤ U) (HU U₀ (by simp))
  have huBase : uIn ∈ Ico (-bootstrapThreshold Λ (c^2) (Riid288.curveK c Λ)) 0 :=
    ⟨by rw [abs_of_neg huIn.2] at hcut; linarith,huIn.2⟩
  have hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u := by
    intro u hu
    have H := Riid288.curveC_mem_regionI hΛ hcB.1 hcB.2.1 huBase
      ((Riid288.mem_curveC_iff_vCurve (p := (u,vCurve c Λ u))).mpr ⟨hu,rfl⟩)
    exact H.2.2.2.2.1
  have hC : curveC c Λ uIn ⊆ regionI c Λ uIn := by
    intro p hp
    exact (Riid288.curveC_mem_regionI hΛ hcB.1 hcB.2.1 huBase hp).2.2.2.2.2.2.1
  have hposI : ∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < rI p := by
    intro p hp hlt
    have H := hCentreI.1 p hp
    exact lt_of_le_of_ne H.1 (fun hz => hlt.ne (H.2.mp hz.symm))
  have hcentreI : ∀ t, (t,t) ∈ regionI c Λ uIn → rI (t,t) = 0 ∧
      partialV (regionI c Λ uIn) rI (t,t) = 1/2 ∧ ΩI (t,t) = 1 ∧ φI (t,t) = phiCenterLog c t := by
    intro t ht
    have H := hCentreI.2 (t,t) ht rfl
    exact ⟨(hCentreI.1 (t,t) ht).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  have hknownI := riiBc_known_radius_lapse hΛ hcB.1 hcB.2.1 huIn.2 hcut hSolI hCentreI
  obtain ⟨M,hM⟩ := hknownI.2 s hs
  let t := s/2
  have hst : s < t := by dsimp [t]; linarith
  have ht : t < 0 := by dsimp [t]; linarith
  obtain ⟨η,hη,XL,d,hmax,hdata,_,_,_,_,hknownD,_⟩ :=
    riaBc_artificialCut (c := c) hΛ hcB.1 hcB.2.1 (Riid288.curveK_pos c hΛ)
      (hus.trans hst) ht hcut
  have hRIeq : regionI c Λ uIn = Ri211.regionK (c^2) (Riid288.curveK c Λ) uIn :=
    Ria279.regionI_eq_regionK hcpos
  have hP₀D : ∀ p ∈ regionI c Λ uIn, p.2 ≤ s → p ∈ d.domain := by
    intro p hp hps
    exact hknownD ⟨hRIeq ▸ hp,hps.trans hst.le⟩
  obtain ⟨Ω,r,φ,hSol,heI,heD⟩ := riiBc_extend_regionI hΛ hcpos hus hst ht hη d
    hSolI hposI hcentreI hcurve hP₀D
  let T := regionI c Λ uIn ∪ (d.domain ∩ P)
  have hData : HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ :=
    riiBc_curveData_congr hC heI.1 heI.2.1 heI.2.2 hDataI
  have hknown : ∀ p ∈ regionI c Λ uIn ∩ {p : ℝ × ℝ | p.2 ≤ s},
      (p.2-p.1)/4 ≤ r p ∧ Ω p ≤ M := by
    intro p hp
    rw [heI.1 hp.1,heI.2.1 hp.1]
    exact ⟨hknownI.1 p hp.1,hM p hp.1 hp.2⟩
  have hcorner : (uIn,s) ∈ regionII c Λ uIn := ⟨le_rfl,huIn.2,hstrict.le,hs⟩
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1,HU UX (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  obtain ⟨hPD,Q,hQ,hQT,hQR,hneg,hNQ,hhalf⟩ :=
    HX c hc uIn huX s t η hus hst ht hη hcorner hstrict hcurve XL d hmax hdata
      Ω r φ hSol hData heD.1 heD.2.1 (fun p hp => hP₀D p hp.1 hp.2) M hknown
  have hTD : T = D := by
    dsimp only [T,D]
    rw [inter_eq_right.mpr hPD]
  have hSolD : IsDoubleNullSolution 2 Λ D Ω r φ := hTD ▸ hSol
  have hQD : MapsTo (Eiib299.chartW n) Q D := hTD ▸ hQT
  let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
    partialV (regionI c Λ uIn) φ (uCurve c Λ v,v) /
      partialV (regionI c Λ uIn) r (uCurve c Λ v,v)
  let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
  let φa := phiA c Λ θC φC
  have hhalfD : ∀ i, ∀ p ∈ N, bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1/2 := by
    change ∀ i, ∀ p ∈ N, bootstrapQII n c Λ T Q Ω r φ φa i p ≤ 1/2 at hhalf
    rwa [hTD] at hhalf
  have hN : N = regionII c Λ uIn ∩ P :=
    (riiBc_cut_natural_boundary hcB.2.2 hΛ hs hcorner hstrict hcurve).2.2.1
  have hpast : ∀ p ∈ P ∩ regionII c Λ uIn, regionIIBootXi c Λ uIn p.1 p.2 ⊆ P := by
    intro p hp z hz
    exact ⟨hz.1.1,(hcurve z.1 ⟨hz.1.1,hz.1.2.1⟩).le.trans hz.1.2.2.1,
      hz.2.2.2.trans hp.1.2.2⟩
  have H := HB c hc uIn huB s M hs D Q P Ω r φ φa hSolD subset_union_left hData hcurve
    subset_union_right (Subset.rfl : P ⊆ P) hpast
    (fun p hp => ⟨(hhalfD 2 p (hN.symm ▸ ⟨hp.2,hp.1⟩)).trans (by norm_num),
      (hhalfD 3 p (hN.symm ▸ ⟨hp.2,hp.1⟩)).trans (by norm_num)⟩)
    (fun p hp => hknown p ⟨hp.2,hp.1.2.2⟩)
  exact ⟨Ω,r,φ,Q,hSolD,heI,fun p hp => (H p hp).1,hQ,hQD,hQR,hneg,hNQ,hhalfD⟩

end CriticalCollapse.RiiOwnerA
