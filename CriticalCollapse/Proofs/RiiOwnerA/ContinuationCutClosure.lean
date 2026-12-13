module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationChart
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapClosureStep
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapContinuationBounds
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapInitialFunctionals
public import CriticalCollapse.Proofs.Boot271.Mixed

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Geom LocRi191 Gcc258 CentreExt Riixi300 Riabc272

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3): the four actual functionals
close the compact-cutoff bootstrap. This internal assembly lemma takes the
already constructed RI extension and known-part bounds, then proves every
BS0–BS3 condition and invokes landed GT-CONT-BOOT. It is not a replacement
of a graph predecessor by a bootstrap proof-step premise. -/
theorem riiBc_close_cut_of_extension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ s t η : ℝ, uIn < s → s < t → t < 0 → 0 < η →
      (uIn,s) ∈ regionII c Λ uIn → vCurve c Λ uIn < s →
      (∀ u ∈ Ico uIn 0, u < vCurve c Λ u) →
      ∀ XL : ℝ → ℝ × ℝ × ℝ,
      ∀ d : BackwardDevelopment 2 Λ (kM uIn t (t+η)) (dataM uIn t (t+η))
        centerLine (phiCenterLog c)
        (fun p => Real.exp (mixedDatum t (phiCenterLog c) XL p).2.1)
        (fun p => (mixedDatum t (phiCenterLog c) XL p).1)
        (fun p => (mixedDatum t (phiCenterLog c) XL p).2.2),
      IsMaximalBackwardDevelopment d →
      (∃ Ωd rd φd : ℝ × ℝ → ℝ, MixedData 2 Λ uIn t (t+η) η (phiCenterLog c) XL Ωd rd φd) →
      let P := centreTriangle uIn s
      let P₀ := regionI c Λ uIn ∩ {p : ℝ × ℝ | p.2 ≤ s}
      let N := regionIIBootXi c Λ uIn uIn s
      let T := regionI c Λ uIn ∪ (d.domain ∩ P)
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ T Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      EqOn Ω d.lapse (d.domain ∩ P) → EqOn r d.radius (d.domain ∩ P) →
      P₀ ⊆ d.domain → ∀ M : ℝ,
      (∀ p ∈ P₀, (p.2-p.1)/4 ≤ r p ∧ Ω p ≤ M) →
      P ⊆ d.domain ∧ ∃ Q : Set (ℝ × ℝ),
        UniqueDiffOn ℝ Q ∧ MapsTo (Eiib299.chartW n) Q T ∧
        MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) ∧ (∀ q ∈ Q, q.2 < 0) ∧
        MapsTo (fun p => (p.1,coordV n p.2)) N Q ∧
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
        let φa := phiA c Λ θC φC
        ∀ i, ∀ p ∈ N, bootstrapQII n c Λ T Q Ω r φ φa i p ≤ 1/2 := by
  obtain ⟨UI,hUI,HI⟩ := bootstrapQII_improves n hn Λ hΛ A hA
  obtain ⟨UB,hUB,C,hC,HB⟩ := bootstrapQII_continuation_bounds n hn Λ hΛ A hA
  obtain ⟨U0,hU0,H0⟩ := bootstrapQII_initial_of_curveData n hn Λ hΛ A hA
  obtain ⟨UA,hUA,HA⟩ := approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC,hUC,HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UI,UB,U0,UA,UR,UC] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn s t η hus hst ht hη hcorner hstrict hcurve XL d hmax hdata
    P P₀ N T Ω r φ hSol hData heΩ her hP₀D M hknown
  have hs : s < 0 := hst.trans ht
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hcpos : 0 < c^2 := sq_pos_of_ne_zero hcne
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,HU UI (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith [huIn.1,HU UA (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have hRI := HR c hc uIn huR T Ω r φ subset_union_left hSol
  have hC : curveC c Λ uIn ⊆ regionI c Λ uIn :=
    fun p hp => (HC c hc uIn huC Ω r φ hData p hp).1
  have hDataT := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 subset_union_left hC hData
  let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
    partialV (regionI c Λ uIn) φ (uCurve c Λ v,v) /
      partialV (regionI c Λ uIn) r (uCurve c Λ v,v)
  let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
  let φa := phiA c Λ θC φC
  have hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn) := HA c hc uIn huA Ω r φ hRI hData
  obtain ⟨hcl,hNc,hN,hCP⟩ := riiBc_cut_natural_boundary hcne hΛ hs hcorner hstrict hcurve
  change closure (P \ P₀) = N at hcl
  change N = regionII c Λ uIn ∩ P at hN
  change N ∩ P₀ = curveC c Λ uIn ∩ {p : ℝ × ℝ | p.2 ≤ s} at hCP
  have hNP : N ⊆ P := fun p hp => (hN ▸ hp).2
  have hNR : N ⊆ regionII c Λ uIn := fun p hp => (hN ▸ hp).1
  have hP₀P : P₀ ⊆ P := fun p hp => ⟨hp.1.1,hp.1.2.2.1,hp.2⟩
  have hPK : P ⊆ kM uIn t (t+η) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans (hp.2.2.trans hst.le),hp.2.1,
      (hp.2.2.trans hst.le).trans (le_add_of_nonneg_right hη.le)⟩
  have hP : IsBPast (kM uIn t (t+η)) P :=
    ⟨hPK,fun p hp q hq hle => ⟨hp.1.trans hle.1,hq.2.2.1,hle.2.trans hp.2.2⟩⟩
  have hPc : IsCompact P := (riiBc_cut_compact uIn s).1
  have hRIeq : regionI c Λ uIn = Ri211.regionK (c^2) (Riid288.curveK c Λ) uIn :=
    Ria279.regionI_eq_regionK hcpos
  have hP₀c : IsCompact P₀ := by
    have H := riaBc_cut_compact (K := Riid288.curveK c Λ) (uIn := uIn) (sq_nonneg c) hs
    simpa only [regionCut,← hRIeq] using H
  have hP₀ : IsBPast (kM uIn t (t+η)) P₀ := by
    refine ⟨hP₀P.trans hPK,?_⟩
    intro p hp q hq hle
    have hqTri : q ∈ centreTriangle p.1 p.2 := ⟨hle.1,hq.2.2.1,hle.2⟩
    have hqRI : q ∈ regionI c Λ uIn := by
      have hpRI : p ∈ regionI c Λ uIn := hp.1
      rw [hRIeq] at hpRI ⊢
      exact Ri211.riaEs_region_triangle (sq_nonneg c) (Riid288.curveK_pos c hΛ) hpRI hqTri
    exact ⟨hqRI,hle.2.trans hp.2⟩
  obtain ⟨Q,hQ,hQT,hQR,hneg,hSQ,hST,hSR,hpast⟩ :=
    riiBc_cut_chart hn hc hΛ hst ht hη hcorner hstrict hcurve d
  let q := bootstrapQII n c Λ T Q Ω r φ φa
  have hcont : ∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ P₀)) := by
    rw [hcl]
    exact bootstrapQII_continuous hn hc hΛ hSol hQ hQT hQR hneg hφa hST hSR hSQ hpast
  have hbs0 : ∀ p ∈ P₀, (1/4)*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M := by
    intro p hp
    have hpDP : p ∈ d.domain ∩ P := ⟨hP₀D hp,hP₀P hp⟩
    have H := hknown p hp
    rw [← her hpDP,← heΩ hpDP]
    exact ⟨by linarith [H.1],H.2⟩
  have hbs1 : ∀ i, ∀ p ∈ d.domain ∩ closure (P \ P₀),
      tauM p = 0 ∨ p ∈ P₀ → q i p ≤ 1 := by
    rw [hcl]
    intro i p hp he
    have hpR := hNR hp.2
    have hlt : p.1 < p.2 := (hcurve p.1 ⟨hpR.1,hpR.2.1⟩).trans_le hpR.2.2.1
    have hp0 : p ∈ P₀ := he.resolve_left (by change p.2-p.1 ≠ 0; linarith)
    have hpC : p ∈ curveC c Λ uIn := by
      have H : p ∈ N ∩ P₀ := ⟨hp.2,hp0⟩
      rw [hCP] at H
      exact H.1
    exact (H0 c hc uIn hu0 T Q Ω r φ φa hDataT
      (fun p hp => hSol.2.2.2.2.2.1 p (Or.inl (hC hp))) p hpC i).trans (by norm_num)
  have hsource {G : Set (ℝ × ℝ)} (hGp : IsBPast (kM uIn t (t+η)) G)
      (hG : G ⊆ d.domain ∩ P) :
      ∀ p ∈ G ∩ regionII c Λ uIn, regionIIBootXi c Λ uIn p.1 p.2 ⊆ G ∩ regionII c Λ uIn :=
    riiBc_natural_source_past hη.le hst.le hcurve hGp (fun p hp => (hG hp).2)
  have hGN {G : Set (ℝ × ℝ)} (hG : G ⊆ d.domain ∩ P) :
      G ∩ regionII c Λ uIn ⊆ d.domain ∩ N := by
    intro p hp
    exact ⟨(hG hp.1).1,hN.symm ▸ ⟨hp.2,(hG hp.1).2⟩⟩
  have hbs2 : ∀ G, IsCompact G → IsBPast (kM uIn t (t+η)) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1/2 := by
    intro G _ hGp _ hG hsub
    rw [hcl] at hsub ⊢
    have H := HI c hc uIn huI T Q (G ∩ regionII c Λ uIn) Ω r φ hSol
      subset_union_left hData hcurve hQ hQT hQR hneg
      ((hGN hG).trans hST) inter_subset_right
      (fun p hp => hSQ (hGN hG hp)) (hsource hGp hG)
      (fun i p hp => hsub i p ⟨hp.1,(hGN hG hp).2⟩)
    exact fun i p hp => H i p ⟨hp.1,hNR hp.2⟩
  have hbs3 : ∀ G, IsCompact G → IsBPast (kM uIn t (t+η)) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ P₀), (1/4)*(p.2-p.1) ≤ d.radius p ∧
        d.lapse p ≤ max M (C * |uIn| ^ (c^2) * |s| ^ (-c^2)) := by
    intro G _ hGp _ hG hsub
    rw [hcl] at hsub ⊢
    have H := HB c hc uIn huB s M hs T Q G Ω r φ φa hSol subset_union_left hData hcurve
      (fun p hp => Or.inr (hG hp)) (fun p hp => (hG hp).2)
      (fun p hp q hq => (hsource hGp hG p hp hq).1)
      (fun p hp => ⟨hsub 2 p ⟨hp.1,(hGN hG hp).2⟩,hsub 3 p ⟨hp.1,(hGN hG hp).2⟩⟩)
      (fun p hp => hknown p ⟨hp.2,(hG hp.1).2.2.2⟩)
    intro p hp
    have hpDP := hG hp.1
    rw [← her hpDP,← heΩ hpDP]
    exact ⟨by linarith [(H p hp.1).1],(H p hp.1).2⟩
  obtain ⟨Ωd,rd,φd,hd⟩ := hdata
  have H := Boot271.gtContBoot_typeM (P₀ := P₀) (P := P) (m := 4)
    (c₀ := 1/4) (c₁ := 1/4) (M₀ := M)
    (M₁ := max M (C * |uIn| ^ (c^2) * |s| ^ (-c^2)))
    hΛ hd d hmax (by norm_num) (by norm_num) hP₀c hP₀ hPc hP hP₀P hP₀D
    q hcont hbs0 hbs1 hbs2 hbs3
  refine ⟨H.1,Q,hQ,hQT,hQR,hneg,?_,?_⟩
  · intro p hp
    exact hSQ ⟨H.1 (hNP hp),hp⟩
  · change ∀ i, ∀ p ∈ N, q i p ≤ 1/2
    intro i p hp
    exact H.2 i p (hcl.symm ▸ hp)

end CriticalCollapse.RiiOwnerA
