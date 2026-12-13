module

public import CriticalCollapse.Proofs.Ria279.OwnerSeven
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.FrontierNC.CharacteristicData
public import CriticalCollapse.Proofs.EpsChainA.DevelopmentInterior
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction

@[expose] public section
namespace CriticalCollapse.FrontierRIE

open Set B0 B0x287 Elem
open scoped ContDiff

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(TeX 2351–2352). On the actual cone of every `C²` development of the
prescribed area datum, the source-normalized incoming radius derivative
equals the radius-wave integral and has a uniform quadratic error. -/
theorem duREpsilonInterior (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) (0:ℝ), ∀ V0 ∈ Ioc (0:ℝ) Vstar, ∃ epsCap > 0,
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    (∀ p ∈ regionExt uIn V0,
      kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2)) →
    ∀ eps ∈ Ioo (0:ℝ) epsCap,
      let a := uEps eps
      let b := b0vC n Λ a
      let J := Icc (b0VGamma n a) V0
      let RI := CriticalCollapse.regionI (b0c n) Λ uIn
      let rI := fun p => r (toUV n p)
      let γ := fun v => paperLapse n Ω (a,v) / partialV RI rI (a,v)
      ∃ R ψ : ℝ → ℝ,
        ContDiffOn ℝ 4 R J ∧
        (∀ V ∈ J, 0 < derivWithin R J V) ∧ R (b0VGamma n a) = 0 ∧
        EqOn R (fun V => r (a,V)) J ∧
        0 < R V0 ∧ ContDiffOn ℝ 3 ψ (Icc 0 (R V0)) ∧
        (∀ V ∈ J, ψ (R V) = (1-eps)*φ (a,V)) ∧
        (∀ other : ℝ → ℝ, (∀ V ∈ J, other (R V) = (1-eps)*φ (a,V)) →
          EqOn other ψ (Icc 0 (R V0))) ∧
        ∀ (D : Set (ℝ × ℝ)) (OE rE φE : ℝ × ℝ → ℝ),
          IsDevelopment 2 Λ (R V0) ψ D OE rE φE →
          let F := fun v => 2*rI (a,v)
          let DS := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ (F p.1,F p.2) ∈ D}
          let rS := fun p : ℝ × ℝ => rE (F p.1,F p.2)
          ∀ v ∈ Icc a b,
            partialU DS rS (a,v) = -1/2 +
              (∫ t in a..v, Λ/2*(2:ℝ)^(eps*(2-eps))*(γ t)^((1-eps)^2)*
                rI (a,t)*partialV RI rI (a,t)) ∧
            |partialU DS rS (a,v)+1/2| ≤ C*|a|^2 := by
  let c := b0c n
  have hc := b0c_sq_eq n hn
  have hcpos := b0Par_c_pos n hn
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  obtain ⟨UR,hUR,_,_,HR⟩ := Ria279.mainPropositionRegionI Λ hΛ c (by linarith only [hc₀]) hc₁
  obtain ⟨UI,hUI,C,hC,HI⟩ :=
    EpsChainA.futureNonCollapsingProposition_duREpsilonInterior_development n hn Λ hΛ
  obtain ⟨UN,hUN,VN,hVN,HN⟩ := FrontierNC.nonCollapsingDataOnUEpsilonDefinition n hn Λ hΛ
  obtain ⟨UG,hUG,_,HG⟩ := EpsChainA.nonCollapsingData_canonicalCone n hn Λ hΛ
  let U := min UR (min UI (min UN UG))
  let Vstar := min VN 1
  refine ⟨C,hC,U,lt_min hUR (lt_min hUI (lt_min hUN hUG)),
    Vstar,lt_min hVN one_pos,?_⟩
  intro uIn hu V0 hV
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ioo (-T) 0 :=
    ⟨(neg_le_neg h).trans_lt hu.1,hu.2⟩
  have hVn : V0 ∈ Ioc 0 VN := ⟨hV.1,hV.2.trans (min_le_left _ _)⟩
  have hV1 : V0 ∈ Ioc 0 1 := ⟨hV.1,hV.2.trans (min_le_right _ _)⟩
  obtain ⟨eN,heN,HNc⟩ := HN uIn (liftU (by simp [U,min_le_iff])) V0 hVn
  obtain ⟨eG,heG,HGc⟩ := HG uIn (liftU (by simp [U,min_le_iff])) V0 hV1
  let e := min eN (min eG 1)
  refine ⟨e,lt_min heN (lt_min heG one_pos),?_⟩
  intro Ω r φ hB hE eps he a b J RI rI γ
  have heN' : eps ∈ Ioo 0 eN := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heG' : eps ∈ Ioo 0 eG := ⟨he.1,he.2.trans_le (by simp [e,min_le_iff])⟩
  have he1 : eps ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2.le.trans (by simp [e,min_le_iff])⟩
  obtain ⟨haIn,ha,_,_,hab,hb,hLVC,hVC,_,_⟩ := HGc eps heG'
  obtain ⟨_,_,O,OB,R,P,G,ψ,_,_,_,_,_,_,_,_,_,_,_,_,_,hR,_,_,hRp,_,hR0,hMinus,_,hPlus,
    hTop,hψ,hψTrace,hψUnique,_⟩ := HNc Ω r φ hB hE eps heN'
  let L := b0VGamma n a
  let VC := b0VC n Λ a
  have hn1 : 1 ≤ n := by omega
  have hLR : L < V0 := (hLVC.trans hVC).trans hV.1
  have hEqR : EqOn R (fun V => r (a,V)) J := by
    intro V hVj
    by_cases hVneg : V < 0
    · have h := (hMinus V ⟨hVj.1,hVneg⟩).1
      simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hVneg] using h
    · exact (hPlus V ⟨hVC.le.trans (le_of_not_gt hVneg),hVj.2⟩).1
  have hEqP : ∀ V ∈ J, P V = (1-eps)*φ (a,V) := by
    intro V hVj
    by_cases hVneg : V < 0
    · have h := (hMinus V ⟨hVj.1,hVneg⟩).2.1
      simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hVneg] using h
    · exact (hPlus V ⟨hVC.le.trans (le_of_not_gt hVneg),hVj.2⟩).2.1
  refine ⟨R,ψ,hR,hRp,hR0,hEqR,hTop,hψ,fun V hVj => (hψTrace V hVj).trans (hEqP V hVj),
    fun other hOther => hψUnique other (fun V hVj => (hOther V hVj).trans (hEqP V hVj).symm),?_⟩
  intro D OE rE φE hDev F DS rS
  let φI := fun p => φ (toUV n p)
  let OI := paperLapse n Ω
  obtain ⟨hPaper,hDV,hMass⟩ := Prio9.bn06_backgroundChart hn hu.2 hV.1 hB.1
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV.1 hB
  have hPaper₂ := GtMisc.gt19_solution_two hPaper
  have hCentre : HasCenterData (b0D uIn) (phiCenterLog c) OI rI φI :=
    Prio9.bn06_backgroundCentreData hPaper₂
      (fun t ht => (hB.2.2 t ht).1)
      (fun t ht => (hDV (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.2.2)
      (fun t ht => (hMass (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.1)
      (fun t ht => (hB.2.2 t ht).2.2.1)
      (fun p hp => (hMono p hp).2.2)
  have hIeq := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : RI ⊆ b0D uIn := by
    intro p hp
    change p ∈ CriticalCollapse.regionI (b0c n) Λ uIn at hp
    rw [← hIeq] at hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  obtain ⟨_W,_Q,_P,hReference,_,_,_⟩ :=
    HR uIn ⟨(liftU (min_le_left _ _)).1.le,hu.2⟩
  have hUnique : UniqueDiffOn ℝ RI := (hReference 2 le_rfl).2.1
  have hSolI := Model2.isDoubleNullSolution_mono hPaper₂ hSub hUnique
  have hCentreI := RiiOwnerB.centerData_restrict hPaper₂ hUnique hSub hCentre
  have hSeg (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ RI := by
    change (a,v) ∈ CriticalCollapse.regionI (b0c n) Λ uIn
    rw [← hIeq]
    exact ⟨haIn.le,ha,hv.1,hv.2⟩
  have hRpos (v : ℝ) (hv : v ∈ Icc a b) : 0 < partialV RI rI (a,v) := by
    rw [Model2.partialV_subset hSub hUnique (hSeg v hv)
      (hPaper₂.2.2.2.1.differentiableOn (by norm_num) _ (hSub (hSeg v hv)))]
    exact (by norm_num : (0:ℝ) < 1/2).trans_le (hMono (a,v) (hSub (hSeg v hv))).2.1
  have hLabel (v : ℝ) (hv : v ∈ Icc a b) : b0Vchart n v ∈ J :=
    ⟨(b0Vchart_le_iff hn1 ha (hv.2.trans_lt hb)).2 hv.1,
      (b0Vchart_neg (hv.2.trans_lt hb)).le.trans hV.1.le⟩
  have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hR.continuousOn hRp
  have hData (v : ℝ) (hv : v ∈ Icc a b) :
      rI (a,v) ∈ Icc 0 (R V0) ∧ ψ (rI (a,v)) = (1-eps)*φI (a,v) := by
    have ht := hLabel v hv
    have hh := hEqR ht
    change R (b0Vchart n v) = rI (a,v) at hh
    rw [← hh]
    exact ⟨⟨hR0 ▸ hm.monotoneOn (left_mem_Icc.mpr hLR.le) ht ht.1,
      hm.monotoneOn ht (right_mem_Icc.mpr hLR.le) ht.2⟩,
      (hψTrace _ ht).trans (hEqP _ ht)⟩
  obtain ⟨_,_,hRadius⟩ := HI c hcpos hc
    uIn ⟨(liftU (by simp [U,min_le_iff])).1.le,hu.2⟩
    OI rI φI hSolI hCentreI eps he1 a b hab hSeg hRpos (R V0) ψ hData
    D OE rE φE hDev
  exact fun v hv => (hRadius v hv).2

end CriticalCollapse.FrontierRIE
