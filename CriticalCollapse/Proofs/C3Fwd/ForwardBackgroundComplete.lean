module

public import CriticalCollapse.Proofs.C3Fwd.MassGapApplication
public import CriticalCollapse.Proofs.C3Fwd.RegionIIForSourceRows
public import CriticalCollapse.Proofs.C3Fwd.RegionIITraceOnCone
public import CriticalCollapse.Proofs.C3Fwd.ExteriorForSourceRows
public import CriticalCollapse.Proofs.C3Fwd.AreaOnSourceCone

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 B0x287 Elem CextO MeasureTheory
open scoped ENNReal

/-- Graph nodes H4-AREA and C3-FWD#maximal-c2-is-T
(H4-CHECK L250–273, C3-FUTURE-CENTRE L466). The complete area
data estimates and the mass gap apply on the same source background
and cutoff. Every maximal C2 development of the selected data fills
the closed triangle. -/
theorem h4Area_and_maximalC2_on_landed_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      ∃ εMG > 0, ∀ εfam ≤ εMG, ∀ ε ∈ Ioo 0 εfam,
        let R := forwardRadius r V0 ε
        let d := forwardDatum n r φ V0 ε
        let J := Icc 0 R
        0 < R ∧
        MemIntervalW4p 2 R d ∧
        (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun ρ => (1+ρ^2)^j*(iteratedDerivWithin j d J ρ)^2*ρ) J) ∧
        (ContDiffOn ℝ 3 d J ∧ ∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
          |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
        (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
          |iteratedDerivWithin 4 (fun W => φ (uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
            C*(1+|V|^(-(9/23:ℝ)))) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (r (uEps ε,0))) ∧
        (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
          (ENNReal.ofReal p) (volume.restrict J)) ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ R d D Ω' r' φ' → D = domainOfDependence R := by
  obtain ⟨U,Vstar,κ,C,CI,hU,hVstar,hκ,hC,hCI,hbg⟩ := B0ChainC.b0Bg_source n hn Λ hΛ
  obtain ⟨A,hA,UC,hUC,hCurve⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UG,hUG,B,hB,hTrace⟩ := mgApp_gammaTrace_on_background n hn Λ hΛ A hA
  let CE := max C (C*(κ/2))
  have hCCE : C ≤ CE := le_max_left _ _
  have hKCE : C*(κ/2) ≤ CE := le_max_right _ _
  have hCE : 0 < CE := hC.trans_le hCCE
  let UE := min (1/2) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUE : 0 < UE := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let Ushape := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hUshape : 0 < Ushape := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  obtain ⟨UI,E,hUI,hE,hIntegral⟩ := h4Area_regionIIIntegral_for_source_rows n hn Λ hΛ CI hCI
  obtain ⟨A,hA,hJet⟩ := h4Area_matchingCurveJet n hn Λ hΛ
  let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (b0c n) hc.1 hc.2).2.2.2.2.1
  let UB := min U (min UC (min UG (min UE (Ushape/2))))
  have hUB : 0 < UB :=
    lt_min hU (lt_min hUC (lt_min hUG (lt_min hUE (half_pos hUshape))))
  refine ⟨min UB (min UI (min UF 1)),Vstar,lt_min hUB (lt_min hUI (lt_min hUF zero_lt_one)),
    hVstar,?_⟩
  intro uIn V0 hAll huIn hV0 hVmax
  have hu : |uIn| ≤ UB := hAll.trans (min_le_left _ _)
  have huI : |uIn| ≤ UI := hAll.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huF : uIn ∈ Ico (-UF) 0 := by
    have h := hAll.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith only [h],huIn⟩
  have hSmallOne : |uIn| ≤ 1 := hAll.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have huU : |uIn| ≤ U := hu.trans (min_le_left _ _)
  have hcutC : uIn ∈ Ico (-UC) 0 := by
    have h := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith [h],huIn⟩
  have hcutG : uIn ∈ Ico (-UG) 0 := by
    have h := hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith [h],huIn⟩
  have hsmall : |uIn| ≤ UE := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hshape : |uIn| ≤ Ushape/2 := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hP1 := (b0Par_P1 n hn hΛ huIn).2 (hshape.trans_lt (by linarith only [hUshape]))
  obtain ⟨Ω,r,φ,hsol,_,hExt,hRpos,_,_,hEst⟩ := hbg uIn V0 huU huIn hV0 hVmax
  obtain ⟨hsuv,hcenter⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV0 hsol
  have hcurve := hCurve (b0c n) (b0c_sq_eq n hn) uIn hcutC _ _ _ (hsuv 2 le_rfl) hcenter
  have hpos := MgEndA.mgApp_radiusPositive_of_inputs hn hΛ huIn hV0 hsol hExt
  have htrace := hTrace uIn hcutG V0 hV0 hP1 Ω r φ hsol.1 hpos (hsuv 2 le_rfl) hcenter hcurve
  let D := Ico uIn 0 ×ˢ Icc 0 V0
  have hD : regionExt uIn V0 = D := by
    ext p
    simp only [D,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc,and_assoc]
  have hDP : D ⊆ b0P n uIn V0 :=
    fun p hp => ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hsD := Model2.isDoubleNullSolution_mono hsol.1 hDP
    ((uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0))
  have hRows := hEst.2.2
  rw [hD] at hRows
  have hRows' :
      (∀ p ∈ D,
            CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
            CE⁻¹ * |p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ CE * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j] φ) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j - 1] (partialU D (partialV D φ))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)) ∧
            |r p - -p.1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 2) ∧
            |partialU D r p + 1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 1) ∧
            |partialV D r p - κ / 2 * |p.1| ^ ((b0c n) ^ 2 + 2)| ≤
              CE * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.1| ^ (2 - (b0alpha n))) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV D)^[i] r) p| ≤ CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1) + 1)) ∧
            |partialU D r p| ≤ CE ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV D)^[i - 1] (partialU D (partialV D r))) p| ≤
                CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            CE⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω p ∧ Ω p ≤ CE * |p.1| ^ ((b0c n) ^ 2) ∧
            |partialU D Ω p| ≤ CE * |p.1| ^ ((b0c n) ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j] (fun q => Real.log (Ω q))) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j - 1] (partialU D (partialV D (fun q => Real.log (Ω q))))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1))) := by
    intro p hp
    obtain ⟨p1,p2,pu1,pu2,pv,puv,rerr,ruerr,rvκ,rv,ru,ruv,o1,o2,ou,lv,luv⟩ := hRows p hp
    have hInv : CE⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCCE
    have lower {x y : ℝ} (hx : 0 ≤ x) (hy : C⁻¹*x ≤ y) : CE⁻¹*x ≤ y :=
      (mul_le_mul_of_nonneg_right hInv hx).trans hy
    have upper {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ C*x) : y ≤ CE*x :=
      hy.trans (mul_le_mul_of_nonneg_right hCCE hx)
    have hrLead : 0 ≤ κ/2*|p.1|^(b0c n^2+2) := by positivity
    have hRel : |partialV D r p-κ/2*|p.1|^(b0c n^2+2)| ≤
        CE*(|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) := by
      apply rvκ.trans
      rw [abs_of_nonneg hrLead,show C*((κ/2*|p.1|^(b0c n^2+2))*|p.1|^(2-b0alpha n)) =
        (C*(κ/2))*(|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) by ring]
      exact mul_le_mul_of_nonneg_right hKCE (by positivity)
    refine ⟨lower (abs_nonneg _) p1,upper (abs_nonneg _) p2,lower (by positivity) pu1,
      upper (by positivity) pu2,fun j hj hj' => upper (by positivity) (pv j hj hj'),
      fun j hj hj' => upper (by positivity) (puv j hj hj'),?_,upper (by positivity) ruerr,
      hRel,fun i hi => upper (by positivity) (rv i hi),ru.trans hCCE,
      fun i hi hi' => upper (by positivity) (ruv i hi hi'),lower (by positivity) o1,
      upper (by positivity) o2,upper (by positivity) ou,
      fun j hj hj' => upper (by positivity) (lv j hj hj'),
      fun j hj hj' => upper (by positivity) (luv j hj hj')⟩
    simpa only [neg_div,sub_neg_eq_add] using upper (by positivity) rerr
  have hIn51 := And.intro hsD (And.intro (show ∀ u ∈ Ico uIn 0,
    Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0)
    from fun _ _ => ⟨rfl,rfl,rfl⟩) hRows')
  have hVariation := MgEndA.mgAppMass_gammaPhysicalRelative_of_inputs
    hsol hIn51 hn hκ hCE hsmall hV0
  have hU1 : |uIn| ≤ 1 := (hsmall.trans (min_le_left _ _)).trans (by norm_num)
  have hΓ : ∀ u ∈ Ico uIn 0, 0 < MgEndA.physicalGamma (b0P n uIn V0) Ω r (u,0) := by
    intro u hu
    have hpD : (u,0) ∈ D := ⟨hu,⟨le_rfl,hV0.le⟩⟩
    have hp := hDP hpD
    exact div_pos (hsol.1.2.2.2.2.2.1 _ hp) (hpos _ hp)
  obtain ⟨CG,_,e0,e1,hGamma⟩ :=
    mgApp_gammaExterior_of_trace_and_variation hn hΛ huIn hU1 hV0 hB (by positivity)
      (MgEndA.physicalGamma (b0P n uIn V0) Ω r) hΓ htrace hVariation
  obtain ⟨εMG,hεMG,hgreat,hmass⟩ := MgEndA.mgApp_source_of_inputs hn hΛ huIn hV0 hsol
    hExt e0 e1 hIn51 hGamma SealMG.massGap_finiteCone_proof
  obtain ⟨hsol5,hDpos,hInit⟩ := hJet uIn huF V0 hV0 Ω r φ hsol
  have hsol4 := Trans.isDoubleNullSolution_of_le hsol5 (by norm_num : 2 ≤ 4) (by norm_num)
  have hInt := hIntegral uIn huI huIn Ω r φ hsol4 hDpos hEst.2.1.1
    (fun q hq => ⟨(hEst.2.1.2.1 q hq).1,(hEst.2.1.2.1 q hq).2.1⟩)
  have hRight := h4Area_exteriorFourth_for_source_rows hn huIn hV0 hsol.1
    (fun p hp => ⟨(hRpos.2 p hp).1,(hRpos.2 p hp).2.1⟩) hEst.2.2
  refine ⟨Ω,r,φ,hsol.1,εMG,hεMG,?_⟩
  intro εfam hfam ε hε
  have hεMG' : ε ∈ Ioo 0 εMG := ⟨hε.1,hε.2.trans_le hfam⟩
  obtain ⟨_,_,_,_,hmax⟩ := hmass ε hεMG'
  have hue := uEps_neg hε.1
  have hUe : |uEps ε| < |uIn| := (hgreat.1.2 ε hεMG').1
  have hu : uEps ε ∈ Ico uIn 0 := by
    rw [abs_of_neg hue,abs_of_neg huIn] at hUe
    exact ⟨by linarith only [hUe],hue⟩
  let u := uEps ε
  have hn1 : 1 ≤ n := by omega
  have huU : |u| ≤ 1 := by
    have h := hSmallOne
    rw [abs_of_neg huIn] at h
    rw [abs_of_neg hu.2]
    linarith only [hu.1,h]
  have hUFu : -UF ≤ u := huF.1.trans hu.1
  have hr0 : 0 < r (u,0) :=
    (hRpos.2 (u,0) ⟨hu.1,hu.2,le_rfl,hV0.le⟩).2.2.trans_le
      (hRpos.2 (u,0) ⟨hu.1,hu.2,le_rfl,hV0.le⟩).2.1
  have hLeft := h4Area_regionIIFourth_on_cone hn hΛ hV0 hu huU (hP1 u hu)
    hUF hUFu hA.le hE.le hsol.1 hsol5 hDpos hr0 hInit
    (fun V hV => hInt (u,V) ((reg41_region_iff hn1 hΛ).2 ⟨hu.1,hu.2,hV.1,hV.2⟩))
  have hR : 0 < forwardRadius r V0 ε :=
    hr0.trans_le (hRpos.2 (u,V0) ⟨hu.1,hu.2,hV0.le,le_rfl⟩).1
  have hData := h4Area_transfer_on_source_cone hn hΛ huIn hV0 hε.1 hu (hP1 u hu)
    hsol hExt hLeft (hRight u hu)
  exact ⟨hR,hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.1,
    hData.2.2.2.2.1,hData.2.2.2.2.2,hmax⟩

end CriticalCollapse.C3Fwd
