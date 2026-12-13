module

public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_in_particular_family
public import CriticalCollapse.Proofs.Skel.BN_REG

import CriticalCollapse.Proofs.BdSmall2.BdSmall
import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition_in_particular_family.Main
import CriticalCollapse.Proofs.CondBN_REG.Main
import CriticalCollapse.Proofs.FrontierSEG10.Main
import CriticalCollapse.Proofs.FrontierSEG11.Main
import CriticalCollapse.Proofs.FrontierW75.MassApplication
import CriticalCollapse.Proofs.NonColl.ExistenceSingleSolutionSource
import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_existence_single_solution

@[expose] public section

namespace CriticalCollapse.FrontierSEG12

open NonColl Set B0 B0x287 BnChainA CentreExt DoubleNull Elem Geom Gcc258 LocRi191 NCData

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(Proposition 6.2, BNASM-CLOSE §6.1). The exact-interface proof checked in
69-SkelBatchY8_2 retains the centre-chart identity and the audited cutoffs. -/
private theorem existenceSingleSolution :
    CriticalCollapse.Skel.P_main_noncollapsing_proposition_existence_single_solution := by
  intro n hn Λ κ Cbg hΛ hκ hCbg η hη
  let c := b0c n
  have hc : 0 < c := Elem.b0Par_c_pos n hn
  have hn₁ : 1 ≤ n := by omega
  let A := (curveCoeffEps c Λ 0)^(-(1/(c^2+1)))
  have hA : 0 < A := by
    have haΛ := abs_pos.mpr hΛ.ne
    dsimp [A,curveCoeffEps]
    positivity
  obtain ⟨U,Vstar,hU,hVstar,hCone⟩ :=
    nonCollapsingDataDefinition_wholeConeDevelopment_onSource n hn Λ κ hΛ hκ
  refine ⟨min (min U (A/2)) (1/2),Vstar,lt_min (lt_min hU (by positivity)) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),hVstar,?_⟩
  intro a V₀ haU ha hV₀ hV Ω₂ rbg φbg hs hExpansion hΩupper Vsharp hsharp hcutoff hBNASMB2
  have haU₀ := haU.trans (min_le_left _ _)
  obtain ⟨εCone,hεCone,hCone⟩ :=
    hCone a V₀ (haU₀.trans (min_le_left _ _)) ha hV₀ hV Ω₂ rbg φbg hs hExpansion
  have haA : |a| < A := (haU₀.trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨εCurve,hεCurve,hCurve⟩ := exists_smallEps_orderCutoff hΛ hc.ne' haA
  obtain ⟨εB,hεB,hB⟩ := hBNASMB2
  obtain ⟨hsPaper,hCentre⟩ := nonCollapsingDataDefinition_smoothPaperBackground hn hΛ ha hV₀ hs
  obtain ⟨δ, hδ, _, hDecay⟩ := BdSmall2.bdSmall_existsCutoff (M := 1) hη.1 le_rfl
  have hAbs : |a| < 1 := haU.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hEps1 : 0 < eps1 a := by
    unfold eps1
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr ha.ne)).mpr (by simpa using hAbs)))
  let E := min (1 / (200 * (n : ℝ)^2)) (eps1 a)
  have hE : 0 < E := lt_min (by positivity) hEps1
  refine ⟨min (min εCone (min εCurve (min εB 1))) (min δ E),
    lt_min (lt_min hεCone (lt_min hεCurve (lt_min hεB one_pos))) (lt_min hδ hE),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro ε hε' t c' L₀ oldCut
  have hε : ε ∈ Ioo 0 (min εCone (min εCurve (min εB 1))) :=
    ⟨hε'.1,hε'.2.trans_le (min_le_left _ _)⟩
  have hεDecay : ε ≤ δ :=
    hε'.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨?_,?_⟩
  · simpa [t] using hDecay ε hε'.1 hεDecay
  simp only [mem_Ioo,lt_min_iff] at hε
  have hε₁ := hε.2.2.2.2
  have ht : t < 0 := uEps_neg hε.1
  have hSmall := (hCurve ε hε.1 hε.2.2.1).2
  let VC := b0VC n Λ t
  obtain ⟨K,J,O,OB,G,XL,hat,htb,hb,hbX,hK,hKe,hChart,_,_,_,_,_,_,_,_,_,_,_,_,hScale,
    hXL,hrXL,hRay,_,hConeSlope,hNear,hL₀,hWhole,_,d,hMax,_,_,_,_,hTrace,_⟩ :=
    hCone ε ⟨hε.1,hε.2.1⟩
  have hStrict : StrictMono K := strictMono_of_deriv_pos fun V => by
    rw [(hK V).1.deriv]
    exact (hK V).2
  have hLt : L₀ < V₀ := (b0Vchart_neg ht).trans hV₀
  have hLmem : L₀ ∈ Icc L₀ V₀ := ⟨le_rfl,hLt.le⟩
  have hImage := hChart.mapsTo hLmem
  have htMem : t ∈ Icc t (K V₀) := ⟨le_rfl,hImage.1.trans hImage.2⟩
  have hInv := hChart.mapsTo_inv htMem
  have hKt : K L₀ = t :=
    le_antisymm ((hStrict.monotone hInv.1).trans_eq (hChart.rightInvOn htMem)) hImage.1
  have hLC : L₀ < VC := hStrict.lt_iff_lt.mp (hKt ▸ htb)
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hp (V : ℝ) (hV : V ∈ Icc 0 V₀) : (t,V) ∈ regionExt a V₀ :=
    ⟨hat.le,ht,hV.1,hV.2⟩
  have hΩ := hs.1.2.2.1.mono hSub
  have hr := hs.1.2.2.2.1.mono hSub
  have hΩpos (V : ℝ) (hV : V ∈ Icc 0 V₀) :=
    hs.1.2.2.2.2.2.1 (t,V) (hSub (hp V hV))
  have hrpos (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      0 < partialV (regionExt a V₀) rbg (t,V) :=
    (mul_pos (by positivity : 0 < κ/4)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)).trans_le (hExpansion _ (hp V hV))
  have hWidth := bn10_physicalCutWidth (n := n) ⟨hat.le,ht⟩ hε.1 hε₁.le hV₀
    hsharp (by positivity : 0 < κ/4) hCbg
    (by rwa [show 2 * (κ / 4) / Cbg = κ / (2 * Cbg) by
      field_simp [hCbg.ne']; ring])
    hΩ hr hΩpos (fun V hV => hΩupper _ (hp V hV)) (fun V hV => hExpansion _ (hp V hV))
  obtain ⟨hOldCut,_,_,_,_⟩ := bn10_cutInWholeConeChart ⟨hat.le,ht⟩ hV₀ hΩ hr
    hΩpos hrpos hChart.strictMonoOn hKt hsharp hWidth
  have hSubT : centreTriangle a (K VC) ⊆ b0D a := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.trans_lt hb⟩
  have hUD := uniqueDiffOn_centreTriangle (hat.trans htb)
  have hsT (k : ℕ) (hk : 2 ≤ k) :=
    Model2.isDoubleNullSolution_mono (hsPaper k hk) hSubT hUD
  have hcT := LocRi191.hasCenterData_restrict (hsPaper 2 (by norm_num)) hCentre hSubT hUD
  have hSize := hB ε ⟨hε.1,hε.2.2.2.1⟩ K J XL hK hKe hChart hXL hrXL hRay hConeSlope hL₀
    (fun V hV => ⟨(hWhole V hV).1,(hWhole V hV).2.2⟩) (by
      intro V hV
      have hV' : V ∈ Icc L₀ V₀ := ⟨(b0Vchart_neg ht).le.trans hV.1,hV.2⟩
      rw [(hWhole V hV').2.1]
      exact hScale V hV)
  have hFull := mainNoncollapsingProposition_prescribedFullWidth_of_inputs (n := n) hn₁
    hat ht hV₀ hΛ hc.ne' hε.1 hε₁ hLC htb hb hbX.le hK hKe
    ⟨hOldCut.1.le,hOldCut.2.le⟩ hSmall hsT hcT hXL hrXL hRay hConeSlope
    (fun _ hv => (hNear _ hv).1) (fun _ hv => (hNear _ hv).2.2) hL₀ (by
      intro m hm δc aN hδc haN hN
      obtain ⟨M,hMain,hExterior⟩ := hSize m hm δc aN hδc haN hN
      exact ⟨M,hMain,fun p hp => hExterior p hp.1⟩) d hMax
  refine ⟨K,J,XL,hat,ht,hOldCut,hChart,hK,hKe,d,hMax,⟨?_,?_⟩,hFull⟩
  · intro V hV
    obtain ⟨_,hr',hφ'⟩ := hTrace (K V) (hChart.mapsTo hV)
    exact ⟨hr'.trans (hWhole V hV).1,hφ'.trans (hWhole V hV).2.2⟩
  · intro V hV
    have hV' : V ∈ Icc L₀ V₀ := ⟨(b0Vchart_neg ht).le.trans hV.1,hV.2⟩
    rw [(hTrace (K V) (hChart.mapsTo hV')).1,(hWhole V hV').2.1]
    exact hScale V hV

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(Proposition 6.2, TeX L.2398–2402). The BN-05e comparison and the BN-10
radial cutoff concern the same prescribed members. Their induced data
converge on the common cone at the standing coefficient and their
maximal developments have the full triangle and a regular centre. -/
theorem mainNoncollapsingProposition_inParticularFamily :
    CriticalCollapse.Skel.P_main_noncollapsing_proposition_in_particular_family :=
  Cond.P_main_noncollapsing_proposition_in_particular_family_of_skel
    (h_BN_05e := FrontierSEG10.bn05e)
    (h_BN_10 := FrontierSEG10.bn10)
    (h_BN_13 := FrontierSEG11.bn13)
    (h_P_main_noncollapsing_proposition_convergence_on_c_in :=
      FrontierSEG11.mainNoncollapsingProposition_convergenceOnCIn)
    (h_P_main_noncollapsing_proposition_existence_single_solution := existenceSingleSolution)

/-- Graph node BN-REG (BRANCH-NEGATIVE, BN-20). The nonpositive family is
uniformly bounded in classical C³ and continuous in classical C² on its parameter interval. -/
theorem bnReg : CriticalCollapse.Skel.BN_REG :=
  Cond.BN_REG_of_skel FrontierSEG11.bn14 FrontierSEG11.bn15 FrontierSEG11.bn16
    FrontierSEG11.bn19 FrontierSEG11.bnDef

end CriticalCollapse.FrontierSEG12
