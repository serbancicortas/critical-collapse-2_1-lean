module

public import CriticalCollapse.Proofs.CondRIIE1_E.CaseReduction
public import CriticalCollapse.Proofs.CondRIIE1_E.Seam
public import CriticalCollapse.Proofs.CondRIIE1_E.ScalarTransfer
public import CriticalCollapse.Proofs.CondRIIE1_E.BondiChartWeights
public import CriticalCollapse.Proofs.CondRIIE1_E.BondiProfile
public import CriticalCollapse.Proofs.CondRIIE1_E.IncomingScalar
public import CriticalCollapse.Proofs.CondRIIE1_E.BondiFibre
public import CriticalCollapse.Proofs.RrChainB.FirstStripPointwiseGeometry
public import CriticalCollapse.Proofs.EpsChainB.PowerChartRadialJets
public import CriticalCollapse.Proofs.FrontierTRERUN.SourceIndex
public import CriticalCollapse.Proofs.FrontierSIDES.ChartSlabs
public import CriticalCollapse.Proofs.Skel.RIIE1_E
public import CriticalCollapse.Proofs.Skel.RR_64_B2
public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.Skel.RR_F1_S1
public import CriticalCollapse.Proofs.Prio12.FirstStripTestPast
public import CriticalCollapse.Proofs.RrChainC.FirstStripBondiContinuity
public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287
  RrChainC RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open FrontierSIDES FrontierW74 BondiConv2 Gt36
open scoped Topology

set_option autoImplicit false

namespace FirstStrip

theorem riiE1E_union {c Λ uIn eps : ℝ} (he : 0 < eps)
    (hΛ : Λ < 0) (hd : cEps c eps ≠ 0)
    (hS : firstStrip c Λ uIn eps ⊆ kM uIn (uEps eps) (epsilonSeam c Λ eps)) :
    regionIEps uIn (uEps eps) c Λ eps ∪ firstStrip c Λ uIn eps =
      kM uIn (uEps eps) (epsilonSeam c Λ eps) := by
  let t := uEps eps
  let X := epsilonSeam c Λ eps
  have ht : t < 0 := uEps_neg he
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  apply Subset.antisymm
  · apply union_subset ?_ hS
    intro p hp
    have hCurve : vCurveEps c Λ eps p.1 ≤ X :=
      (rr64bW_curveStrictMono hΛ hd).monotoneOn (hp.2.1.trans ht.le) ht.le hp.2.1
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hCurve⟩
  · intro p hp
    rcases le_total p.2 (vCurveEps c Λ eps p.1) with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1,h,hp.2.2.2.trans hX.le⟩,hp.2.2.2⟩

theorem riiE1E_partialV_singleton (p : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    partialV {p} f p = 0 := by
  unfold partialV
  rw [fderivWithin, ite_eq_left (hasFDerivWithinAt_singleton f p)]
  rfl

theorem riiE1E_scale {x C D M : ℝ}
    (h : |x| ≤ C * M) (hCD : C ≤ D) (hM : 0 ≤ M) : |x| ≤ D * M :=
  h.trans (mul_le_mul_of_nonneg_right hCD hM)

theorem joinStripRows {A B C D E F G : Prop}
    (rows : A ∧ B ∧ C ∧ D ∧ E ∧ F) (bondi : G) : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G :=
  ⟨rows.1,rows.2.1,rows.2.2.1,rows.2.2.2.1,rows.2.2.2.2.1,rows.2.2.2.2.2,bondi⟩

noncomputable def chooseStripParameters : FirstStrip.Reduction (Skel.RR_64_B2 → Skel.RR_64_B2_SEAM → Skel.RR_F1_CH → Skel.RR_F1_S1 → Skel.RIIE1_E) := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro nextCase hB2 hSeam hCH hS1 n hn Λ hΛ b1 U1 e1 sides eta sidesEta US eS U2 e2
    have hEta : eta ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2)) := by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hnPos : (0 : ℝ) < n := by linarith only [hnR]
      have hnum : 0 < 6 * (n : ℝ) - 1 := by linarith only [hnR]
      exact ⟨div_pos hnum (by positivity),
        div_le_div_of_nonneg_left hnum.le (by positivity) (by nlinarith [sq_nonneg (n:ℝ)])⟩
    let params := RrChainA.rrP_source hn hΛ hEta.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let L1 := RrChainA.rrF1L1_source hn hΛ
    let UC := min params.choose L1.choose_spec.2.choose
    let eC := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    have hUC : 0 < UC := lt_min params.choose_spec.1 L1.choose_spec.2.choose_spec.1
    have heC : 0 < eC := lt_min cut.choose_spec.1 L1.choose_spec.2.choose_spec.2.choose_spec.1
    obtain ⟨C₂,hC₂,hB2⟩ := hB2 n Λ hn hΛ
    obtain ⟨_,_,hSeam⟩ := hSeam n Λ hn hΛ
    obtain ⟨_,_,hCH⟩ := hCH n Λ hn hΛ
    obtain ⟨Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,hCH⟩ :=
      hCH eta hEta
    obtain ⟨UR,hUR,hUR₁,hRadiusSize⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
    obtain ⟨UW,hUW,KW,hKW,hChartWeights⟩ := riiE1E_bondiChartWeights hn hΛ
    obtain ⟨UI,hUI,eI,heI,hIncoming⟩ := riiE1E_incomingScalar hn hΛ hC
    obtain ⟨UT,hUT,eT,heT,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRerun⟩ :=
      FrontierTRERUN.riiE1Trerun_atSourceIndex hn hΛ
    let lo' := lo/(2*(2:ℝ)^(2*(n:ℝ)))
    have hlo' : 0 < lo' := div_pos hlo (by positivity)
    let κ := min (1/4:ℝ) lo'
    let B' := 2*B*(2:ℝ)^(n:ℝ)
    let Cs := max B' C₂
    obtain ⟨M,hM,hScalarTransfer⟩ := riiE1E_scalarTransfer
      (κ := κ) (C := Cs) (K := KW) (lt_min (by norm_num) hlo')
      (hC₂.trans_le (le_max_right _ _)) hKW
    let A := max M (max 2 (max |Λ| (max hi (C+1))))
    have hAleM : M ≤ A := le_max_left _ _
    have hAle2 : 2 ≤ A := le_max_of_le_right (le_max_left _ _)
    have hAleL : |Λ| ≤ A := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hAlehi : hi ≤ A := le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _)))
    have hAleC : C+1 ≤ A := le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _)))
    obtain ⟨CB,hCB,hTransport⟩ := riiE1E_bondiFibreBounds (hM.trans_le hAleM)
    let C_B := max M CB
    let C₂₃ := max C₂ (max 2 (C+1))
    have hC₂le : C₂ ≤ C₂₃ := le_max_left _ _
    have hTwo : (2:ℝ) ≤ C₂₃ := (le_max_left _ _).trans (le_max_right _ _)
    have hC₂' : C+1 ≤ C₂₃ := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨C₂₃,hC₂.trans_le hC₂le,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,
      C,hC,B,hB,J₀,hJ₀,1,zero_lt_one,?_⟩
    intro _ _
    let U := min b1.choose (min UR (min UW (min UI UT)))
    let e := min b1.choose_spec.2.choose
      (min eI (min eT (min (1/3184:ℝ) (1/(200*(n:ℝ)^2)))))
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hnPos : (0:ℝ) < n := by linarith only [hnR]
    have hU : 0 < U := lt_min b1.choose_spec.1 (lt_min hUR (lt_min hUW (lt_min hUI hUT)))
    have he : 0 < e := lt_min b1.choose_spec.2.choose_spec.1
      (lt_min heI (lt_min heT (lt_min (by norm_num) (by positivity))))
    have heSmall : e ≤ 1/3184 := min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _)))
    refine ⟨C_B,hM.trans_le (le_max_left _ _),min U UC,lt_min hU hUC,min e eC,lt_min he heC,(min_le_left _ _).trans (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))),?_⟩
    intro uIn hu
    have huCommon : -U2 ≤ uIn := (neg_le_neg (min_le_right _ _)).trans hu.1
    have huSelected : -(min U UC) ≤ uIn := (neg_le_neg (min_le_left _ _)).trans hu.1
    have huLocal : -U ≤ uIn := (neg_le_neg (min_le_left _ _)).trans huSelected
    have huChart : uIn ∈ Ico (-(min UC U2)) 0 := by
      exact ⟨neg_le.mpr (le_min (neg_le.mp ((neg_le_neg (min_le_right _ _)).trans huSelected))
        (neg_le.mp huCommon)),hu.2⟩
    have hCut {U' : ℝ} (hle : U ≤ U') : uIn ∈ Ico (-U') 0 :=
      ⟨(neg_le_neg hle).trans huLocal,hu.2⟩
    have huCH := hCut (min_le_left _ _ : U ≤ b1.choose)
    have huR := hCut (min_le_of_right_le (min_le_left _ _) : U ≤ UR)
    have huW := hCut (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)) : U ≤ UW)
    have huI := hCut (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _))) : U ≤ UI)
    have huT := hCut (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_right _ _))) : U ≤ UT)
    have huIn₁ : |uIn| ≤ 1 := by
      rw [abs_of_neg hu.2]
      exact (neg_le.mp huR.1).trans hUR₁
    obtain ⟨C₀,hC₀,hIncoming⟩ := hIncoming uIn huI
    obtain ⟨C_in,hC_in,hUniform⟩ := riiE1E_incomingUniform hu.2 huIn₁ hM hC₀.le
    refine ⟨C_in,hC_in,?_⟩
    intro V0 hV0 Ωb rb φb hBg hBgCenter eps hε c t d a b m β K S I X
    generalize_strip_case nextCase after nextCase

end FirstStrip
end CriticalCollapse.Cond
