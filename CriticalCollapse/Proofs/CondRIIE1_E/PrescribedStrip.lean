module

public import CriticalCollapse.Proofs.CondRIIE1_E.StripParameters

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287
  RrChainC RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open FrontierSIDES FrontierW74 BondiConv2 Gt36
open scoped Topology

set_option autoImplicit false

namespace FirstStrip

noncomputable def chooseStripDevelopment : FirstStrip.Reduction (chooseStripParameters.obligation) := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro nextCase
    intro_strip_case
    have hepsCut := hε.2.trans_le (min_le_left _ _)
    have hepsTime := hε.2.trans_le (min_le_right _ _)
    have hepsSelected := hepsCut.trans_le (min_le_left _ _)
    have hεLocal : eps < min e (eps1 uIn) :=
      lt_min (hepsSelected.trans_le (min_le_left _ _)) hepsTime
    have hεChart : eps ∈ Ioo (0:ℝ) (min (min eC e2) (eps1 uIn)) :=
      ⟨hε.1,lt_min (lt_min (hepsSelected.trans_le (min_le_right _ _))
        (hepsCut.trans_le (min_le_right _ _))) hepsTime⟩
    have hEps {e' : ℝ} (hle : e ≤ e') : eps ∈ Ioo (0:ℝ) (min e' (eps1 uIn)) :=
      ⟨hε.1,hεLocal.trans_le (min_le_min_right _ hle)⟩
    have hεCH := hEps (min_le_left _ _ : e ≤ b1.choose_spec.2.choose)
    have hεI := hEps (min_le_of_right_le (min_le_left _ _) : e ≤ eI)
    have hεT := hEps (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)) : e ≤ eT)
    have hεW : eps ∈ Ioo (0:ℝ) (1/3184) :=
      ⟨hε.1,hεLocal.trans_le ((min_le_left _ _).trans heSmall)⟩
    have hIndex := (hRerun uIn huT V0 hV0 Ωb rb φb hBg hBgCenter eps hεT).1
    have hm : (7/2:ℝ) ≤ m := by
      change (n:ℝ)-0.02 ≤ m at hIndex
      linarith only [hIndex,hnR]
    have hε16 : eps ≤ 1/16 := (hεCH.2.le.trans (min_le_left _ _)).trans
      b1.choose_spec.2.choose_spec.2.1
    obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
    have hShift := rrP_parameterShifts hc0 hc1 hε.1.le hε16
    have ha0 : 3/4 ≤ a := hShift.2.2.2.1.le
    have ha1 : a < 1 := hShift.2.2.2.2.1.trans_lt hc1
    have hb : 0 < b := sub_pos.mpr ha1
    have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
    have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha0)
    have ht : t < 0 := uEps_neg hε.1
    have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
    obtain ⟨η,XL,Ωm,rm,φm,hMixed,dev,hMax,hUniqueI,hID,hCentre,hData,hKD,hSD,
      hSolS,hSolT,hEnergy,hRadius,hMetric,hFirst,source,z,hz,hDom,hDomEps,hΩ,hr,hφ,
      hH,hMap,hUniqueHat,hEnd,hHBounds,hCorrected,hCHHigher⟩ :=
      hCH uIn huChart V0 hV0 Ωb rb φb hBg hBgCenter eps hεChart
    have hut : uIn < t := hMixed.u_lt
    have htX : t < X := source.hab
    have hSolU : IsDoubleNullSolution 2 Λ (I ∪ S) dev.lapse dev.radius dev.scalar := by
      rw [riiE1E_union hε.1 hΛ hd (fun p hp => dev.sub (hSD hp))]
      apply Model2.isDoubleNullSolution_mono (gtContU_solution_two dev.solution) hKD
      exact rr64b1_mixedPast_uniqueDiff hut (hut.trans htX)
    clear hCHHigher hCH hRerun hShift hIndex
    generalize_strip_case nextCase after nextCase

noncomputable def chooseStripCharts : FirstStrip.Reduction chooseStripDevelopment.obligation := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro nextCase
    intro_strip_case
    have hReg := riiE1E_powerRegularity (uIn := uIn) hΛ hε.1 hd ha1
    refine ⟨hReg.1,hReg.2,η,XL,Ωm,rm,φm,hMixed,dev,hMax,?_⟩
    intro D Ω r φ F T VC uC Q w θ φC Φ ψ f g R L γ
    refine ⟨hUniqueI,hID,hCentre,hData,hKD,hSD,hSolU,hSolS,hSolT,hEnergy,hRadius,hMetric,hFirst,
      source,z,hz,?_⟩
    intro Vend J H₀ H χ Fhat That inv wHat rHat φHat LHat ψHat fHat gHat clean
    refine ⟨hDom,hDomEps,hΩ,hr,hφ,hH,hMap,hUniqueHat,hEnd,hHBounds,?_,?_,?_⟩
    · intro q hq
      obtain ⟨hEnergyV,hEnergyU,hRadiusValue,hRadiusU,hGamma,hRadiusV,hLapse,hPhiU,hPhiV,
        hPhiUV,hLapseU,hRadiusUU,hLapseV,hClean,_⟩ := hCorrected q hq
      exact ⟨hEnergyV,hEnergyU,hRadiusValue,hRadiusU,hGamma,hRadiusV,hLapse,hPhiU,hPhiV,
        hPhiUV,hLapseU,hRadiusUU,hLapseV,hClean⟩
    · intro q hq _
      exact (hCorrected q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · intro seam left right leftOpen rightOpen logHat logPower scalar g' j Q' dV
        radius₂ scalar₂ scalarMixed lapseMixed₁ radiusMixed₁ radiusMixed₂ lapseMixed₂
        c23 closedRows openRows
      generalize_strip_case nextCase after nextCase


end FirstStrip
end CriticalCollapse.Cond
