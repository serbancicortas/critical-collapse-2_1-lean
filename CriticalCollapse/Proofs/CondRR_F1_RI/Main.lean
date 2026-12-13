module

public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.Skel.RR_F1_RI
public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedConeLower
public import CriticalCollapse.Proofs.CondRR_F1_RI.PointwiseRows
public import CriticalCollapse.Proofs.CondRR_F1_RI.NormalizedMatching
public import CriticalCollapse.Proofs.CondRR_F1_RI.RegionIConsumers

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RrChainA Rrx294

set_option autoImplicit false

/-- The Region I consumer table on the common range of RR-P, RR-F1-L1 and RR-64-B2.
The matching-curve readings follow directly on the prescribed fields
from the signed lapse jets and the renormalized chart. -/
theorem RR_F1_RI_of_skel (h_RR_F1_CH : CriticalCollapse.Skel.RR_F1_CH) :
    CriticalCollapse.Skel.RR_F1_RI := by
  unfold CriticalCollapse.Skel.RR_F1_RI
  intro n Λ hn hΛ η hη L1 params cut
  subst cut params L1
  intro hB1 U1 e1 hSides hSidesη US eS U2 e2 U e
  have hηle : η ≤ 1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hnPos : 0 < (n : ℝ) := (by norm_num : (0 : ℝ) < 4).trans_le hnR
    refine hη.2.trans ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith only [hnR, sq_nonneg ((n : ℝ) - 1)]
  let hη₁ : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hηle⟩
  let UI := rrF1RI_timeCutoff hn hΛ hη₁.1
  let eI := rrF1RI_epsilonCutoff hn hΛ hη₁.1
  have hUI : U ≤ rrF1RI_timeCutoff hn hΛ hη.1 := min_le_left _ _
  have heI : e ≤ rrF1RI_epsilonCutoff hn hΛ hη.1 := min_le_left _ _
  clear_value U e
  clear e2 U2 eS US hSidesη hSides e1 U1 hB1
  obtain ⟨K,hK,HK⟩ := rrF1RI_pointwiseRows hn hΛ hη₁
  obtain ⟨A,hA,HA⟩ := rrF1RI_matchingCurveLapseOnInheritedRange hn hΛ hη₁
  obtain ⟨b,hb,Hb⟩ := rrF1RI_coneRadiusLowerOnInheritedRange hn hΛ hη₁
  obtain ⟨hU₁,heCap,heP4,hUL,_,_⟩ := rrF1RI_cutoffBounds hn hΛ hη₁
  change UI ≤ 1 at hU₁
  change eI ≤ 1/16 at heCap
  change eI ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) at heP4
  let C := max K A
  have hKC : K ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  have grow₂ {D x w z : ℝ} (hD : D ≤ C) (hw : 0 ≤ w) (hz : 0 ≤ z) (h : x ≤ D*w*z) :
      x ≤ C*w*z := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hw) hz)
  refine ⟨C,hK.trans_le hKC,b,hb,?_,rrF1RI_uncorrectedLapseSharpness hn hΛ (hUI.trans hUL)⟩
  intro c hc uIn huCommon eps heCommon a z G ce D hDB hDG hdB hdG Ω r φ L H h₁ h₂ h₃ active V ge logΩ
  have hu : uIn ∈ Ico (-(rrF1RI_timeCutoff hn hΛ hη.1)) 0 := ⟨(neg_le_neg hUI).trans huCommon.1, huCommon.2⟩
  have he : eps ∈ Ioo (0 : ℝ) (min (rrF1RI_epsilonCutoff hn hΛ hη.1) (eps1 uIn)) :=
    ⟨heCommon.1, heCommon.2.trans_le (min_le_min_right _ heI)⟩
  change uIn ∈ Ico (-UI) 0 at hu
  change eps ∈ Ioo (0 : ℝ) (min eI (eps1 uIn)) at he
  have he' : eps < eI := he.2.trans_le (min_le_left _ _)
  have he16 : eps ≤ 1/16 := he'.le.trans heCap
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  have hG₀ : G ⊆ GarfExact.D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt
      (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt (uEps_neg he.1)))⟩
  have hs : IsDoubleNullSolution 3 Λ G Ω r φ := hDG ▸ D.solutionEps
  refine ⟨HK C hKC c hc uIn hu eps he D hDB hDG hdB hdG,
    rrF1RI_scalarForcing (ce := ce) hs hG₀, ?_, ?_, ?_,
    rrF1RI_applyOnRange hn hΛ hη₁ Hb c hc uIn hu eps he D hDB hDG hdB⟩
  · have B := rrF1RI_bondiCancellation (G := G) (Ω := Ω) (r := r) (active H)
    exact ⟨B.1,fun f k _ _ => B.2 f k⟩
  · intro m P' v E χ s hs' p l W J K' Lbar LHat lead
    obtain ⟨h₁c,h₂c,h₃c⟩ := rrF1RI_applyOnRange hn hΛ hη₁ HA c hc uIn hu eps he D hDB hDG hdB hdG s hs'
    have hW : 0 ≤ |W| := abs_nonneg _
    have hS : 0 ≤ |s| := abs_nonneg _
    exact ⟨grow₂ hAC (by positivity) (by positivity) h₁c,
      grow₂ hAC (by positivity) (by positivity) h₂c,
      grow₂ hAC (by positivity) (by positivity) h₃c⟩
  · intro W hWB hWG hdW hΩ hr hφ
    exact rrF1RI_commutedOnAdmissibleRange hn hΛ hc hU₁ heCap heP4
      uIn hu eps he W hWB hWG hdW Ω r φ hdG hΩ hr hφ

end CriticalCollapse.Cond
