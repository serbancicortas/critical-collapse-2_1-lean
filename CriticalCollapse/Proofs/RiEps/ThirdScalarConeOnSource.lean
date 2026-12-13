module

public import CriticalCollapse.Proofs.RiEps.BondiBeforeCharacteristicWeights
public import CriticalCollapse.Proofs.RiEps.BondiConeJets
public import CriticalCollapse.Proofs.RrChainB.I2UniformContract

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem RrChainB GarfExact

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the prescribed
characteristic supplies the third outgoing scalar terminal weight
using the enlarged background and the standing scalar trace. -/
theorem rieBC3_thirdScalar_onCEps_fromSource {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let a := uEps eps
      let b := vCurveEps c L eps a
      ∀ S : NonCollapsingSolutionData a b eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      ∀ v ∈ Icc a b,
        |partialV S.domainEps (partialV S.domainEps (partialV S.domainEps S.phiEps)) (a,v)| ≤ C/|v|^3 := by
  obtain ⟨_,_,B,hB,U,hU,hU1,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  refine ⟨B+1,by positivity,U,hU,?_⟩
  intro c hc uIn hu eps he a b S hDB hd v hv
  let D := regionK (c^2) (curveCoeffEps c L 0/4) uIn
  let p := (a,v)
  have hdEq : S.domain = D := hDB
  have hp : p ∈ D := hdEq ▸ S.cone v hv
  have hs : IsDoubleNullSolution 3 L D S.OmegaSq S.radius S.phi := hdEq ▸ S.solution
  have hdD : HasCenterData D (phiCenterLog c) S.OmegaSq S.radius S.phi := hdEq ▸ hd
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have H := HB c (curveCoeffEps c L 0/4) uIn (rr63Dc2I2_backgroundParameter (Λ := L) hn hc)
    hu.2 hcut S.OmegaSq S.radius S.phi (LocRi191.gtContU_solution_two hs) hdD
  have H3 := H.2.2.2.2.1.2.1 p hp
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hsub : D ⊆ D0 := Rij276.regionK_subset_D0 hK
  have hp0 := hsub hp
  have hapos := abs_pos.mpr hp.2.1.ne
  have hvpos := abs_pos.mpr hp0.2.ne
  have hau : |a| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith only [hp.1,hu.1,hU1]
  have hva : |v| ≤ |a| := by
    rw [abs_of_neg hp0.2,abs_of_neg hp.2.1]
    exact neg_le_neg hp.2.2.1
  have hv1 := hva.trans hau
  have hc1 := (RrChainA.rrP_sourceParameterBounds hn hc).2
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,abs_nonneg c,hc1]
  have hG : ContDiffOn ℝ 3 (GarfExact.phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hJet : ((partialV D)^[3]) (GarfExact.phi c) p =
      ((partialV D0)^[3]) (GarfExact.phi c) p := by
    rw [C3Fwd.p53gConv_normal_eq_frechet_jet hs.2.1 3 (hG.mono hsub) hp,
      C3Fwd.p53gConv_normal_eq_frechet_jet garfExact_uniqueDiff 3 hG hp0]
    rw [iteratedFDerivWithin_subset hsub hs.2.1 garfExact_uniqueDiff hG hp]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hJet
  have hGar := (GarfEight.garfEight_sourceBounds c hcabs hp0).2.2.2.2.2.1
  have hGar' : |partialV D (partialV D (partialV D (GarfExact.phi c))) p| ≤ 1/|v|^3 := by
    rw [hJet]
    calc
      _ ≤ |a|^(-(1:ℝ)/2)*|v|^(-(5:ℝ)/2) := hGar
      _ ≤ |v|^(-(1:ℝ)/2)*|v|^(-(5:ℝ)/2) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hvpos hva (by norm_num)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hvpos]
        norm_num [Real.rpow_neg,Real.rpow_natCast,one_div,p]
  have hRem : |partialV D (partialV D (partialV D (fun q => S.phi q-GarfExact.phi c q))) p| ≤ B/|v|^3 := by
    change _ ≤ B*|a|^(c^2+1)*|v|^(-c^2-2) at H3
    have hpow : |a|^(c^2+1) ≤ 1 := Real.rpow_le_one hapos.le hau (by positivity)
    have hvpow : |v|^(-c^2-2) ≤ 1/|v|^3 := by
      have h := Real.rpow_le_rpow_of_exponent_ge hvpos hv1 (show -(3:ℝ) ≤ -c^2-2 by linarith only [hc1])
      rw [Real.rpow_neg hvpos.le,show |v|^(3:ℝ) = |v|^(3:ℕ) from Real.rpow_natCast _ _] at h
      simpa only [one_div] using h
    exact H3.trans ((by gcongr : B*|a|^(c^2+1)*|v|^(-c^2-2) ≤ B*1*(1/|v|^3)).trans_eq (by ring))
  have hSplit := Ria279.ribC3lapse_third_sub hs.2.1 hs.2.2.2.2.1 (hG.mono hsub) hp
  have hAbs := abs_add_le
    (partialV D (partialV D (partialV D (fun q => S.phi q-GarfExact.phi c q))) p)
    (partialV D (partialV D (partialV D (GarfExact.phi c))) p)
  rw [hSplit,sub_add_cancel] at hAbs
  rw [hSplit] at hRem
  have hBound : |partialV D (partialV D (partialV D S.phi)) p| ≤ (B+1)/|v|^3 :=
    calc
      _ ≤ _ := hAbs
      _ ≤ B/|v|^3+1/|v|^3 := add_le_add hRem hGar'
      _ = _ := by ring
  have htrace := (rieBC3_outgoing_jets_onCEps S v hv 3 (by decide)).1
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at htrace
  rw [htrace,abs_mul,abs_of_nonneg (by linarith only [he.2] : 0 ≤ 1-eps)]
  rw [← hdEq] at hBound
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he.1])).trans hBound

end CriticalCollapse.RiEps
