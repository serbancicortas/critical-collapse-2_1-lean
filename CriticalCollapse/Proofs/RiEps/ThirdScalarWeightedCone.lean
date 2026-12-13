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
theorem rieBC3_thirdScalarWeighted_onCEps {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let a := uEps eps
      let b := vCurveEps c L eps a
      ∀ S : NonCollapsingSolutionData a b eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn a c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      ∀ v ∈ Icc a b,
        |partialV S.domainEps (partialV S.domainEps (partialV S.domainEps S.phiEps)) (a,v)| ≤ C/(Real.sqrt |a| * Real.sqrt |v| * |v|^2) := by
  obtain ⟨_,_,B,hB,U,hU,hU1,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  refine ⟨B*W+1,by positivity,U,hU,?_⟩
  intro c hc uIn hu eps he a b S hDB hDE hd v hv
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
  have hva : |v| ≤ |a| := by
    rw [abs_of_neg hp0.2,abs_of_neg hp.2.1]
    exact neg_le_neg hp.2.2.1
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
  let A := |a|
  let V := |v|
  let K0 := Real.sqrt A * Real.sqrt V * V^2
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hGar' : |partialV D (partialV D (partialV D (GarfExact.phi c))) p| ≤ 1/K0 := by
    rw [hJet]
    refine hGar.trans_eq ?_
    change A^(-(1:ℝ)/2)*V^(-(5:ℝ)/2) = 1/K0
    rw [show -(5:ℝ)/2 = -(1:ℝ)/2+(-2) by norm_num, Real.rpow_add hvpos,
      show -(1:ℝ)/2 = -(1/2:ℝ) by ring, Real.rpow_neg hapos.le, Real.rpow_neg hvpos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.rpow_neg hvpos.le, Real.rpow_two]
    dsimp [K0]
    ring
  have hGain : A^2*|a/v|^(c^2) ≤ W := by
    have hseg : p ∈ regionIEps uIn a c L eps := hDE ▸ S.coneEps v hv
    have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
    have hgap : 0 ≤ 2-c^2*(c^2+1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
    exact (HW c eps uIn (c^2) hc le_rfl hc1.le he.1 he.2 hu1 p hseg A hapos.le le_rfl).trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) (hcut.trans hU1) hgap))
  have hRem : |partialV D (partialV D (partialV D (fun q => S.phi q-GarfExact.phi c q))) p| ≤ B*W/K0 := by
    change _ ≤ B*A^(c^2+1)*V^(-c^2-2) at H3
    have hfactor : A^(c^2+1)*V^(-c^2-2) = (A^2*|a/v|^(c^2))*(Real.sqrt V/Real.sqrt A)/K0 := by
      have hApos : 0 < A := hapos
      have hVpos : 0 < V := hvpos
      have hAroot : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
      have hVroot : 0 < Real.sqrt V := Real.sqrt_pos.2 hVpos
      have hsquare : (Real.sqrt A)^2 = A := Real.sq_sqrt hApos.le
      rw [show |a/v| = A/V from abs_div _ _,Real.div_rpow hApos.le hVpos.le,
        Real.rpow_add hApos,Real.rpow_one,
        show -c^2-2 = -(c^2+2) by ring,Real.rpow_neg hVpos.le,
        Real.rpow_add hVpos,Real.rpow_two]
      dsimp only [K0]
      field_simp [hApos.ne',hVpos.ne',hAroot.ne',hVroot.ne', (Real.rpow_pos_of_pos hVpos (c^2)).ne']
      ring_nf
      rw [hsquare]
    have hra : Real.sqrt V/Real.sqrt A ≤ 1 :=
      (div_le_one (Real.sqrt_pos.2 hapos)).2 (Real.sqrt_le_sqrt hva)
    calc
      _ ≤ B*(A^(c^2+1)*V^(-c^2-2)) := H3.trans_eq (by ring)
      _ = B*((A^2*|a/v|^(c^2))*(Real.sqrt V/Real.sqrt A))/K0 := by rw [hfactor]; ring
      _ ≤ B*(W*1)/K0 := by gcongr
      _ = _ := by ring
  have hSplit := Ria279.ribC3lapse_third_sub hs.2.1 hs.2.2.2.2.1 (hG.mono hsub) hp
  have hAbs := abs_add_le
    (partialV D (partialV D (partialV D (fun q => S.phi q-GarfExact.phi c q))) p)
    (partialV D (partialV D (partialV D (GarfExact.phi c))) p)
  rw [hSplit,sub_add_cancel] at hAbs
  rw [hSplit] at hRem
  have hBound : |partialV D (partialV D (partialV D S.phi)) p| ≤ (B*W+1)/K0 :=
    calc
      _ ≤ _ := hAbs
      _ ≤ B*W/K0+1/K0 := add_le_add hRem hGar'
      _ = _ := by ring
  have htrace := (rieBC3_outgoing_jets_onCEps S v hv 3 (by decide)).1
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at htrace
  rw [htrace,abs_mul,abs_of_nonneg (by linarith only [he.2] : 0 ≤ 1-eps)]
  rw [← hdEq] at hBound
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he.1])).trans hBound

end CriticalCollapse.RiEps
