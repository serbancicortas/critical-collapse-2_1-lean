module

public import CriticalCollapse.Proofs.RrChainB.MixedRadiusIntegration
public import CriticalCollapse.Proofs.RrChainB.RadiusDifferenceBoundary
public import CriticalCollapse.Proofs.RrChainB.SourceEnergyGeometry
public import CriticalCollapse.Proofs.RrChainB.ShiftedEnergyWeight
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull RiEps NCData GammaCe Elem Ri211

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 sections 2.4--2.6): the
actual mixed-radius bound supplies the full geometry and the cubic
coefficient needed by the improved energy and first scalar jets. Radius
comparison follows from transport, and both first radius differences
are integrated from their proved centre/cone boundary values. No
R63B-5 quotient or separate radius-comparison premise is used. This
analytic implication leaves its displayed mixed bound to be supplied. -/
theorem rr63Dc2I2_sourceRadiusFromMixed {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (K theta : ℝ) (hK : 0 ≤ K) (ht : 0 < theta)
    (htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1) :
    ∃ B ≥ 1, ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let X := fun q : ℝ × ℝ => |q.1/q.2|^(c^2+theta)
      (∀ q ∈ D, |partialU D (partialV D (radiusDifference S.radius S.radiusEps)) q| ≤
        K*eps*S.radius q*X q) →
      ∀ p ∈ D,
        0 ≤ S.radius p ∧ S.radius p/3 ≤ S.radiusEps p ∧
        (p.2-p.1)/4 ≤ S.radius p ∧
        1/4 ≤ partialV D S.radiusEps p ∧ partialV D S.radiusEps p ≤ 3/4 ∧
        1/4 ≤ -partialU D S.radiusEps p ∧ -partialU D S.radiusEps p ≤ 3/4 ∧
        |partialV D (radiusDifference S.radius S.radiusEps) p| ≤ 4*K*eps*(S.radius p)^2*X p ∧
        |partialU D (radiusDifference S.radius S.radiusEps) p| ≤ 4*K*eps*(S.radius p)^2*X p ∧
        (p.1 < p.2 →
          (|partialV D S.radiusEps p-1/2|+|partialU D S.radiusEps p+1/2|)/S.radiusEps p ≤
            (6*B+24*K)*S.radius p*X p) := by
  obtain ⟨C0,hC0,BG,hBG,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨CS,hCS,HS⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let B := BG+1
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hBG]
  have hBB : BG ≤ B := by dsimp [B]; linarith
  have hB0 : 0 ≤ B := by linarith only [hB]
  let d := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := div_nonneg (by linarith only [hnR]) (by positivity)
  have htau : 0 < 2-(d+theta)*(d+theta+1) := by
    have hx : d+theta < 1 := htop
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < d+theta+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow
    (2*(B+4*K)*CS) (2-(d+theta)*(d+theta+1)) (by positivity) htau
  let U := min UB (min UO UA)
  let eB := min (1/16 : ℝ) (1/(16*(1+|Real.log (|L|)/Real.log 4|)))
  refine ⟨B,hB,U,lt_min hUB (lt_min hUO.1 hUA),eB,lt_min (by norm_num) (by positivity),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D X hmixed p hp
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have huB : |uIn| ≤ UB := hcut.trans (min_le_left _ _)
  have huO : uIn ∈ Ico (-UO) 0 :=
    ⟨by linarith only [hu.1,(min_le_right UB (min UO UA)).trans (min_le_left UO UA)],hu.2⟩
  have huA : |uIn| ≤ UA := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hecut : eps ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    (he.2.trans_le (min_le_left _ _)).le.trans (min_le_right _ _)
  have hu1 : -1 ≤ uIn := by linarith only [neg_abs_le uIn,huB,hUB1]
  have horder := HO c hc uIn huO eps
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hcommon : D ⊆ S.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 hecut
  have hsB := S.solution
  have hdB' := hdB
  rw [hdomB] at hsB hdB'
  have hsB2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have HBG := HB c (curveCoeffEps c L 0/4) uIn (rr63Dc2I2_backgroundParameter hn hc)
    hu.2 huB S.OmegaSq S.radius S.phi hsB2 hdB'
  have hKcurve : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hRad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hKcurve hL.le hsB2 hdB'
  have hRE := rr63Dc2I2_epsilonRadiusLower hL.le hKcurve hce (uEps_neg he.1)
    S hdomB hdomE rfl hdB hdE
  have hcenter (s : ℝ) (hs : s ∈ Icc uIn (uEps eps)) : (s,s) ∈ D := by
    rw [hDreg]
    exact ⟨hs.1,hs.2,le_rfl,(horder.2.1 s hs).le⟩
  have hz := rr63Dc2I2_radiusDifferenceBoundary S hcommon hdB hdE horder.1 hcenter
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hcommon hp
  have hsub : deltaTriangle (uEps eps) p ⊆ D := by
    rw [hDreg]; exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  have hdr : ContDiffOn ℝ 3 (radiusDifference S.radius S.radiusEps) D :=
    (S.solutionEps.2.2.2.1.of_le (by norm_num)).sub
      ((S.solution.2.2.2.1.of_le (by norm_num)).mono hcommon)
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c L eps p.1 hL hce (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hX0 : 0 ≤ X p := by dsimp [X]; positivity
  have hXone : 1 ≤ |p.1/p.2| := by
    rw [abs_div,le_div_iff₀ (abs_pos.mpr hv.ne),one_mul,
      abs_of_neg hv,abs_of_neg (hpR.2.1.trans_lt (uEps_neg he.1))]
    linarith only [hpR.2.2.1]
  have hXold : |p.1/p.2|^(c^2) ≤ X p :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith only [ht])
  have hmono (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      0 ≤ S.radius q ∧ S.radius q ≤ S.radius p ∧ 0 ≤ X q ∧ X q ≤ X p := by
    have hqB : q ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hcommon (hsub hq)
    refine ⟨(hRad q hqB).1,(hRad p hpB).2.2 q hq,by dsimp [X]; positivity,?_⟩
    exact (rr63Dc2I2_weightMonotone (a := 0) (b := c^2+theta) hv
      (by norm_num) (by positivity) hq).2
  have hzV : partialV D (radiusDifference S.radius S.radiusEps) (min p.2 (uEps eps),p.2) = 0 := by
    by_cases hh : p.2 ≤ uEps eps
    · rw [min_eq_left hh]
      exact (hz.1 p.2 ⟨hpR.1.trans hpR.2.2.1,hh⟩).2
    · rw [min_eq_right (not_le.mp hh).le]
      have hm : (uEps eps,p.2) ∈ D := hsub
        ⟨hpR.2.1,le_rfl,(not_le.mp hh).le,le_rfl⟩
      have hmR : (uEps eps,p.2) ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hm
      exact hz.2 p.2 ⟨(not_le.mp hh).le,hmR.2.2.2⟩
  have hFirst := rr63Dc2I2_radiusFirstFromMixed S.solutionEps.2.1 hdr hpR.2.2.1 hpR.2.1 hsub
    (fun q hq => by rw [hdomE]; exact horder.2.2 (hdomE ▸ hsub hq))
    (mul_nonneg hK he.1.le) (hRad p hpB).1 hX0 (hRad p hpB).2.1 hmono
    (fun q hq => by simpa only [mul_assoc] using hmixed q (hsub hq))
    (hz.1 p.1 ⟨hpR.1,hpR.2.1⟩).1 hzV
  have hdBdiff := S.solution.2.2.2.1.differentiableOn (by norm_num)
  have hdEdiff := S.solutionEps.2.2.2.1.differentiableOn (by norm_num)
  have eV : partialV D (radiusDifference S.radius S.radiusEps) p =
      partialV D S.radiusEps p-partialV S.domain S.radius p := by
    change partialV S.domainEps (fun q => S.radiusEps q-S.radius q) p = _
    rw [partialV_sub (S.solutionEps.2.1 p hp) (hdEdiff p hp) ((hdBdiff.mono hcommon) p hp),
      Model2.partialV_subset hcommon S.solutionEps.2.1 hp (hdBdiff p (hcommon hp))]
  have eU : partialU D (radiusDifference S.radius S.radiusEps) p =
      partialU D S.radiusEps p-partialU S.domain S.radius p := by
    change partialU S.domainEps (fun q => S.radiusEps q-S.radius q) p = _
    rw [partialU_sub (S.solutionEps.2.1 p hp) (hdEdiff p hp) ((hdBdiff.mono hcommon) p hp),
      Model2.partialU_subset hcommon S.solutionEps.2.1 hp (hdBdiff p (hcommon hp))]
  have hFv : |partialV D S.radiusEps p-partialV S.domain S.radius p| ≤ 4*K*(S.radius p)^2*X p := by
    rw [← eV]
    have HH := mul_le_mul_of_nonneg_right he1
      (show 0 ≤ 4*K*(S.radius p)^2*X p by positivity)
    exact hFirst.1.trans (by nlinarith only [HH])
  have hFu : |partialU D S.radiusEps p-partialU S.domain S.radius p| ≤ 4*K*(S.radius p)^2*X p := by
    rw [← eU]
    have HH := mul_le_mul_of_nonneg_right he1
      (show 0 ≤ 4*K*(S.radius p)^2*X p by positivity)
    exact hFirst.2.trans (by nlinarith only [HH])
  obtain ⟨_,_,_,_,_,_,ep,_,eq,_,_,_,_,_,_,_⟩ := HBG.1 p hpB
  rw [← hdomB,← abs_div] at ep eq
  have hBp : |partialV S.domain S.radius p-1/2| ≤ B*(S.radius p)^2*X p := ep.trans (by gcongr)
  have hBq : |partialU S.domain S.radius p+1/2| ≤ B*(S.radius p)^2*X p := by
    have HH := mul_le_mul_of_nonneg_left (min_le_left
      ((S.radius p)^2*|p.1/p.2|^(c^2)) (S.radius p*|p.1|)) hBG.le
    have Hq : |partialU S.domain S.radius p+1/2| ≤
        BG*(S.radius p)^2*|p.1/p.2|^(c^2) :=
      eq.trans (by simpa only [mul_assoc] using HH)
    exact Hq.trans (by gcongr)
  have hsmallWeight := HS c eps uIn (c^2+theta) hc (by linarith only [ht])
    (by rw [hc]; exact htop.le) he.1 he16 hu1 p hpR (S.radius p) (hRad p hpB).1
    (by
      obtain ⟨_,_,_,_,_,hrmax,_⟩ := (HBG.2.2.1.1 p hpB).1
      rw [abs_of_neg (hpR.2.1.trans_lt (uEps_neg he.1))]
      linarith only [hrmax,hv,hpR.2.2.1])
  have hsmall := HA |uIn| ⟨abs_nonneg _,huA⟩
  have hsmall' : (B+4*K)*(S.radius p)^2*X p ≤ 1/4 := by
    have HH := mul_le_mul_of_nonneg_left hsmallWeight (show 0 ≤ 2*(B+4*K) by positivity)
    dsimp only [X,d] at HH hsmall ⊢
    rw [← hc] at hsmall
    nlinarith only [HH,hsmall]
  have hpe : |partialV D S.radiusEps p-1/2| ≤ 1/4 := by
    have H := abs_add_le (partialV D S.radiusEps p-partialV S.domain S.radius p)
      (partialV S.domain S.radius p-1/2)
    rw [show partialV D S.radiusEps p-partialV S.domain S.radius p+
      (partialV S.domain S.radius p-1/2) = partialV D S.radiusEps p-1/2 by ring] at H
    linarith only [H,hFv,hBp,hsmall']
  have hqe : |partialU D S.radiusEps p+1/2| ≤ 1/4 := by
    have H := abs_add_le (partialU D S.radiusEps p-partialU S.domain S.radius p)
      (partialU S.domain S.radius p+1/2)
    rw [show partialU D S.radiusEps p-partialU S.domain S.radius p+
      (partialU S.domain S.radius p+1/2) = partialU D S.radiusEps p+1/2 by ring] at H
    linarith only [H,hFu,hBq,hsmall']
  have hr0 := (hRad p hpB).1
  have hcomp : S.radius p/3 ≤ S.radiusEps p := by
    obtain ⟨_,_,_,_,_,hrmax,_⟩ := (HBG.2.2.1.1 p hpB).1
    linarith only [hrmax,(hRE p hp).2,hpR.2.2.1]
  have hradLower : (p.2-p.1)/4 ≤ S.radius p := by
    linarith only [(hRad p hpB).2.1]
  refine ⟨hr0,hcomp,hradLower,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [(abs_le.mp hpe).1]
  · linarith only [(abs_le.mp hpe).2]
  · linarith only [(abs_le.mp hqe).2]
  · linarith only [(abs_le.mp hqe).1]
  · simpa only [mul_assoc] using hFirst.1
  · simpa only [mul_assoc] using hFirst.2
  · intro hlt
    exact rr63Dc2I2_radiusCoefficient (by linarith only [hradLower,hlt]) hcomp hX0 hB0 hK
      hBp hBq hFv hFu

end CriticalCollapse.RrChainB
