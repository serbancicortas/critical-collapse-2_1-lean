module

public import CriticalCollapse.Proofs.RiEps.BondiRestrictedClosed
public import CriticalCollapse.Proofs.RiEps.HigherEpsilonComplete
public import CriticalCollapse.Proofs.RiEps.PureVLapseOnSource
public import CriticalCollapse.Proofs.RiEps.BondiRadialInverseWeights
public import CriticalCollapse.Proofs.RiEps.EpsilonScalarSourceMajorant

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem Rrx294 RrChainA RrChainB

/-- RIE-BCU scalar input: the prescribed scalar has all normalized
null jets through order three, from the actual BC3 radial and one-null
rows, the HU incoming rows and the centre value. -/
theorem rieBCU_scalarNormalized_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U ∈ Ioc (0:ℝ) (1/2),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        |S.phiEps p| ≤ C*u^(-3:ℝ)*X^(c^2+3) ∧
        ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
          |((partialV D)^[a] ((partialU D)^[j] S.phiEps)) p| ≤
            C*(u^(-(j:ℝ))*X^(c^2+(j:ℝ)))/v^a := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := pureVLogLapse_onSource hn hL
  obtain ⟨UF,hUF,F,hF,HF⟩ := rieBC3_source hn hL
  obtain ⟨N,hN,UN,hUN,HN⟩ := rieHU_epsilonRows_withPureV_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadius_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let e := min eA (min eR eM)
  obtain ⟨UE,hUE,HE⟩ := epsilonCap_from_coneCutoff (lt_min heA.1 (lt_min heR.1 heM))
  let U := min UE (min UA (min UF (min UN (min UR (min UM UO)))))
  let K := A+F^2+R
  let B := N+(1+4*K)*F
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBF : (1+K)*F ≤ B := by
    dsimp [B]
    nlinarith only [hN,mul_nonneg hK hF.le]
  have hBF0 : F ≤ B := by dsimp [B]; nlinarith only [hN,mul_nonneg hK hF.le]
  have hBF1 : (1+4*K)*F ≤ B := by dsimp [B]; linarith only [hN]
  have hBN : N ≤ B := by dsimp [B]; nlinarith only [hF,mul_nonneg hK hF.le]
  obtain ⟨C,hC,HC⟩ := scalar_sourceMajorant_onEpsilonRegion B hB
  refine ⟨C,hC,U,⟨lt_min hUE.1 (lt_min hUA.1 (lt_min hUF.1
    (lt_min hUN (lt_min hUR (lt_min hUM hUO.1))))), (min_le_left _ _).trans hUE.2⟩,?_⟩
  intro c hc uIn hu eps heps S hDB hDE hdB hdE D
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he := HE uIn (liftU (min_le_left _ _)) eps heps
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hA' := HA c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hR' := HR c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hN' := HN c hc uIn (liftU (by simp [U,min_le_iff])) eps heps S hDB hDE hdB hdE
  have hclose := (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps heps).2.2
  have hcl : D ⊆ closure (interior D) := by simpa only [D,hDE] using hclose
  obtain ⟨_,_,H⟩ := HF uIn (liftU (by simp [U,min_le_iff]))
  obtain ⟨H,_⟩ := H c hc eps heps S hDB hDE hdB hdE
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have he16 := heps.2.le.trans (min_le_left _ _)
  have hshift := rrP_parameterShifts hc0 hc1 heps.1.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hce1 : (cEps c eps)^2 ≤ 1 := hshift.2.2.2.2.1.trans hc1.le
  let r := S.radiusEps
  let f := S.phiEps
  let l := fun q => Real.log (S.OmegaEpsSq q)
  let G := regionIEps uIn (uEps eps) c L eps
  have hs := S.solutionEps
  have hpNeg (p : ℝ × ℝ) (hp : p ∈ D) : p.1 < 0 ∧ p.2 < 0 := by
    have hpR : p ∈ G := by simpa only [D,G,← hDE] using hp
    have hpU := hpR.2.1.trans_lt (uEps_neg heps.1)
    exact ⟨hpU,hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpU)⟩
  have outgoing (p : ℝ × ℝ) (hp : p ∈ D) :
      let u := |p.1|
      let v := |p.2|
      let w := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
      |partialV D f p| ≤ B*w ∧
      |partialV D (partialV D f) p| ≤ B*w/v ∧
      |partialV D (partialV D (partialV D f)) p| ≤ B*w/v^2 ∧
      |partialU D f p| ≤ B/u ∧
      |partialU D (partialV D f) p| ≤ B*w/u ∧
      |partialU D (partialV D (partialV D f)) p| ≤ B*w/(u*v) := by
    intro u v w
    obtain ⟨hpu,hpv⟩ := hpNeg p hp
    have hu0 : 0 < u := abs_pos.mpr hpu.ne
    have hv0 : 0 < v := abs_pos.mpr hpv.ne
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hw0 : 1/(Real.sqrt u*Real.sqrt v) = w := by
      rw [one_div,mul_inv_rev,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_neg hu0.le,
        ← Real.rpow_neg hv0.le,show -(1/2:ℝ) = -(1:ℝ)/2 by ring,mul_comm]
    have hwX : w = |p.1/p.2|^(1/2:ℝ)/u := by
      rw [abs_div,Real.div_rpow hu0.le hv0.le]
      dsimp [w]
      rw [div_eq_mul_inv (u^(1/2:ℝ)),← Real.rpow_neg hv0.le,
        show (u^(1/2:ℝ)*v^(-(1/2:ℝ)))/u = (u^(-1:ℝ)*u^(1/2:ℝ))*v^(-(1/2:ℝ)) by
          rw [Real.rpow_neg_one]; ring,← Real.rpow_add hu0]
      norm_num
    obtain ⟨J,hn0,hn1,hn2,W⟩ := H p hp
    obtain ⟨_,hf1,hf2,hf3,_,_,_⟩ := J f (by simp [f])
    obtain ⟨hF1,hF2,hF3,_,_,_,_,_,_,hN0,hN1,hN2⟩ := W
    let r1 := partialV D r p
    let r2 := partialV D (partialV D r) p
    let r3 := partialV D (partialV D (partialV D r)) p
    have hR1 : r1 ∈ Icc (1/4:ℝ) (3/4) := (hM' p hp).2.2.1
    have hr1 : 0 < r1 := (by norm_num : (0:ℝ) < 1/4).trans_le hR1.1
    have hr11 : r1 ≤ 1 := hR1.2.trans (by norm_num)
    have hr0 : 0 ≤ r p := (hdE.1 p hp).1
    have hpR : p ∈ G := by simpa only [D,G,← hDE] using hp
    have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
      change (p.1,t) ∈ S.domainEps
      rw [hDE]
      exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
    have hrU : r p ≤ u := by
      have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
      have hh := (Prio7.r63b5_radiusFromOutgoing hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
        hpR.2.2.1 hseg hz (fun t ht' => (hM' _ (hseg t ht')).2.2.1)).2
      change r p ≤ (3/4)*(p.2-p.1) at hh
      rw [show u = -p.1 from abs_of_neg hpu]
      linarith only [hh,hpv,hpu]
    have hF1W : F/(Real.sqrt u*Real.sqrt v) = F*w := by
      rw [div_eq_mul_one_div F (Real.sqrt u*Real.sqrt v),hw0]
    have hF1Null : |partialV D f p/r1| ≤ F*w := by
      rw [hf1,hF1W] at hF1
      exact hF1
    have hfV : |partialV D f p| ≤ F*w := by
      rw [abs_div,abs_of_pos hr1] at hF1Null
      exact ((div_le_iff₀ hr1).1 hF1Null).trans (mul_le_of_le_one_right (mul_nonneg hF.le hw) hr11)
    have hL1 : |partialV D l p| ≤ A/v := (hA' p hp).1
    have hr2 : |r2| ≤ K/v := by
      have heq := (BPIds2.gt04_constraints_of_ray hs.2.1
        (hs.2.2.2.1.of_le (by norm_num)) (hs.2.2.1.of_le (by norm_num)) hp
        (hs.2.2.2.2.2.1 p hp) (hs.2.2.2.2.2.2 p hp).2.2.2.1 (hs.2.2.2.2.2.2 p hp).2.2.2.2).2
      have heR : r2 = r1*partialV D l p-r p*(partialV D f p)^2 := by
        dsimp only [GT03.constraintV] at heq
        linarith only [heq]
      rw [heR]
      calc
        _ ≤ |r1| * |partialV D l p| + r p*|partialV D f p|^2 := by
          have h := abs_sub (r1*partialV D l p) (r p*(partialV D f p)^2)
          rwa [abs_mul r1,abs_mul (r p),abs_pow,abs_of_nonneg hr0] at h
        _ ≤ 1*(A/v)+u*(F*w)^2 := by rw [abs_of_pos hr1]; gcongr
        _ = (A+F^2)/v := by rw [mul_pow,show w^2 = 1/(u*v) from halfPowerScale_sq hu0 hv0]; field_simp
        _ ≤ _ := by gcongr; dsimp [K]; linarith only [hR]
    have hr3 : |r3| ≤ K/v^2 := (hR' p hp).trans (by gcongr; dsimp [K]; linarith only [hA,sq_nonneg F])
    let W0 := w*v
    have hW1 : F*w = F*W0/v := by dsimp [W0]; field_simp
    have hW2 : F/(Real.sqrt u*Real.sqrt v*v) = F*W0/v^2 := by
      rw [← div_div,div_eq_mul_one_div F (Real.sqrt u*Real.sqrt v),hw0]
      dsimp [W0]; field_simp
    have hW3 : F/(Real.sqrt u*Real.sqrt v*v^2) = F*W0/v^3 := by
      rw [← div_div,div_eq_mul_one_div F (Real.sqrt u*Real.sqrt v),hw0]
      dsimp [W0]; field_simp
    have hF1' : |partialV D f p/r1| ≤ F*W0/v :=
      hF1Null.trans_eq hW1
    rw [hf2,hW2] at hF2
    rw [hf3,hW3] at hF3
    have hOut := bcl_inverseWeighted_algebra hr1 hr11 hv0 hK hr2 hr3 hF1' hF2 hF3
    have hV2 : |partialV D (partialV D f) p| ≤ B*w/v := by
      calc
        _ ≤ (1+K)*F*W0/v^2 := hOut.2.1
        _ = (1+K)*F*w/v := by dsimp [W0]; field_simp
        _ ≤ _ := by gcongr
    have hV3 : |partialV D (partialV D (partialV D f)) p| ≤ B*w/v^2 := by
      calc
        _ ≤ (1+4*K)*F*W0/v^3 := hOut.2.2
        _ = (1+4*K)*F*w/v^2 := by dsimp [W0]; field_simp
        _ ≤ _ := by gcongr
    rw [hn0] at hN0
    rw [hn1,abs_div,abs_of_pos hr1] at hN1
    rw [hn2] at hN2
    let f1 := partialV D (partialU D f) p
    let f2 := partialV D (partialV D (partialU D f)) p
    have hN1' : F/u^2*|p.1/p.2|^(1/2:ℝ) = F*w/u := by rw [hwX]; ring
    have hf1 : |f1| ≤ F*w/u := by
      rw [hN1'] at hN1
      exact ((div_le_iff₀ hr1).1 hN1).trans (mul_le_of_le_one_right (by positivity) hr11)
    have hf2 : |f2| ≤ (1+K)*F*w/(u*v) := by
      have hid : f2 = r1^2*(f2/r1^2-r2*f1/r1^3)+r2*(f1/r1) := by field_simp; ring
      have hN2' : |f2/r1^2-r2*f1/r1^3| ≤ F*w/(u*v) := by
        refine hN2.trans_eq ?_
        rw [hwX,abs_div]
        change F/u^3*(u/v)^(3/2:ℝ) = F*((u/v)^(1/2:ℝ)/u)/(u*v)
        rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add (div_pos hu0 hv0),Real.rpow_one]
        field_simp
      have hf1' : |f1/r1| ≤ F*w/u := by rw [abs_div,abs_of_pos hr1]; exact hN1.trans_eq hN1'
      rw [hid]
      calc
        _ ≤ |r1|^2 * |f2/r1^2-r2*f1/r1^3| + |r2| * |f1/r1| := by
          have h := abs_add_le (r1^2*(f2/r1^2-r2*f1/r1^3)) (r2*(f1/r1))
          rwa [abs_mul (r1^2),abs_mul r2,abs_pow] at h
        _ ≤ 1^2*(F*w/(u*v))+(K/v)*(F*w/u) := by rw [abs_of_pos hr1]; gcongr
        _ = _ := by ring
    have hComm : EqOn (partialU D (partialV D f)) (partialV D (partialU D f)) D :=
      fun q hq => partialU_partialV_comm (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hq (hcl hq)
    have hComm2 : partialU D (partialV D (partialV D f)) p = f2 :=
      (partialU_partialV_comm (contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1) hs.2.1 hp (hcl hp)).trans
        (partialV_congr hComm hp)
    rw [show f1 = partialU D (partialV D f) p from (hComm hp).symm] at hf1
    rw [← hComm2] at hf2
    exact ⟨hfV.trans (by gcongr),hV2,hV3,hN0.trans (by gcongr),hf1.trans (by gcongr),hf2.trans (by gcongr)⟩
  intro p hp u v X
  obtain ⟨hpu,hpv⟩ := hpNeg p hp
  have hu1 : |p.1| ≤ 1 := by
    have hh := (show U ≤ UE from min_le_left _ _).trans hUE.2
    rw [abs_of_neg hpu]
    have hpG : p ∈ G := by simpa only [D,G,← hDE] using hp
    linarith only [hu.1,hh,hpG.1]
  have hpG : p ∈ G := by simpa only [D,G,← hDE] using hp
  obtain ⟨_,_,h3,h4,_,_,_,_,_,_,_,h7,_⟩ := hN' p hp
  have hsG : IsDoubleNullSolution 3 L G S.OmegaEpsSq r f := by simpa only [G,← hDE] using hs
  have hdG : HasCenterData G (phiCenterLog (cEps c eps)) S.OmegaEpsSq r f := by simpa only [G,← hDE] using hdE
  have hV : ∀ q ∈ G, |partialV G f q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(1:ℝ)/2)) := by
    intro q hq
    have hqD : q ∈ D := by
      change q ∈ S.domainEps
      rw [hDE]
      exact hq
    simpa only [G,← hDE] using (outgoing q hqD).1
  obtain ⟨_,hV2,hV3,hU1,hUV,hUVV⟩ := outgoing p hp
  have hU2 : |partialU D (partialU D f) p| ≤ B/u^2*X^(1/2:ℝ) := h3.trans (by gcongr)
  have hUUV : |partialU D (partialU D (partialV D f)) p| ≤ B/(u^2*v)*X^(1/2:ℝ) := by
    have hE : N/u^3*X^(3/2:ℝ) = N/(u^2*v)*X^(1/2:ℝ) := by
      have hX : 0 < X := abs_pos.mpr (div_ne_zero hpu.ne hpv.ne)
      rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hX,Real.rpow_one,
        show X = u/v from abs_div _ _]
      field_simp
    exact h4.trans (hE.le.trans (by gcongr))
  have hU3 : |partialU D (partialU D (partialU D f)) p| ≤ B/u^3*X^(3/2:ℝ) := h7.trans (by gcongr)
  have h := HC hsG hdG hclose hce1 hV p hpG hpv hu1 (c^2) (sq_nonneg c)
    (by simpa only [G,← hDE] using hV2) (by simpa only [G,← hDE] using hV3)
    (by simpa only [G,← hDE] using hU1) (by simpa only [G,← hDE] using hUV)
    (by simpa only [G,← hDE] using hUVV) (by simpa only [G,← hDE] using hU2)
    (by simpa only [G,← hDE] using hUUV) (by simpa only [G,← hDE] using hU3)
  simpa only [G,← hDE] using h

end CriticalCollapse.RiEps
