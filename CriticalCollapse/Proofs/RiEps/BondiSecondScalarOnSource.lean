module

public import CriticalCollapse.Proofs.RiEps.BondiSecondScalarWeights
public import CriticalCollapse.Proofs.RiEps.BondiFirstScalarSource
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.SourceSecondScalar

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem Rrx294

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§5.2–5.3): the second radial
scalar weight on the actual Bondi image throughout the common
difference range. The second outgoing scalar estimate is derived from
the proved difference transport, and the radius term from the
same-development metric estimate. -/
theorem rieBC3_secondRadialScalar_onSource {n : ℕ} {Lambda eta : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
        (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BE := chart '' D
      let phiB := fun q => S.phiEps (Function.invFunOn chart D q)
      ∀ p ∈ D, |partialV BE (partialV BE phiB) (chart p)| ≤
        C*(|p.1|^(-(1:ℝ)/2)*|p.2|^(-(3:ℝ)/2)) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity), div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hLambda ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hLambda
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := RrChainB.rr63Dc2_sourceMetricBounds hn hLambda ht
  obtain ⟨T,hT,C2,hC2,UT,hUT,eT,heT,HT⟩ := Prio7.rr63Dc2_sourceSecondScalar hn hLambda heta
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hLambda
  obtain ⟨W,hW,HW⟩ := RrChainB.rr63Dc2I2_shiftedSmallWeight hn hLambda
  let U := min UF (min UA (min UM (min UT UJ)))
  let eP := 1/(16*(1+|Real.log (|Lambda|)/Real.log 4|))
  let e := min eF (min eM (min eT eP))
  let B := A*(1+W)+T*theta⁻¹^2*W
  let C := 16*B+64*M*W*F
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  have heP' : e ≤ eP := by simp [e,min_le_iff]
  have hA1 : 0 < A := zero_lt_one.trans_le hA
  refine ⟨C,by dsimp [C,B]; positivity,C2,hC2,U,
    lt_min hUF (lt_min hUA (lt_min hUM (lt_min hUT hUJ.1))),e,
    ⟨lt_min heF.1 (lt_min heM (lt_min heT (by dsimp [eP]; positivity))),he16'⟩,?_⟩
  intro c hc uIn hu hsmall eps he S hDB hDE hdB hdE D chart BE phiB p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hUA' : U ≤ UA := by simp [U,min_le_iff]
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hUA'.trans hUA1]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
  have h16 := (he.2.trans_le ((min_le_left _ _).trans he16')).le
  have he1 : eps ≤ 1 := h16.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le h16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hDE,hDB]
    exact RrChainA.rrP_enlargedRegionInclusion hLambda hc0 hc1 he.1 h16 hu1
      (he.2.trans_le ((min_le_left _ _).trans heP')).le
  have hsE := S.solutionEps
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have HB := HA U e hUA' he16' heP' c hc uIn hu eps he S hDB hDE hdB p hp
  have HMp := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have HTp := HT c hc uIn (liftU (by simp [U,min_le_iff])) hsmall eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE p hp
  have HFp := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hDB hDE hdB hdE p hp
  have HJp := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16')
    S hDB hDE hdB hdE
  have hpR : p ∈ regionIEps uIn (uEps eps) c Lambda eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce huP)
  let Up := |p.1|
  let V := |p.2|
  let X := Up/V
  let a := c^2+theta
  let weight := Up^(-(1:ℝ)/2)*V^(-(3:ℝ)/2)
  have huP0 : 0 < Up := abs_pos.mpr huP.ne
  have huP1 : Up ≤ 1 := by dsimp [Up]; rw [abs_of_neg huP]; linarith only [hpR.1,hu1]
  have hvP0 : 0 < V := abs_pos.mpr hvP.ne
  have hVU : V ≤ Up := by dsimp [Up,V]; rw [abs_of_neg huP,abs_of_neg hvP]; exact neg_le_neg hpR.2.2.1
  have hX : 0 < X := div_pos huP0 hvP0
  have hX1 : 1 ≤ X := (one_le_div hvP0).mpr hVU
  have hsim : |p.1/p.2| = X := abs_div _ _
  have ha := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc
    (ht.2.trans (one_div_le_one_div_of_le (by positivity)
      (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith)))).1
  have hpow : 0 ≤ 2-a*(a+1) := by
    have ha0 : 0 ≤ a := by dsimp [a]; positivity [ht.1]
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ a+2 by positivity)]
  have hsmallW := HW c eps uIn a hc (le_add_of_nonneg_right ht.1.le) ha.le
    he.1 h16 hu1 p hpR Up huP0.le le_rfl
  rw [hsim] at hsmallW
  have hgainU : Up^2*X^a ≤ W := hsmallW.trans
    (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hpow))
  obtain ⟨_,_,hBvv,_,hr,hrU,_,_,_,_,_,_,_⟩ := HB
  have hgain : S.radius p*Up*X^a ≤ W := by
    refine le_trans ?_ hgainU
    rw [pow_two]
    gcongr
  obtain ⟨hsmallV,hsmallR⟩ := bondiSecondScalar_scaleBounds huP0 hvP0 hVU hW.le hgain
  have hsmallB : S.radius p*X^(c^2)/V ≤ W*weight := by
    refine le_trans ?_ hsmallV
    gcongr
    exact le_add_of_nonneg_right ht.1.le
  have hform (s : ℝ) : Up^s*V^(-s-1) = X^s/V := by
    rw [Real.rpow_sub_one hvP0.ne', Real.rpow_neg hvP0.le, Real.div_rpow huP0.le hvP0.le]
    ring
  have hBvv' : |partialV D (partialV D S.phi) p| ≤ A*(1+W)*weight := by
    change |partialV D (partialV D S.phi) p| ≤
      A*(weight+S.radius p*Up^(c^2)*V^(-c^2-1)) at hBvv
    calc
      _ ≤ A*(weight+S.radius p*(Up^(c^2)*V^(-c^2-1))) := hBvv.trans_eq (by ring)
      _ = A*(weight+S.radius p*X^(c^2)/V) := by rw [hform]; ring
      _ ≤ A*(weight+W*weight) := by gcongr
      _ = _ := by ring
  let f := scalarDifference S.phi S.phiEps eps
  have hdiff : |partialV D (partialV D f) p| ≤ T*theta⁻¹^2*W*weight := by
    change |partialV D (partialV D f) p| ≤ T*eps*theta⁻¹^2*S.radius p*Up^a*V^(-c^2-1-theta) at HTp
    rw [show -c^2-1-theta = -a-1 by dsimp [a]; ring] at HTp
    calc
      _ ≤ (T*eps*theta⁻¹^2)*S.radius p*(Up^a*V^(-a-1)) := HTp.trans_eq (by ring)
      _ = (T*eps*theta⁻¹^2)*(S.radius p*X^a/V) := by rw [hform]; ring
      _ ≤ (T*1*theta⁻¹^2)*(W*weight) := by gcongr
      _ = _ := by ring
  have hPhiVV : |partialV D (partialV D S.phiEps) p| ≤ B*weight := by
    rw [epsilonScalar_secondV_from_difference hsE.2.1
      (hs.2.2.2.2.1.of_le (by norm_num)) (hsE.2.2.2.2.1.of_le (by norm_num)) hp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    calc
      _ ≤ T*theta⁻¹^2*W*weight+1*(A*(1+W)*weight) := by
        exact add_le_add hdiff (mul_le_mul (by linarith only [he.1]) hBvv' (abs_nonneg _)
          (by norm_num))
      _ = _ := by dsimp [B]; ring
  obtain ⟨_,_,hPE,_,_,_,_,_,_,hrr,_⟩ := HMp
  have hRR : |partialV D (partialV D S.radiusEps) p| ≤ M*W/V := by
    rw [hsim,show c^2+1+theta = a+1 by dsimp [a]; ring] at hrr
    calc
      _ ≤ M*(S.radius p*X^(a+1)) := hrr.trans_eq (by ring)
      _ ≤ M*(W/V) := by gcongr
      _ = _ := by ring
  let P := partialV D S.radiusEps p
  let pv := partialV D S.phiEps p
  let rvv := partialV D (partialV D S.radiusEps) p
  have hp1 : 0 < P := lt_of_lt_of_le (by norm_num) hPE.1
  have hPinv : P⁻¹ ≤ 4 := by
    rw [← one_div]
    apply (div_le_iff₀ hp1).2
    linarith only [hPE.1]
  have hPhiMem : S.phiEps ∈ ({S.phiEps, fun q => S.OmegaEpsSq q/partialV D S.radiusEps q,
      fun q => -2*partialU D S.radiusEps q} : Set (ℝ × ℝ → ℝ)) := by simp
  have Hj := ((HJp.2.2.1 S.phiEps hPhiMem).2 p hp)
  have hJ1 : partialV BE phiB (chart p) = pv/P := Hj.2.1
  have hJ2 : partialV BE (partialV BE phiB) (chart p) =
      partialV D (partialV D S.phiEps) p/P^2-rvv*pv/P^3 := Hj.2.2.1
  rw [hJ1, abs_div, abs_of_pos hp1] at HFp
  have hFpv : |pv| ≤ F*|p.1*p.2| ^(-(1:ℝ)/2) := by
    have H : |pv| ≤ F*|p.1*p.2| ^(-(1:ℝ)/2)*P := (div_le_iff₀ hp1).mp HFp
    exact H.trans (mul_le_of_le_one_right (by positivity) (hPE.2.trans (by norm_num)))
  have hweight : |p.1*p.2| ^(-(1:ℝ)/2)/V = weight := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    change (Up^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V = _
    rw [mul_div_assoc, ← Real.rpow_sub_one hvP0.ne']
    congr 1
    ring
  rw [hJ2]
  calc
    _ ≤ |partialV D (partialV D S.phiEps) p| *P⁻¹^2+
        |rvv| *|pv| *P⁻¹^3 := by
      have H := abs_sub (partialV D (partialV D S.phiEps) p/P^2) (rvv*pv/P^3)
      rw [abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hp1 _), abs_of_pos (pow_pos hp1 _)] at H
      simpa only [div_eq_mul_inv, inv_pow] using H
    _ ≤ (B*weight)*4^2+(M*W/V)*(F*|p.1*p.2| ^(-(1:ℝ)/2))*4^3 := by
      gcongr
    _ = C*weight := by
      calc
        _ = 16*B*weight+64*M*W*F*(|p.1*p.2| ^(-(1:ℝ)/2)/V) := by ring
        _ = _ := by rw [hweight]; dsimp [C]; ring

end CriticalCollapse.RiEps
