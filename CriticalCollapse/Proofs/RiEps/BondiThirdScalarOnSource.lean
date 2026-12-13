module

public import CriticalCollapse.Proofs.RiEps.ThirdScalarWeightedWhole
public import CriticalCollapse.Proofs.RiEps.BondiSecondScalarOnSource
public import CriticalCollapse.Proofs.RiEps.ThirdRadiusOnSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem RrChainB

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the third Bondi radial
scalar jet has the sharp outgoing weight on the actual chart image. -/
theorem rieBC3_thirdRadialScalar_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U0 > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U0) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BI := chart '' D
      let fB := fun q => S.phiEps (Function.invFunOn chart D q)
      ∀ p ∈ D, |partialV BI (partialV BI (partialV BI fB)) (chart p)| ≤
        C/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^2) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨T,hT,T0,hT0,UT,hUT,eT,heT,HT⟩ := rieBC3_secondRadialScalar_onSource hn hL heta
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_thirdScalarWeighted_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadius_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hgap : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap
  let U0 := min UF (min UT (min UN (min UR (min UM (min UJ UA)))))
  let e := min eF (min eT (min eN (min eR eM)))
  let C := 64*(N+3*M*W*T+R*F)
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,by dsimp [C]; positivity,U0,
    lt_min hUF (lt_min hUT (lt_min hUN (lt_min hUR (lt_min hUM (lt_min hUJ.1 hUA))))),
    e,⟨lt_min heF.1 (lt_min heT.1 (lt_min heN.1 (lt_min heR.1 heM))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D chart BI fB p hp
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T0) := by
    have hU' : U0 ≤ UA := by simp [U0,min_le_iff]
    have huA : |uIn| ≤ UA := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU']
    have hb := HA |uIn| ⟨abs_nonneg _,huA⟩
    rw [hc]
    exact (le_div_iff₀ (show 0 < 2*T0 by positivity)).2 (by nlinarith only [hb])
  have h1 := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hDB hDE hdB hdE p hp
  have h2 := HT c hc uIn (liftU (by simp [U0,min_le_iff])) hsmall eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have h3 := HN c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hr3 := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hm := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hj := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 := (liftE he16').2.le.trans (min_le_left _ _)
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  let u := |p.1|
  let v := |p.2|
  let X := |p.1/p.2|
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hv0 : 0 < v := abs_pos.mpr hvP.ne
  have hvu : v ≤ u := by
    dsimp [u,v]
    rw [abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have huIn1 : -1 ≤ uIn := by
    have hUpper : U0 ≤ 1 := (show U0 ≤ UJ by simp [U0,min_le_iff]).trans
      (hUJ.2.trans (by norm_num))
    linarith only [hUpper,hu.1]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huIn1]
  have hxEq : X = u/v := abs_div _ _
  have hx1 : 1 ≤ X := hxEq ▸ (one_le_div hv0).2 hvu
  have hX0 := zero_lt_one.trans_le hx1
  have htheta' : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  let j := c^2+theta
  have hj1 : j ≤ 1 := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc htheta').1.le
  have hcj : c^2 ≤ j := le_add_of_nonneg_right ht.1.le
  have hj0 : 0 ≤ j := (sq_nonneg c).trans hcj
  have hgap : 0 ≤ 2-j*(j+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj1) (show 0 ≤ j+2 by positivity)]
  have hGain : u^2*X^j ≤ W := (HW c eps uIn j hc hcj hj1 he.1 he16 huIn1
    p hpR u hu0.le le_rfl).trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hgap))
  let r := S.radiusEps
  let V := partialV D
  let P := V r p
  let Q := V (V r) p
  obtain ⟨_,_,hpRange,_,_,_,_,_,_,hQ,hrB⟩ := hm
  have hp0 : 0 < P := (by norm_num : (0:ℝ) < 1/4).trans_le hpRange.1
  have hp1 : P ≤ 1 := hpRange.2.trans (by norm_num)
  have hQQ : |Q| ≤ M*W/v := by
    change |Q| ≤ M*S.radius p*X^(c^2+1+theta) at hQ
    rw [show c^2+1+theta = j+1 by dsimp [j]; ring,Real.rpow_add hX0,Real.rpow_one] at hQ
    have hQ' : |Q| ≤ M*S.radius p*(X^j*(u/v)) := by simpa only [← hxEq] using hQ
    calc
      _ ≤ M*u*(X^j*(u/v)) := by
        apply hQ'.trans
        gcongr
      _ = M*(u^2*X^j)/v := by ring
      _ ≤ _ := by gcongr
  let J := V (V (V r)) p
  let f1 := V S.phiEps p
  let f2 := V (V S.phiEps) p
  let f3 := V (V (V S.phiEps)) p
  let g1 := partialV BI fB (chart p)
  let g2 := partialV BI (partialV BI fB) (chart p)
  let g3 := partialV BI (partialV BI (partialV BI fB)) (chart p)
  let W0 := Real.sqrt u * Real.sqrt v
  have hW0 : 0 < W0 := by dsimp [W0]; positivity
  have wf : |p.1*p.2|^(-1/2:ℝ) = 1/W0 := by
    rw [abs_mul, Real.mul_rpow hu0.le hv0.le, show (-1/2:ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hu0.le, Real.rpow_neg hv0.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp [W0,u,v]
    ring
  have wf2 : u^(-(1:ℝ)/2)*v^(-(3:ℝ)/2) = 1/(W0*v) := by
    rw [show -(3:ℝ)/2 = -(1:ℝ)/2+(-1) by norm_num,Real.rpow_add hv0,
      show -(1:ℝ)/2 = -(1/2:ℝ) by ring, Real.rpow_neg hu0.le, Real.rpow_neg hv0.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
    dsimp [W0]
    ring
  have g1b : |g1| ≤ F/W0 := h1.trans_eq (by rw [wf]; ring)
  have g2b : |g2| ≤ T/(W0*v) := h2.trans_eq (by rw [wf2]; ring)
  have f3b : |f3| ≤ N/(W0*v^2) := h3
  have hf := (hj.2.2.1 S.phiEps (by simp)).2 p hp
  have hf1 : g1 = f1/P := hf.2.1
  have hf2 : g2 = f2/P^2-Q*f1/P^3 := hf.2.2.1
  have hf3 : g3 = f3/P^3-3*Q*f2/P^4-J*f1/P^4+3*Q^2*f1/P^5 := hf.2.2.2
  have eq : g3 = (f3-3*P*Q*g2-J*g1)/P^3 := by
    rw [hf1,hf2,hf3]
    field_simp [hp0.ne']
    ring
  have hNum : |f3-3*P*Q*g2-J*g1| ≤ (N+3*M*W*T+R*F)/(W0*v^2) := by
    calc
      _ ≤ |f3|+|3*P*Q*g2|+|J*g1| :=
        (abs_sub (f3-3*P*Q*g2) (J*g1)).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ N/(W0*v^2)+3*1*(M*W/v)*(T/(W0*v))+(R/v^2)*(F/W0) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),
          abs_of_pos hp0,abs_mul]
        gcongr
      _ = _ := by ring
  change |g3| ≤ C/(W0*v^2)
  rw [eq,abs_div,abs_of_pos (pow_pos hp0 3)]
  have hp3 : (1/64:ℝ) ≤ P^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hpRange.1 3
    norm_num at hh
    exact hh
  calc
    _ ≤ ((N+3*M*W*T+R*F)/(W0*v^2))/(1/64) :=
      (div_le_div_of_nonneg_right hNum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp3)
    _ = _ := by dsimp [C]; ring

end CriticalCollapse.RiEps
