module

public import CriticalCollapse.Proofs.RiEps.PureVLapseOnSource
public import CriticalCollapse.Proofs.RiEps.RadiusFourthSource
public import CriticalCollapse.Proofs.RiEps.BondiRestrictedClosed

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData Ri211 Elem RrChainA GammaCe Rrx294 RrChainB

/-- RIE-HU, pure outgoing completion: the prescribed epsilon solution
has the fourth outgoing radius bound on its whole closed Region I.
The restricted Bondi estimates supply the scalar jets and the corrected
signed transport supplies the three log-lapse rows. -/
theorem rieHU_pureVRadius_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U ∈ Ioc (0:ℝ) (1/2), ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D, |partialV D (partialV D (partialV D (partialV D S.radiusEps))) p| ≤ C/|p.2|^3 := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := pureVLogLapse_onSource hn hL
  obtain ⟨UB,hUB,F,hF,HB⟩ := rieBC3_source hn hL
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadius_onSource hn hL heta
  obtain ⟨T,hT,UT,hUT,eT,heT,HT⟩ := rieBC3_thirdScalarWeighted_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  let U := min UA (min UB (min UR (min UT UM)))
  let e := min eA (min eR (min eT eM))
  let G := A+F^2
  let B := 1+A+F+G+R+T+(1+G)*F
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBA : A ≤ B := by dsimp [B]; nlinarith only [hF,hG,hR,hT,mul_nonneg hG hF.le]
  have hBF : F ≤ B := by dsimp [B]; nlinarith only [hA,hF,hG,hR,hT,mul_nonneg hG hF.le]
  have hBG : G ≤ B := by dsimp [B]; nlinarith only [hA,hF,hG,hR,hT,mul_nonneg hG hF.le]
  have hBR : R ≤ B := by dsimp [B]; nlinarith only [hA,hF,hG,hT,mul_nonneg hG hF.le]
  have hBT : T ≤ B := by dsimp [B]; nlinarith only [hA,hF,hG,hR,mul_nonneg hG hF.le]
  have hBB : (1+G)*F ≤ B := by dsimp [B]; linarith only [hA,hF,hG,hR,hT]
  refine ⟨B+11*B^2+B^3,by positivity,U,
    ⟨lt_min hUA.1 (lt_min hUB.1 (lt_min hUR (lt_min hUT hUM))), (min_le_left _ _).trans hUA.2⟩,
    e,⟨lt_min heA.1 (lt_min heR.1 (lt_min heT.1 heM)), (min_le_left _ _).trans heA.2⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heA.2
  have he16 := (liftE he16').2.le.trans (min_le_left _ _)
  have hA' := HA c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (min_le_left _ _))
    S hDB hDE hdB hdE p hp
  have hM' := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have hR' := HR c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hT' := HT c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  obtain ⟨_,_,H⟩ := HB uIn (liftU (by simp [U,min_le_iff]))
  obtain ⟨H,_⟩ := H c hc eps (liftE he16') S hDB hDE hdB hdE
  obtain ⟨J,_,_,_,W⟩ := H p hp
  have hs := S.solutionEps
  obtain ⟨hc0,_⟩ := rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  let u := |p.1|
  let v := |p.2|
  let w := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hv0 : 0 < v := abs_pos.mpr hvP.ne
  have hvu : v ≤ u := by dsimp [u,v]; rw [abs_of_neg hvP,abs_of_neg huP]; exact neg_le_neg hpR.2.2.1
  have hwS : 1/(Real.sqrt u*Real.sqrt v) = w := by
    rw [one_div,mul_inv_rev,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_neg hu0.le,
      ← Real.rpow_neg hv0.le,show -(1/2:ℝ) = -(1:ℝ)/2 by ring,mul_comm]
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  let r := S.radiusEps
  let f := S.phiEps
  let l := fun q => Real.log (S.OmegaEpsSq q)
  let r1 := partialV D r p
  let r2 := partialV D (partialV D r) p
  let f1 := partialV D f p
  let f2 := partialV D (partialV D f) p
  let BI := Gt36.bondiMap r '' D
  let fB := fun q => f (Function.invFunOn (Gt36.bondiMap r) D q)
  let d1 := partialV BI fB (Gt36.bondiMap r p)
  let d2 := partialV BI (partialV BI fB) (Gt36.bondiMap r p)
  have hpr := (hM' p hp).2.2.1
  have hr1pos : 0 < r1 := (by norm_num : (0:ℝ) < 1/4).trans_le hpr.1
  have hr1 : |r1| ≤ 1 := by rw [abs_of_pos hr1pos]; exact hpr.2.trans (by norm_num)
  have hr0 : 0 ≤ r p := (hdE.1 p hp).1
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hrU : r p ≤ u := by
    have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
    have h := (Prio7.r63b5_radiusFromOutgoing hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      hpR.2.2.1 hseg hz (fun t ht' => (hM' _ (hseg t ht')).2.2.1)).2
    rw [Prod.mk.eta] at h
    dsimp [u]
    rw [abs_of_neg huP]
    linarith only [h,hvP,huP]
  obtain ⟨_,hf1,hf2,_,_,_,_⟩ := J f (by simp [f])
  change d1 = f1/r1 at hf1
  change d2 = f2/r1^2-r2*f1/r1^3 at hf2
  obtain ⟨hD1,hD2,_⟩ := W
  have hD1 : |d1| ≤ F*w := by
    calc
      _ ≤ F/(Real.sqrt u*Real.sqrt v) := hD1
      _ = _ := by rw [div_eq_mul_one_div,hwS]
  have hD2 : |d2| ≤ F*w/v := by
    calc
      _ ≤ F/(Real.sqrt u*Real.sqrt v*v) := hD2
      _ = _ := by rw [← div_div,div_eq_mul_one_div F (Real.sqrt u*Real.sqrt v),hwS]
  have ef1 : f1 = r1*d1 := by rw [hf1]; field_simp
  have ef2 : f2 = r1^2*d2+r2*d1 := by rw [hf1,hf2]; field_simp; ring
  have hf1w : |f1| ≤ F*w := by
    rw [ef1,abs_mul]
    simpa only [one_mul] using mul_le_mul hr1 hD1 (abs_nonneg _) zero_le_one
  have hray := (BPIds2.gt04_constraints_of_ray hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) (hs.2.2.1.of_le (by norm_num)) hp
    (hs.2.2.2.2.2.1 p hp) (hs.2.2.2.2.2.2 p hp).2.2.2.1
    (hs.2.2.2.2.2.2 p hp).2.2.2.2).2
  have hray : r2 = r1*partialV D l p-r p*f1^2 := by
    change partialV D (partialV D r) p = _
    dsimp only [GT03.constraintV] at hray
    linarith only [hray]
  have hL1 : |partialV D l p| ≤ A/v := hA'.1
  have hr2w : |r2| ≤ G/v := by
    rw [hray]
    calc
      _ ≤ |r1| * |partialV D l p| + r p * |f1|^2 := by
        have hh := abs_sub (r1*partialV D l p) (r p*f1^2)
        rw [abs_mul r1,abs_mul (r p),abs_pow,abs_of_nonneg hr0] at hh
        exact hh
      _ ≤ 1*(A/v)+u*(F*w)^2 := by gcongr
      _ = G/v := by
        rw [mul_pow,show w^2 = 1/(u*v) from halfPowerScale_sq hu0 hv0]
        dsimp [G]
        field_simp
  have hf2w : |f2| ≤ B*w/v := by
    rw [ef2]
    calc
      _ ≤ |r1|^2 * |d2| + |r2| * |d1| := by
        have hh := abs_add_le (r1^2*d2) (r2*d1)
        rw [abs_mul (r1^2),abs_mul r2,abs_pow] at hh
        exact hh
      _ ≤ 1^2*(F*w/v)+(G/v)*(F*w) := by gcongr
      _ = ((1+G)*F)*w/v := by ring
      _ ≤ _ := by gcongr
  have hf3w : |partialV D (partialV D (partialV D f)) p| ≤ B*w/v^2 := by
    calc
      _ ≤ T/(Real.sqrt u*Real.sqrt v*v^2) := hT'
      _ = T*w/v^2 := by rw [← div_div,div_eq_mul_one_div T (Real.sqrt u*Real.sqrt v),hwS]
      _ ≤ _ := by gcongr
  exact radiusFourthV_of_solution hs hp hB.le hu0 hv0 hvu hr0 hrU hr1
    (hr2w.trans (by gcongr)) (hR'.trans (by gcongr)) (hf1w.trans (by gcongr))
    hf2w hf3w (hA'.1.trans (by gcongr)) (hA'.2.1.trans (by gcongr)) (hA'.2.2.trans (by gcongr))

end CriticalCollapse.RiEps
