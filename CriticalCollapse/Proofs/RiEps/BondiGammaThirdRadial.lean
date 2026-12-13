module

public import CriticalCollapse.Proofs.RiEps.BondiThirdScalarOnSource
public import CriticalCollapse.Proofs.RiEps.BondiGammaLowRadial
public import CriticalCollapse.Proofs.RiEps.GammaRadialSourceBounds
public import CriticalCollapse.Proofs.RiEps.GammaRadialWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the third Bondi radial gamma
weight on the actual image follows from the three radial scalar jets. -/
theorem rieBC3_gammaThirdRadial_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let B := chart '' D
      let inv := Function.invFunOn chart D
      let g := fun q => S.OmegaEpsSq (inv q)/partialV D S.radiusEps (inv q)
      ∀ p ∈ D,
        let w := |p.1/p.2|^(c^2)
        |partialV B (partialV B (partialV B g)) (chart p)| ≤ C*w/|p.2|^3 := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨T,hT,T0,hT0,UT,hUT,eT,heT,HT⟩ := rieBC3_secondRadialScalar_onSource hn hL heta
  obtain ⟨J,hJ,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadialScalar_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := RrChainB.rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hgap : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap
  let U := min UF (min UT (min UR (min UM (min UJ UA))))
  let e := min eF (min eT (min eR eM))
  let K := F+T+J+4*M
  let E := 1+33*K^2+100*K^3+128*K^4
  let C := K*(E+3*E^2+E^3)
  have hK : 0 < K := by dsimp [K]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hFK : F ≤ K := by dsimp [K]; linarith
  have hTK : T ≤ K := by dsimp [K]; linarith
  have hJK : J ≤ K := by dsimp [K]; linarith
  have hMK : 4*M ≤ K := by dsimp [K]; linarith
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUF (lt_min hUT (lt_min hUR (lt_min hUM (lt_min hUJ.1 hUA)))),
    e,⟨lt_min heF.1 (lt_min heT.1 (lt_min heR.1 heM)),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D chart B inv g p hp w
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T0) := by
    have hU' : U ≤ UA := by simp [U,min_le_iff]
    have huA : |uIn| ≤ UA := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU']
    have hb := HA |uIn| ⟨abs_nonneg _,huA⟩
    rw [hc]
    exact (le_div_iff₀ (show 0 < 2*T0 by positivity)).2 (by nlinarith only [hb])
  let r := S.radiusEps
  let phi := S.phiEps
  let g0 := fun q => S.OmegaEpsSq q/partialV D r q
  let gb0 := fun q => -2*partialU D r q
  let f := fun q => phi (inv q)
  have hf1 := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hDB hDE hdB hdE p hp
  have hf2 := HT c hc uIn (liftU (by simp [U,min_le_iff])) hsmall eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hf3 := HR c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have hj := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hpe (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hm q hq).2.2.1.1
  have hgMem : g0 ∈ ({phi,g0,gb0} : Set (ℝ × ℝ → ℝ)) := by simp
  have hGJ := hj.2.2.1 g0 hgMem
  have hFJ := hj.2.2.1 phi (by simp [phi])
  have hs := S.solutionEps
  have hs2 := LocRi191.gtContU_solution_two hs
  have hgEq : EqOn (partialV B g) (fun q => g q*(q.2*(partialV B f q)^2)) B := by
    rintro _ ⟨q,hq,rfl⟩
    have eg1 : partialV B g (chart q) = partialV D g0 q/partialV D r q := (hGJ.2 q hq).2.1
    have ef1 : partialV B f (chart q) = partialV D phi q/partialV D r q := (hFJ.2 q hq).2.1
    have eg0 : g (chart q) = g0 q := (hGJ.2 q hq).1
    have hRay := gamma_partialV_of_solution hs2 hq (hpe q hq)
    change partialV D g0 q = g0 q*(r q*(partialV D phi q)^2/partialV D r q) at hRay
    change partialV B g (chart q) = g (chart q)*(r q*(partialV B f (chart q))^2)
    rw [eg1,ef1,eg0,hRay]
    change g0 q*(r q*(partialV D phi q)^2/partialV D r q)/partialV D r q =
      g0 q*(r q*(partialV D phi q/partialV D r q)^2)
    ring
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 := (liftE he16').2.le.trans (min_le_left _ _)
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 := abs_pos.mpr huP.ne
  have hv0 := abs_pos.mpr hvP.ne
  have hvu : |p.2| ≤ |p.1| := by rw [abs_of_neg huP,abs_of_neg hvP]; exact neg_le_neg hpR.2.2.1
  have hseg (v : ℝ) (hv : v ∈ Icc p.1 p.2) : (p.1,v) ∈ D := by
    change (p.1,v) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,hv.1,hv.2.trans hpR.2.2.2⟩
  have hdiag := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
  have hz := (hdE.1 _ hdiag).2.mpr rfl
  have hrU : r p ≤ |p.1| := by
    have h := (Prio7.r63b5_radiusFromOutgoing hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      hpR.2.2.1 hseg hz (fun v hv => (hm _ (hseg v hv)).2.2.1)).2
    rw [Prod.mk.eta] at h
    change r p ≤ (3/4)*(p.2-p.1) at h
    rw [abs_of_neg huP]
    linarith only [h,hvP,huP]
  have hg0 : |g (chart p)| ≤ K*w := by
    have hgVal : g (chart p) = g0 p := (hGJ.2 p hp).1
    rw [hgVal,show g0 p = S.OmegaEpsSq p/partialV D r p from rfl,abs_div,abs_of_pos (hpe p hp)]
    have hOmega := (hm p hp).2.2.2.2.1
    have hP := (hm p hp).2.2.1.1
    calc
      _ ≤ (M*w)/(partialV D r p) := div_le_div_of_nonneg_right hOmega (hpe p hp).le
      _ ≤ (4*M)*w := by
        apply (div_le_iff₀ (hpe p hp)).2
        calc
          M*w = (4*M*w)*(1/4) := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := by gcongr
  let u := |p.1|
  let v := |p.2|
  let wS := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
  have hweight : |p.1*p.2|^(-1/2:ℝ) = wS := by
    rw [abs_mul,Real.mul_rpow hu0.le hv0.le]
  have hweight2 : u^(-(1:ℝ)/2)*v^(-(3:ℝ)/2) = wS/v := by
    dsimp [wS]
    have hv' : v ≠ 0 := hv0.ne'
    rw [mul_div_assoc,← Real.rpow_sub_one hv']
    congr 1
    ring
  have hweight3 : 1/(Real.sqrt u*Real.sqrt v*v^2) = wS/v^2 := by
    dsimp [wS]
    rw [show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg hu0.le,Real.rpow_neg hv0.le,
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    ring
  have h1 : |partialV B f (chart p)| ≤ K*wS := hf1.trans (by rw [hweight]; gcongr)
  have hws : 0 ≤ wS := by dsimp [wS]; positivity
  have h2 : |partialV B (partialV B f) (chart p)| ≤ K*wS/v := by
    refine hf2.trans ?_
    change T*(u^(-(1:ℝ)/2)*v^(-(3:ℝ)/2)) ≤ _
    rw [hweight2,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTK hws) hv0.le
  have h3 : |partialV B (partialV B (partialV B f)) (chart p)| ≤ K*wS/v^2 := by
    refine hf3.trans ?_
    change J/(Real.sqrt u*Real.sqrt v*v^2) ≤ _
    calc
      _ = J*(wS/v^2) := by rw [← hweight3]; ring
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJK hws) (sq_nonneg _)
  let rho : ℝ × ℝ → ℝ := Prod.snd
  have hr : ContDiffOn ℝ 3 rho B := contDiff_snd.contDiffOn
  have hB := hj.2.1
  have hr1 : EqOn (partialV B rho) (fun _ => 1) B := fun q hq =>
    partialV_eq_of_hasFDerivWithinAt
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasFDerivWithinAt (hB q hq)
  have pB := mem_image_of_mem chart hp
  have hr2 : EqOn (partialV B (partialV B rho)) (fun _ => 0) B := by
    intro q hq
    rw [partialV_congr hr1 hq]
    exact partialV_eq_of_hasFDerivWithinAt
      (hasFDerivWithinAt_const (1:ℝ) q B) (hB q hq)
  have hr3 : partialV B (partialV B (partialV B rho)) (chart p) = 0 := by
    rw [partialV_congr hr2 pB]
    exact partialV_eq_of_hasFDerivWithinAt
      (hasFDerivWithinAt_const (0:ℝ) (chart p) B) (hB _ pB)
  let A := fun q => rho q*(partialV B f q)^2
  let A0 := fun q => rho q*(partialV B f q)^2/partialV B rho q
  have he : EqOn A0 A B := by
    intro q hq
    dsimp [A0,A]
    rw [hr1 hq,div_one]
  have he1 : EqOn (partialV B A0) (partialV B A) B := fun q hq => partialV_congr he hq
  have he2 := partialV_congr he1 pB
  have hfV : ContDiffOn ℝ 2 (partialV B f) B := contDiffOn_partialV hFJ.1 hB
  have hA : ContDiffOn ℝ 2 A B := (hr.of_le (by norm_num)).mul (hfV.pow 2)
  have ⟨a0,a1,a2⟩ := gammaCoefficient_radial_bounds hB hr hFJ.1
    (fun q hq => (by rw [hr1 hq]; norm_num)) pB hK.le hu0 hv0 hvu
    (show 0 ≤ rho (chart p) from (hdE.1 p hp).1) (show rho (chart p) ≤ u from hrU)
    h1 h2 h3 (by rw [hr2 pB,abs_zero]; positivity) (by rw [hr3,abs_zero]; positivity)
  change |A0 (chart p)| ≤ _ at a0
  change |partialV B A0 (chart p)| ≤ _ at a1
  change |partialV B (partialV B A0) (chart p)| ≤ _ at a2
  rw [he pB] at a0
  rw [he1 pB] at a1
  rw [he2] at a2
  have hE0 : 4*K^2 ≤ E := by dsimp [E]; nlinarith only [sq_nonneg K,show 0 ≤ K^3 by positivity,show 0 ≤ K^4 by positivity]
  have hE1 : 9*K^2+16*K^3 ≤ E := by dsimp [E]; nlinarith only [sq_nonneg K,show 0 ≤ K^3 by positivity,show 0 ≤ K^4 by positivity]
  have hE2 : 20*K^2+84*K^3+128*K^4 ≤ E := by dsimp [E]; nlinarith only [sq_nonneg K,show 0 ≤ K^3 by positivity]
  exact (gammaTransport_radial_bounds hB hGJ.1 hA hgEq pB hK.le hE.le (by dsimp [w]; positivity) hv0 hg0
    (a0.trans (by gcongr)) (a1.trans (by gcongr)) (a2.trans (by gcongr))).2.2

end CriticalCollapse.RiEps
