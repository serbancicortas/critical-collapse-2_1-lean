module

public import CriticalCollapse.Proofs.RiEps.BondiOneNullOnSource
public import CriticalCollapse.Proofs.RiEps.ThirdRadiusAboveOnSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem RrChainB

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3): the numerator
in the square-root weighted third scalar transport is uniformly
bounded by the mixed weight |u|⁻¹|v|⁻². All
lower scalar and radius rows are obtained from the same development. -/
theorem rieBC3_thirdScalarMixedWeight_onSource {n : ℕ} {L eta : ℝ}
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
      let U := partialU D
      let V := partialV D
      let r := S.radiusEps
      let f := S.phiEps
      ∀ p ∈ D, uEps eps ≤ p.2 →
        U r p ≤ -1/4 ∧
        |U (V (V r)) p*V f p+2*U (V r) p*V (V f) p+V (V (V r)) p*U f p+
          4*V (V r) p*U (V f) p+5*V r p*U (V (V f)) p| ≤ C/(|p.1| * |p.2|^2) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨T,hT,T0,hT0,UT,hUT,eT,heT,HT⟩ := rieBC3_secondRadialScalar_onSource hn hL heta
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadius_aboveCEps_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hgap : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap
  let U0 := min UF (min UT (min UN (min UR (min UM (min UJ (min UO UA))))))
  let e := min eF (min eT (min eN (min eR eM)))
  let C := 4*|L/2| *M*W*F+2*M*W*(T+M*W*F)+R*N+4*M*W*N+5*(N+M*W*N)
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,by dsimp [C]; positivity,U0,
    lt_min hUF (lt_min hUT (lt_min hUN (lt_min hUR (lt_min hUM (lt_min hUJ.1 (lt_min hUO.1 hUA)))))),
    e,⟨lt_min heF.1 (lt_min heT.1 (lt_min heN.1 (lt_min heR.1 heM))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D U V r f p hp hpAbove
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
    S hDB hDE hdB hdE p hp hpAbove
  have hm := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hj := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have ho := (HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')).2.2
  have hclosure : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact ho
  have hs := S.solutionEps
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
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
  have hXc : X^(c^2) ≤ X^j := Real.rpow_le_rpow_of_exponent_le hx1 hcj
  let P := V r p
  let Q := V (V r) p
  obtain ⟨_,hrU,hpRange,hqRange,hO,_,hOv,hrUV,_,hQ,hrB⟩ := hm
  have hp0 : 0 < P := (by norm_num : (0:ℝ) < 1/4).trans_le hpRange.1
  have hp1 : P ≤ 1 := hpRange.2.trans (by norm_num)
  have hR0 : 0 ≤ r p := (hdE.1 p hp).1
  have hR3 : r p ≤ 3*u := hrU.trans (by gcongr)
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
  have hUV : |U (V r) p| ≤ M*W/u := by
    change _ ≤ M*S.radius p*X^(c^2) at hrUV
    calc
      _ ≤ M*u*X^j := hrUV.trans (by gcongr)
      _ = M*(u^2*X^j)/u := by field_simp
      _ ≤ _ := by gcongr
  have hUvv : |U (V (V r)) p| ≤ 4*|L/2| *M*W/(u*v) := by
    have eRadius : EqOn (partialU D (partialV D r))
        (fun q => (L/2)*(S.OmegaEpsSq q*r q)) D := by
      intro q hq
      have H := (hs.2.2.2.2.2.2 q hq).2.1
      linarith only [H]
    have hrr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
    have e := partialU_partialV_comm (contDiffOn_partialV (n := 2) hrr hs.2.1)
      hs.2.1 hp (hclosure hp)
    change partialU D (partialV D (partialV D r)) p =
      partialV D (partialU D (partialV D r)) p at e
    have dr := hrr.differentiableOn (by norm_num) p hp
    have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
    change |partialU D (partialV D (partialV D r)) p| ≤ _
    rw [e,partialV_congr eRadius hp,GT03.partialV_const_mul (g := fun q => S.OmegaEpsSq q*r q) (L/2) (hs.2.1 p hp) (dO.mul dr),
      partialV_mul (f := S.OmegaEpsSq) (g := r) (hs.2.1 p hp) dO dr,abs_mul]
    have boundO : |S.OmegaEpsSq p| ≤ M*W/(u*v) := by
      change _ ≤ M*X^(c^2) at hO
      calc
        _ ≤ M*X^j := hO.trans (by gcongr)
        _ = M*(u^2*X^j)/u^2 := by field_simp
        _ ≤ M*W/u^2 := by gcongr
        _ ≤ _ := by apply div_le_div_of_nonneg_left (by positivity) (by positivity); simpa only [pow_two] using mul_le_mul_of_nonneg_left hvu hu0.le
    have boundOv : |partialV D S.OmegaEpsSq p| * r p ≤ 3*M*W/(u*v) := by
      change _ ≤ M/v*X^(c^2)*X^theta at hOv
      rw [mul_assoc,← Real.rpow_add hX0] at hOv
      calc
        _ ≤ (M/v*X^j)*(3*u) := mul_le_mul hOv hR3 hR0 (by positivity)
        _ = 3*M*(u^2*X^j)/(u*v) := by field_simp
        _ ≤ _ := by gcongr
    have hb' : |partialV D S.OmegaEpsSq p*r p+S.OmegaEpsSq p*P| ≤ 4*M*W/(u*v) := by
      calc
        _ ≤ |partialV D S.OmegaEpsSq p| *r p+|S.OmegaEpsSq p| *P := by
          simpa only [abs_mul,abs_of_nonneg hR0,abs_of_pos hp0] using abs_add_le
            (partialV D S.OmegaEpsSq p*r p) (S.OmegaEpsSq p*P)
        _ ≤ 3*M*W/(u*v)+(M*W/(u*v))*1 := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans_eq (by ring)
  let chart := Gt36.bondiMap r
  let B := chart '' D
  let inv := Function.invFunOn chart D
  let fB := fun q => f (inv q)
  let nf := fun q => BondiConv2.bondiN B (-2*U r (inv q)) fB q
  have hff := (hj.2.2.1 f (by simp [f])).2 p hp
  have hnn := hj.2.2.2 p hp
  have hNf : |U f p| ≤ N/u := by
    have eq : nf (chart p) = U f p := hnn.1
    rw [← eq]
    exact h3.1
  have w1 : |p.1*p.2|^(-1/2:ℝ) ≤ 1/v := by
    rw [abs_mul]
    change (u*v)^(-1/2:ℝ) ≤ _
    have h := Real.rpow_le_rpow_of_nonpos (show 0 < v*v by positivity)
      (mul_le_mul_of_nonneg_right hvu hv0.le) (show (-1/2:ℝ) ≤ 0 by norm_num)
    rw [← sq,← Real.rpow_natCast,← Real.rpow_mul hv0.le] at h
    norm_num [Real.rpow_neg_one,one_div] at h ⊢
    exact h
  have w2 : u^(-(1:ℝ)/2)*v^(-(3:ℝ)/2) ≤ 1/v^2 := by
    calc
      _ ≤ v^(-(1:ℝ)/2)*v^(-(3:ℝ)/2) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hv0 hvu (by norm_num)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hv0]; norm_num [Real.rpow_neg,Real.rpow_two,one_div]
  have hb1 : |partialV B fB (chart p)| ≤ F/v := h1.trans
    ((mul_le_mul_of_nonneg_left w1 hF.le).trans_eq (by ring))
  have hb2 : |partialV B (partialV B fB) (chart p)| ≤ T/v^2 := h2.trans
    ((mul_le_mul_of_nonneg_left w2 hT.le).trans_eq (by ring))
  have hn1 : |partialV B nf (chart p)| ≤ N/(u*v) := by
    calc
      _ ≤ N/u^2*X^(1/2:ℝ) := h3.2.1
      _ ≤ N/u^2*X := by
        gcongr
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
          (show (1/2:ℝ) ≤ 1 by norm_num)
      _ = _ := by rw [hxEq]; field_simp
  have hn2 : |partialV B (partialV B nf) (chart p)| ≤ N/(u*v^2) := by
    calc
      _ ≤ N/u^3*X^(3/2:ℝ) := h3.2.2
      _ ≤ N/u^3*X^2 := by
        gcongr
        simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hx1
          (show (3/2:ℝ) ≤ 2 by norm_num)
      _ = _ := by rw [hxEq]; field_simp
  have ec1 := Calc.partialV_partialU_comm hs.2.1 hclosure
    (hs.2.2.2.2.1.of_le (by norm_num)) hp
  change V (U f) p = U (V f) p at ec1
  have ec2 := Calc.iterate_partialV_partialU_comm hs.2.1 hclosure 2 hs.2.2.2.2.1 hp
  change V (V (U f)) p = U (V (V f)) p at ec2
  have hconvert {a b z y : ℝ} (he1 : z = a/P) (he2 : y = b/P^2-Q*a/P^3) :
      a = P*z ∧ b = P^2*y+Q*z := by
    rw [he1,he2]
    constructor <;> field_simp [hp0.ne'] <;> ring
  have bF := hconvert (a := V f p) (b := V (V f) p) hff.2.1 hff.2.2.1
  have bN := hconvert (a := V (U f) p) (b := V (V (U f)) p) hnn.2.1 hnn.2.2
  have ab1 : |V f p| ≤ F/v := by
    rw [bF.1,abs_mul,abs_of_pos hp0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans hb1
  have ab2 : |V (V f) p| ≤ (T+M*W*F)/v^2 := by
    rw [bF.2]
    calc
      _ ≤ |P^2*partialV B (partialV B fB) (chart p)|+|Q*partialV B fB (chart p)| := abs_add_le _ _
      _ ≤ 1^2*(T/v^2)+(M*W/v)*(F/v) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
        gcongr
      _ = _ := by ring
  have an1 : |U (V f) p| ≤ N/(u*v) := by
    rw [← ec1,bN.1,abs_mul,abs_of_pos hp0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans hn1
  have an2 : |U (V (V f)) p| ≤ (N+M*W*N)/(u*v^2) := by
    rw [← ec2,bN.2]
    calc
      _ ≤ |P^2*partialV B (partialV B nf) (chart p)|+|Q*partialV B nf (chart p)| := abs_add_le _ _
      _ ≤ 1^2*(N/(u*v^2))+(M*W/v)*(N/(u*v)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
        gcongr
      _ = _ := by ring
  have hrad : |V (V (V r)) p| ≤ R/v^2 := hr3
  refine ⟨by linarith only [hqRange.1],?_⟩
  let a := U (V (V r)) p*V f p
  let b := 2*U (V r) p*V (V f) p
  let d := V (V (V r)) p*U f p
  let a4 := 4*V (V r) p*U (V f) p
  let m := 5*V r p*U (V (V f)) p
  have hsum : |a+b+d+a4+m| ≤ |a|+|b|+|d|+|a4|+|m| := by
    linarith only [abs_add_le a b,abs_add_le (a+b) d,abs_add_le (a+b+d) a4,abs_add_le (a+b+d+a4) m]
  refine hsum.trans ?_
  dsimp only [a,b,d,a4,m]
  simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num),
    abs_of_nonneg (show (0:ℝ) ≤ 5 by norm_num),
    show |V r p| = P from abs_of_pos hp0]
  calc
    _ ≤ (4*|L/2| *M*W/(u*v))*(F/v)+2*(M*W/u)*((T+M*W*F)/v^2)+(R/v^2)*(N/u)+
        4*(M*W/v)*(N/(u*v))+5*1*((N+M*W*N)/(u*v^2)) := by gcongr
    _ = C/(u*v^2) := by dsimp [C]; ring

end CriticalCollapse.RiEps
