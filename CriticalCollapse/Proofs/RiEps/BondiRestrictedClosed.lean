module

public import CriticalCollapse.Proofs.RiEps.BondiGammaThirdRadial
public import CriticalCollapse.Proofs.RiEps.BondiOneNullOnSource
public import CriticalCollapse.Proofs.RiEps.BondiInitialFullRange
public import CriticalCollapse.Proofs.RiEps.BondiShiftedRadialWeight
public import CriticalCollapse.Proofs.RiEps.Bondi

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§5.2–5.3): the actual Bondi
image carries the BCL inequalities, the three weighted radial
lists, the scalar one-null list and the uniform initial-cone
scalar list on the literal epsilon range. -/
theorem rieBC3_source {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ uA ∈ Ioc (0:ℝ) (1/2), ∃ C > 0,
    ∀ uIn ∈ Ico (-uA) (0:ℝ), ∃ Cin > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
    S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c L eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
    let D := S.domainEps
    let r := S.radiusEps
    let f := S.phiEps
    let g := fun p => S.OmegaEpsSq p/partialV D r p
    let gb := fun p => -2*partialU D r p
    let chart := Gt36.bondiMap r
    let BI := chart '' D
    let inv := Function.invFunOn chart D
    let fB := fun q => f (inv q)
    let gB := fun q => g (inv q)
    let gbB := fun q => gb (inv q)
    let nf := fun q => BondiConv2.bondiN BI (gbB q) fB q
    (∀ p ∈ D,
      (∀ a ∈ ({f,g,gb} : Set (ℝ × ℝ → ℝ)),
        let A := fun q => a (inv q)
        let r1 := partialV D r p
        let r2 := partialV D (partialV D r) p
        let r3 := partialV D (partialV D (partialV D r)) p
        let a1 := partialV D a p
        let a2 := partialV D (partialV D a) p
        let a3 := partialV D (partialV D (partialV D a)) p
        A (chart p) = a p ∧
        partialV BI A (chart p) = a1/r1 ∧
        partialV BI (partialV BI A) (chart p) = a2/r1^2-r2*a1/r1^3 ∧
        partialV BI (partialV BI (partialV BI A)) (chart p) =
          a3/r1^3-3*r2*a2/r1^4-r3*a1/r1^4+3*r2^2*a1/r1^5 ∧
        |partialV BI A (chart p)| ≤ 4*|a1| ∧
        |partialV BI (partialV BI A) (chart p)| ≤ 16*|a2|+64*|r2| * |a1| ∧
        |partialV BI (partialV BI (partialV BI A)) (chart p)| ≤
          64*|a3|+768*|r2| * |a2|+256*|r3| * |a1|+3072*|r2|^2*|a1|) ∧
      nf (chart p) = partialU D f p ∧
      partialV BI nf (chart p) = partialV D (partialU D f) p/partialV D r p ∧
      partialV BI (partialV BI nf) (chart p) =
        partialV D (partialV D (partialU D f)) p/(partialV D r p)^2-
          partialV D (partialV D r) p*partialV D (partialU D f) p/(partialV D r p)^3 ∧
      (let V := |p.2|
       let U := |p.1|
       let W := Real.sqrt U * Real.sqrt V
       let X := |p.1/p.2|
       let w := X^((cEps c eps)^2)
       |partialV BI fB (chart p)| ≤ C/W ∧
       |partialV BI (partialV BI fB) (chart p)| ≤ C/(W*V) ∧
       |partialV BI (partialV BI (partialV BI fB)) (chart p)| ≤ C/(W*V^2) ∧
       |partialV BI gB (chart p)| ≤ C*w/V ∧
       |partialV BI (partialV BI gB) (chart p)| ≤ C*w/V^2 ∧
       |partialV BI (partialV BI (partialV BI gB)) (chart p)| ≤ C*w/V^3 ∧
       |partialV BI gbB (chart p)| ≤ C*w*U ∧
       |partialV BI (partialV BI gbB) (chart p)| ≤ C*w*U/V ∧
       |partialV BI (partialV BI (partialV BI gbB)) (chart p)| ≤ C*w*U/V^2 ∧
       |nf (chart p)| ≤ C/U ∧
       |partialV BI nf (chart p)| ≤ C/U^2*X^(1/2:ℝ) ∧
       |partialV BI (partialV BI nf) (chart p)| ≤ C/U^3*X^(3/2:ℝ))) ∧
    (∀ v : ℝ, (uIn,v) ∈ D →
      |fB (chart (uIn,v))| ≤ Cin ∧
      |partialV BI fB (chart (uIn,v))| ≤ Cin ∧
      |partialV BI (partialV BI fB) (chart (uIn,v))| ≤ Cin ∧
      |partialV BI (partialV BI (partialV BI fB)) (chart (uIn,v))| ≤ Cin) := by
  let theta := 1/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) := ⟨by dsimp [theta]; positivity,le_rfl⟩
  have heta : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos,le_rfl⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨T,hT,T0,hT0,UT,hUT,eT,heT,HT⟩ := rieBC3_secondRadialScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadialScalar_onSource hn hL heta
  obtain ⟨G,hG,UG,hUG,eG,heG,HG⟩ := rieBC3_gammaLowRadial_onSource hn hL heta
  obtain ⟨H,hH,UH,hUH,eH,heH,HH⟩ := rieBC3_gammaThirdRadial_onSource hn hL heta
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨UI,hUI,HI⟩ := rieBC3_initialCubic_fullEpsilonRange hn hL
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨K,hK,HK⟩ := rieBC3_radialWeight_shift hn hL
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let e := min eF (min eT (min eR (min eG (min eH eN))))
  have he0 : 0 < e := lt_min heF.1 (lt_min heT.1 (lt_min heR.1 (lt_min heG.1 (lt_min heH.1 heN.1))))
  obtain ⟨UE,hUE,HE⟩ := epsilonCap_from_coneCutoff he0
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hgap : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap
  let U0 := min UF (min UT (min UR (min UG (min UH (min UN (min UI (min UJ (min UE UA))))))))
  let C := K*(G+H)+(F+T+R+N)
  have hU0 : U0 ∈ Ioc (0:ℝ) (1/2) := ⟨
    lt_min hUF (lt_min hUT (lt_min hUR (lt_min hUG (lt_min hUH
      (lt_min hUN (lt_min hUI (lt_min hUJ.1 (lt_min hUE.1 hUA)))))))),
    (show U0 ≤ UE by simp [U0,min_le_iff]).trans hUE.2⟩
  have hFC : F ≤ C := by dsimp [C]; linarith only [hT,hR,hN,show 0 ≤ K*(G+H) by positivity]
  have hTC : T ≤ C := by dsimp [C]; linarith only [hF,hR,hN,show 0 ≤ K*(G+H) by positivity]
  have hRC : R ≤ C := by dsimp [C]; linarith only [hF,hT,hN,show 0 ≤ K*(G+H) by positivity]
  have hNC : N ≤ C := by dsimp [C]; linarith only [hF,hT,hR,show 0 ≤ K*(G+H) by positivity]
  have hGC : G*K ≤ C := by dsimp [C]; nlinarith only [hF,hT,hR,hN,mul_nonneg hK0.le hH.le]
  have hHC : H*K ≤ C := by dsimp [C]; nlinarith only [hF,hT,hR,hN,mul_nonneg hK0.le hG.le]
  refine ⟨U0,hU0,C,by dsimp [C]; positivity,?_⟩
  intro uIn hu
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  obtain ⟨Cin,hCin,HI'⟩ := HI uIn (liftU (by simp [U0,min_le_iff]))
  refine ⟨Cin,hCin,?_⟩
  intro c hc eps heps S hDB hDE hdB hdE D r f g gb chart BI inv fB gB gbB nf
  have he := HE uIn (liftU (by simp [U0,min_le_iff])) eps heps
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T0) := by
    have hU' : U0 ≤ UA := by simp [U0,min_le_iff]
    have huA : |uIn| ≤ UA := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU']
    have hb := HA |uIn| ⟨abs_nonneg _,huA⟩
    rw [hc]
    exact (le_div_iff₀ (show 0 < 2*T0 by positivity)).2 (by nlinarith only [hb])
  have he16 := heps.2.le.trans (min_le_left _ _)
  have huIn1 : -1 ≤ uIn := by linarith only [hU0.2,hu.1]
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hKbg : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have lower := epsilon_radiusLower_from_sourceData hL.le hKbg hce (uEps_neg he.1) S hDB hDE rfl hdB hdE
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps heps S hDB hDE hdB hdE
  refine ⟨?_,HI' c hc eps heps S hDB hDE hdB hdE⟩
  intro p hp
  obtain ⟨n0,n1,n2⟩ := hJ.2.2.2 p hp
  refine ⟨?_,n0,n1,n2,?_⟩
  · intro a ha A r1 r2 r3 a1 a2 a3
    have eq := (hJ.2.2.1 a ha).2 p hp
    have e1 : partialV BI A (chart p) = a1/r1 := eq.2.1
    have e2 : partialV BI (partialV BI A) (chart p) = a2/r1^2-r2*a1/r1^3 := eq.2.2.1
    have e3 : partialV BI (partialV BI (partialV BI A)) (chart p) =
        a3/r1^3-3*r2*a2/r1^4-r3*a1/r1^4+3*r2^2*a1/r1^5 := eq.2.2.2
    refine ⟨eq.1,e1,e2,e3,?_⟩
    rw [e1,e2,e3]
    exact bcl_algebra ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans (lower p hp).1)
  intro V U W X w
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 : 0 < U := abs_pos.mpr huP.ne
  have hv0 : 0 < V := abs_pos.mpr hvP.ne
  have ws := HK c hc uIn huIn1 eps ⟨he.1,he16⟩ p hpR
  have hgw {B : ℝ} (hB : 0 ≤ B) (hBC : B*K ≤ C) : B*X^(c^2) ≤ C*w := calc
    _ ≤ B*(K*w) := mul_le_mul_of_nonneg_left ws hB
    _ = (B*K)*w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBC (by dsimp [w]; positivity)
  have hF' := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE p hp
  have hT' := HT c hc uIn (liftU (by simp [U0,min_le_iff])) hsmall eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hG' := HG c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hH' := HH c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hN' := HN c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have w1 : |p.1*p.2|^(-1/2:ℝ) = 1/W := by
    rw [abs_mul,Real.mul_rpow hu0.le hv0.le,show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hu0.le,Real.rpow_neg hv0.le,
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    dsimp [W,U,V]
    ring
  have w2 : U^(-(1:ℝ)/2)*V^(-(3:ℝ)/2) = 1/(W*V) := by
    rw [show -(3:ℝ)/2 = -(1:ℝ)/2+(-1) by norm_num,Real.rpow_add hv0,
      show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg hu0.le,Real.rpow_neg hv0.le,
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.rpow_neg_one]
    dsimp [W]
    ring
  have row1 : |partialV BI fB (chart p)| ≤ F/W := hF'.trans_eq (by rw [w1]; ring)
  have row2 : |partialV BI (partialV BI fB) (chart p)| ≤ T/(W*V) := hT'.trans_eq (by rw [w2]; ring)
  exact ⟨row1.trans (by gcongr),row2.trans (by gcongr),hR'.trans (by gcongr),
    hG'.1.trans (div_le_div_of_nonneg_right (hgw hG.le hGC) hv0.le),
    hG'.2.1.trans (div_le_div_of_nonneg_right (hgw hG.le hGC) (by positivity)),
    hH'.trans (div_le_div_of_nonneg_right (hgw hH.le hHC) (by positivity)),
    hG'.2.2.1.trans (mul_le_mul_of_nonneg_right (hgw hG.le hGC) hu0.le),
    hG'.2.2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hgw hG.le hGC) hu0.le) hv0.le),
    hG'.2.2.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hgw hG.le hGC) hu0.le) (by positivity)),
    hN'.1.trans (by gcongr),hN'.2.1.trans (by gcongr),hN'.2.2.trans (by gcongr)⟩

end CriticalCollapse.RiEps
