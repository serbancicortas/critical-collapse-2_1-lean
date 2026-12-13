module

public import CriticalCollapse.Proofs.Prio7.NormalizedBackground
public import CriticalCollapse.Proofs.Prio7.SourceIntrinsicWeights
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe RiEps Ri211 Elem Rrx294

/-- Graph node RR-63-DC2, F1v (RR-63D-C2, section 3.2): the
actual-source forcing bound, including the regular centre. All background
jets, intrinsic weights and domain geometry are proved internally. Only
the five quantitative radius-difference suppliers remain explicit. These
are analytic inputs, not fragments advertised as named graph predecessors.
The source ranges are unchanged; the coefficient precedes every field
and point once the uniform radius coefficient K is fixed. -/
theorem rr63Dc2_sourceForcingBound_of_radiusInputs {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ B ≥ 1, ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
      epsRR ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) →
    ∀ K ≥ 1, ∀ theta ∈ Ioc (0 : ℝ) 1,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c L eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    let D := S.domainEps
    let dr := radiusDifference S.radius S.radiusEps
    (∀ p ∈ D,
      |dr p| ≤ K*(eps*theta⁻¹)*(S.radius p)^2*|p.1| ∧
      |partialV D dr p| ≤ K*(eps*theta⁻¹)*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
      |partialU D dr p| ≤ K*(eps*theta⁻¹)*S.radius p*|p.1| ∧
      |partialU D (partialV D dr) p| ≤
        K*(eps*theta⁻¹)*S.radius p*|p.1/p.2|^(c^2+theta) ∧
      |partialV D (partialV D dr) p| ≤
        K*(eps*theta⁻¹)*S.radius p*|p.1/p.2|^(c^2+1+theta)) →
    ∀ p ∈ D,
      |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
        11*(B+K)^2*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) := by
  obtain ⟨BN,hBN,UN,hUN,hUN1,HN⟩ := rr63Dc2_sourceNormalizedScalarBounds hn hL
  obtain ⟨BR,hBR,UR,hUR,hUR1,HR⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UI,hUI,hUI1,HI⟩ := rr63Dc2_sourceIntrinsicWeights hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UN (min UR (min UI UO))
  let B := BN+BR
  have hNU : U ≤ UN := min_le_left _ _
  have hRU : U ≤ UR := (min_le_right _ _).trans (min_le_left _ _)
  have hIU : U ≤ UI := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hOU : U ≤ UO := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨B,by dsimp [B]; linarith only [hBN,hBR],
    U,lt_min hUN (lt_min hUR (lt_min hUI hUO.1)),hNU.trans hUN1,?_⟩
  intro uRR epsRR huRR heRR heP4 K hK theta ht c hc uIn hu eps he S hdom hdomE hd D dr hdif p hp
  have hBK : 0 ≤ B+K := by dsimp [B]; linarith only [hBN,hBR,hK]
  have hNBK : BN ≤ B+K := by dsimp [B]; linarith only [hBR,hK]
  have hKBK : K ≤ B+K := by dsimp [B]; linarith only [hBN,hBR]
  have hE : 0 ≤ eps*theta⁻¹ := mul_nonneg he.1.le (inv_nonneg.mpr ht.1.le)
  have hdif' := hdif p hp
  have hrB := HR uRR epsRR (huRR.trans hRU) heRR heP4 c hc
    uIn hu eps he S hdom hdomE hd p hp
  have hr0 := hrB.2.2.2.2.1
  have hrU := hrB.2.2.2.2.2.1
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans heRR
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdom,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hcR.1 hcR.2 he.1 he16
      (by have := huRR.trans (hNU.trans hUN1); linarith only [hu.1,this])
      ((he.2.trans_le (min_le_left _ _)).le.trans heP4)
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdom ▸ hsub hp
  have hu0 : p.1 ≠ 0 := hpB.2.1.ne
  have hvneg : p.2 < 0 := by
    have hk : 0 < curveCoeffEps c L 0/4 :=
      div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
    exact hpB.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hk (Real.rpow_pos_of_pos (abs_pos.mpr hu0) _)))
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div]
    apply (le_div_iff₀ (abs_pos.mpr hvneg.ne)).2
    rw [one_mul,abs_of_neg hpB.2.1,abs_of_neg hvneg]
    linarith only [hpB.2.2.1]
  have huO : uIn ∈ Ico (-UO) 0 :=
    ⟨by linarith only [hu.1,huRR,hOU],hu.2⟩
  have heO : eps ∈ Ioo (0 : ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans heRR))
      (he.2.trans_le (min_le_right _ _))⟩
  have hpi : p ∈ closure (interior D) := by
    rw [show D = regionIEps uIn (uEps eps) c L eps from hdomE]
    exact (HO c hc uIn huO eps heO).2.2 (hdomE ▸ hp)
  have hdelta :
      |dr p| ≤ (B+K)*(eps*theta⁻¹)*(S.radius p)^2*|p.1| ∧
      |partialV D dr p| ≤ (B+K)*(eps*theta⁻¹)*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
      |partialU D dr p| ≤ (B+K)*(eps*theta⁻¹)*S.radius p*|p.1| ∧
      |partialU D (partialV D dr) p| ≤
        (B+K)*(eps*theta⁻¹)*S.radius p*|p.1/p.2|^(c^2+theta) ∧
      |partialV D (partialV D dr) p| ≤
        (B+K)*(eps*theta⁻¹)*S.radius p*|p.1/p.2|^(c^2+1+theta) := by
    obtain ⟨d0,dv,du,duv,dvv⟩ := hdif'
    refine ⟨d0.trans ?_,dv.trans ?_,du.trans ?_,duv.trans ?_,dvv.trans ?_⟩
    all_goals gcongr
  by_cases hr : S.radius p = 0
  · obtain ⟨d0,dv,du,duv,dvv⟩ := hdelta
    simp [hr] at d0 dv du duv dvv
    have heq := RrChainB.rr63Dc2_forcingDerivative hs.2.1
      (hs.2.2.2.1.of_le (by norm_num))
      (S.solutionEps.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 hp hpi (eps := eps)
    change -partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p = _ at heq
    dsimp only [D,dr] at d0 dv du duv dvv
    rw [d0,dv,du,duv,dvv] at heq
    simp only [mul_zero,zero_mul,add_zero] at heq
    have hf0 := neg_eq_zero.mp heq
    rw [hf0,abs_zero,hr]
    simp
  · have hrp : 0 < S.radius p := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hb := HN uRR epsRR (huRR.trans hNU) heRR heP4 c hc
      uIn hu eps he S hdom hdomE hd p hp hrp
    have hbackground :
      let f := fun q => (1-eps)*S.phi q
      |partialU D f p| ≤ (B+K)/|p.1| ∧
      |partialV D f p| ≤ (B+K)/|p.2| *|p.1/p.2|^(-1/2 : ℝ) ∧
      |partialU D (partialV D f) p| ≤
        (B+K)/S.radius p/|p.2| *|p.1/p.2|^(-1/2 : ℝ) ∧
      |partialV D (partialV D f) p| ≤
        (B+K)*(|p.2|⁻¹^2*|p.1/p.2|^(-1/2 : ℝ)+
          S.radius p/|p.2| *|p.1/p.2|^(c^2)) ∧
      |partialU D (partialV D (partialV D f)) p| ≤
        (B+K)*(|p.2|⁻¹^3*|p.1/p.2|^(-3/2 : ℝ)+
          |p.2|⁻¹*|p.1/p.2|^(c^2)) := by
      dsimp only
      obtain ⟨bu,bv,buv,bvv,buvv⟩ := hb
      refine ⟨bu.trans ?_,bv.trans ?_,buv.trans ?_,bvv.trans ?_,buvv.trans ?_⟩
      all_goals gcongr
    have hsmall := (HI uRR epsRR (huRR.trans hIU) heRR heP4 c hc
      uIn hu eps he S hdom hdomE hd p hp).2
    have hf := RrChainB.rr63Dc2_forcingBoundOnDomain hs.2.1
      (hs.2.2.2.1.of_le (by norm_num))
      (S.solutionEps.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
      hp hpi hrp hvneg.ne hX hrU
      (show 1/2 ≤ c^2+theta by linarith only [hcR.1,ht.1]) hBK hE
      (by norm_num : (0 : ℝ) ≤ 1) hsmall hdelta hbackground
    convert hf using 1 <;> ring

end CriticalCollapse.Prio7
