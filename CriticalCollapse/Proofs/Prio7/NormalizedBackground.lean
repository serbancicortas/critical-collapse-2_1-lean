module

public import CriticalCollapse.Proofs.Prio7.SourceBackgroundBounds
public import CriticalCollapse.Proofs.RrChainB.ForcingMajorant

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe RiEps Ri211 Elem Rrx294

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.1): exact conversion
of the four raw background weights to the source similarity weights. -/
theorem rr63Dc2_similarityWeightIdentities {u v s : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    |u*v|^(-1/2 : ℝ) = |v|⁻¹*|u/v|^(-1/2 : ℝ) ∧
    |u|^(-1/2 : ℝ)*|v|^(-3/2 : ℝ) = |v|⁻¹^2*|u/v|^(-1/2 : ℝ) ∧
    |u*v|^(-3/2 : ℝ) = |v|⁻¹^3*|u/v|^(-3/2 : ℝ) ∧
    |u|^s*|v|^(-s-1) = |v|⁻¹*|u/v|^s := by
  have hU : 0 < |u| := abs_pos.mpr hu
  have hV : 0 < |v| := abs_pos.mpr hv
  have hpow (a b : ℝ) : |v|^a*|v|^b = |v|^(a+b) :=
    (Real.rpow_add hV a b).symm
  have hq (a : ℝ) : |u/v|^a = |u|^a/|v|^a := by
    rw [abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
  constructor
  · rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),hq]
    rw [← mul_div_assoc]
    apply (eq_div_iff (Real.rpow_pos_of_pos hV (-1/2)).ne').2
    rw [mul_assoc,hpow]
    norm_num [Real.rpow_neg_one]
    ring
  constructor
  · rw [hq]
    rw [← mul_div_assoc]
    apply (eq_div_iff (Real.rpow_pos_of_pos hV (-1/2)).ne').2
    rw [mul_assoc,hpow]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
    ring
  constructor
  · rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),hq]
    rw [← mul_div_assoc]
    apply (eq_div_iff (Real.rpow_pos_of_pos hV (-3/2)).ne').2
    rw [mul_assoc,hpow]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
    ring
  · rw [hq]
    rw [← mul_div_assoc]
    apply (eq_div_iff (Real.rpow_pos_of_pos hV s).ne').2
    rw [mul_assoc,hpow]
    rw [show -s-1+s = (-1 : ℝ) by ring]
    norm_num [Real.rpow_neg_one]
    ring

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.1): constant scalar
rescaling commutes with all five within-domain jets needed by Lemma F. -/
theorem rr63Dc2_scaledScalarJets {D : Set (ℝ × ℝ)}
    {phi : ℝ × ℝ → ℝ} {a : ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 phi D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let f := fun q => a*phi q
    partialU D f p = a*partialU D phi p ∧
    partialV D f p = a*partialV D phi p ∧
    partialU D (partialV D f) p = a*partialU D (partialV D phi) p ∧
    partialV D (partialV D f) p = a*partialV D (partialV D phi) p ∧
    partialU D (partialV D (partialV D f)) p =
      a*partialU D (partialV D (partialV D phi)) p := by
  intro f
  have hv : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have hvv : ContDiffOn ℝ 1 (partialV D (partialV D phi)) D :=
    contDiffOn_partialV hv hD
  have eV : EqOn (partialV D f) (fun q => a*partialV D phi q) D :=
    fun q hq => GT03.partialV_const_mul a (hD q hq)
      (hf.differentiableOn (by norm_num) q hq)
  have eVV : EqOn (partialV D (partialV D f))
      (fun q => a*partialV D (partialV D phi) q) D := by
    intro q hq
    rw [partialV_congr eV hq]
    exact GT03.partialV_const_mul a (hD q hq)
      (hv.differentiableOn (by norm_num) q hq)
  refine ⟨GT03.partialU_const_mul a (hD p hp)
    (hf.differentiableOn (by norm_num) p hp),eV hp,?_,eVV hp,?_⟩
  · rw [partialU_congr eV hp]
    exact GT03.partialU_const_mul a (hD p hp)
      (hv.differentiableOn (by norm_num) p hp)
  · rw [partialU_congr eVV hp]
    exact GT03.partialU_const_mul a (hD p hp)
      (hvv.differentiableOn (by norm_num) p hp)

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.1, b1--b4):
all five background scalar jets in the exact similarity weights, including
the mixed second jet derived from the wave equation and the rescaled
field phi-s. The single coefficient and cutoff precede every source
index. There is no background jet or wave-equation supplier premise. -/
theorem rr63Dc2_sourceNormalizedScalarBounds {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ B ≥ 1, ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
      epsRR ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) →
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c L eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    let D := S.domainEps
    let f := fun q => (1-eps)*S.phi q
    ∀ p ∈ D, 0 < S.radius p →
      |partialU D f p| ≤ B/|p.1| ∧
      |partialV D f p| ≤ B/|p.2| *|p.1/p.2|^(-1/2 : ℝ) ∧
      |partialU D (partialV D f) p| ≤
        B/S.radius p/|p.2| *|p.1/p.2|^(-1/2 : ℝ) ∧
      |partialV D (partialV D f) p| ≤
        B*(|p.2|⁻¹^2*|p.1/p.2|^(-1/2 : ℝ)+
          S.radius p/|p.2| *|p.1/p.2|^(c^2)) ∧
      |partialU D (partialV D (partialV D f)) p| ≤
        B*(|p.2|⁻¹^3*|p.1/p.2|^(-3/2 : ℝ)+
          |p.2|⁻¹*|p.1/p.2|^(c^2)) := by
  obtain ⟨B,hB,U,hU,hU1,H⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  refine ⟨B,hB,U,hU,hU1,?_⟩
  intro uRR epsRR huRR heRR heP4 c hc uIn hu eps he S hdom hdomE hd D f p hp hr
  obtain ⟨bu,bv,bvv,buvv,_hr0,_hrU,rvL,rvU,ruL,ruU,_hO,_hrvv,_hl⟩ :=
    H uRR epsRR huRR heRR heP4 c hc uIn hu eps he S hdom hdomE hd p hp
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans heRR
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdom,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hcR.1 hcR.2 he.1 he16
      (by have := huRR.trans hU1; linarith only [hu.1,this])
      ((he.2.trans_le (min_le_left _ _)).le.trans heP4)
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdom ▸ hsub hp
  have hu0 : p.1 ≠ 0 := hpB.2.1.ne
  have hv0 : p.2 ≠ 0 := by
    have hk : 0 < curveCoeffEps c L 0/4 :=
      div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
    exact (hpB.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hk (Real.rpow_pos_of_pos (abs_pos.mpr hu0) _)))).ne
  have hV : 0 < |p.2| := abs_pos.mpr hv0
  have hvneg : p.2 < 0 := by
    have hk : 0 < curveCoeffEps c L 0/4 :=
      div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
    exact hpB.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hk (Real.rpow_pos_of_pos (abs_pos.mpr hu0) _)))
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div]
    apply (le_div_iff₀ hV).2
    rw [one_mul,abs_of_neg hpB.2.1,abs_of_neg hvneg]
    linarith only [hpB.2.2.1]
  obtain ⟨w1,w2,w3,w4⟩ := rr63Dc2_similarityWeightIdentities (s := c^2) hu0 hv0
  rw [w1] at bv
  have bv' : |partialV D S.phi p| ≤ B/|p.2| *|p.1/p.2|^(-1/2 : ℝ) := by
    convert bv using 1 <;> ring
  have bu' : |partialU D S.phi p| ≤ B/|p.2| *|p.1/p.2|^(-1/2 : ℝ) := by
    have hx0 : 0 < |p.1/p.2| := lt_of_lt_of_le (by norm_num) hX
    have hpow : |p.1/p.2|^(-1 : ℝ) ≤ |p.1/p.2|^(-1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    calc
      _ ≤ B/|p.1| := bu
      _ = B/|p.2| *|p.1/p.2|^(-1 : ℝ) := by
        rw [Real.rpow_neg_one,abs_div]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hru : |partialU D S.radius p| ≤ 1 := by
    rw [abs_of_nonpos (by linarith only [ruL])]
    linarith only [ruU]
  have hrv : |partialV D S.radius p| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [rvL])]
    linarith only [rvU]
  have buv : |partialU D (partialV D S.phi) p| ≤
      B/S.radius p/|p.2| *|p.1/p.2|^(-1/2 : ℝ) := by
    have hw := (hs.2.2.2.2.2.2 p hp).1
    have ht := abs_sub (-(partialU D S.radius p*partialV D S.phi p))
      (partialV D S.radius p*partialU D S.phi p)
    rw [← hw,abs_mul,abs_of_pos (by positivity : 0 < 2*S.radius p),
      abs_neg,abs_mul,abs_mul] at ht
    have ht1 := mul_le_mul hru bv' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have ht2 := mul_le_mul hrv bu' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have ht3 : 2*S.radius p*(B/S.radius p/|p.2| *|p.1/p.2|^(-1/2 : ℝ)) =
        2*(B/|p.2| *|p.1/p.2|^(-1/2 : ℝ)) := by field_simp
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*S.radius p)).mp
    rw [ht3]
    linarith only [ht,ht1,ht2]
  have bvv' : |partialV D (partialV D S.phi) p| ≤
      B*(|p.2|⁻¹^2*|p.1/p.2|^(-1/2 : ℝ)+
        S.radius p/|p.2| *|p.1/p.2|^(c^2)) := by
    rw [w2,mul_assoc (S.radius p),w4] at bvv
    convert bvv using 1 <;> ring
  have buvv' : |partialU D (partialV D (partialV D S.phi)) p| ≤
      B*(|p.2|⁻¹^3*|p.1/p.2|^(-3/2 : ℝ)+
        |p.2|⁻¹*|p.1/p.2|^(c^2)) := by
    rw [w3,w4] at buvv
    exact buvv
  have ha : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith only [he16])]; linarith only [he.1]
  have scale {x T : ℝ} (h : |x| ≤ T) : |(1-eps)*x| ≤ T := by
    rw [abs_mul]
    calc
      _ ≤ 1*|x| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ T := by simpa only [one_mul] using h
  obtain ⟨eU,eV,eUV,eVV,eUVV⟩ := rr63Dc2_scaledScalarJets (a := 1-eps)
    hs.2.1 hs.2.2.2.2.1 hp
  change partialU D f p = _ at eU
  change partialV D f p = _ at eV
  change partialU D (partialV D f) p = _ at eUV
  change partialV D (partialV D f) p = _ at eVV
  change partialU D (partialV D (partialV D f)) p = _ at eUVV
  rw [eU,eV,eUV,eVV,eUVV]
  exact ⟨scale bu,scale bv',scale buv,scale bvv',scale buvv'⟩

end CriticalCollapse.Prio7
