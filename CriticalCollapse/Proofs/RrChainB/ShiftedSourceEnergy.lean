module

public import CriticalCollapse.Proofs.RrChainB.UniformEnergy
public import CriticalCollapse.Proofs.RrChainB.ShiftedEnergyWeight
public import CriticalCollapse.Proofs.RrChainB.SourceEnergyGeometry
public import CriticalCollapse.Proofs.RrChainB.PointwiseEnergy

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem RiEps GammaCe DoubleNull

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4): the energy
and cubic scalar estimates follow with the theta loss retained in the
radius coefficient. All qualitative centre, finiteness and zero-data
inputs are derived from the source solutions and full centre predicates.
This is an analytic implication; its two quantitative suppliers remain
explicit. The cutoff is chosen before the cone and epsilon. -/
theorem rr63Dc2I2_shiftedSourceEnergy {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (CB CF theta : ℝ) (hCB : 0 ≤ CB) (ht : 0 < theta)
    (htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1) :
    ∃ U > 0, ∃ epsB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min epsB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
      S.domain = Ri211.regionK (c^2) (curveCoeffEps c Λ 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Λ eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
      (∀ q ∈ D, q.1 < q.2 →
        (|partialV D S.radiusEps q-1/2|+|partialU D S.radiusEps q+1/2|)/S.radiusEps q ≤
          CB*S.radius q*|q.1/q.2|^(c^2+theta)) →
      (∀ q ∈ D, |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps q| ≤
        CF*eps*theta⁻¹*(S.radius q)^2*Z q) →
      ∀ p ∈ D, deltaEnergy D f (uEps eps) p ≤
        48*CF^2*theta⁻¹^2*eps^2*(S.radius p)^5*(Z p)^2 ∧
        |f p| ≤ 2*Real.sqrt (48*CF^2)*eps*theta⁻¹*(S.radius p)^3*Z p := by
  obtain ⟨CS,hCS,HS⟩ := rr63Dc2I2_shiftedSmallWeight hn hΛ
  obtain ⟨UJ,hUJ,eJ,heJ,HJ⟩ := rr63Dc2J_actualRegion hn hΛ
  obtain ⟨UQ,hUQ,eQ,heQ,HQ⟩ := rr63Dc2I2_actualFiniteness hn hΛ
  obtain ⟨UR,hUR,hUR1,HR⟩ := rr63Dc2I2_backgroundRadiusUpper hn hΛ
  let d := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hd0 : 0 ≤ d := by
    exact div_nonneg (by linarith only [hnR]) (by positivity)
  have hd1 : d < 1 := by
    dsimp only [d]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have he : 0 < 2-(d+theta)*(d+theta+1) := by
    have htopD : d+theta < 1 := htop
    nlinarith only [mul_pos (sub_pos.mpr htopD) (show 0 < d+theta+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow (16*CB*CS) (2-(d+theta)*(d+theta+1))
    (by positivity) he
  let U := min UJ (min UQ (min UR UA))
  let eB := min eJ (min eQ (min (1/16 : ℝ) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))))
  refine ⟨U,lt_min hUJ (lt_min hUQ (lt_min hUR hUA)),eB,
    lt_min heJ (lt_min heQ (lt_min (by norm_num) (by positivity))),?_⟩
  intro c uIn eps hc hu heps S hdomB hdomE hdB hdE D f Z hcoef hF p hp
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hcutJ : uIn ∈ Ico (-UJ) 0 :=
    ⟨by linarith only [hu.1,min_le_left UJ (min UQ (min UR UA))],hu.2⟩
  have hcutQ : uIn ∈ Ico (-UQ) 0 :=
    ⟨by linarith only [hu.1,((min_le_right UJ (min UQ (min UR UA))).trans (min_le_left UQ (min UR UA)))],hu.2⟩
  have hcutR : |uIn| ≤ UR := hcut.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hcutA : |uIn| ≤ UA := hcut.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have heB : eps ≤ eB := (heps.2.trans_le (min_le_left _ _)).le
  have heJ' : eps ∈ Ioo 0 (min eJ (eps1 uIn)) :=
    ⟨heps.1,lt_min ((heps.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
      (heps.2.trans_le (min_le_right _ _))⟩
  have heQ' : eps ∈ Ioo 0 (min eQ (eps1 uIn)) :=
    ⟨heps.1,lt_min ((heps.2.trans_le (min_le_left _ _)).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))) (heps.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := heB.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) :=
    heB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu1 : -1 ≤ uIn := by
    linarith only [neg_abs_le uIn,hcutR,hUR1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 heps.1.le he16).2.2.2.1])
  have hcommon : S.domainEps ⊆ S.domain := by
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hΛ hc0 hc1 heps.1 he16 hu1 hecut
  have hsB := S.solution
  have hsE := S.solutionEps
  have hdB' := hdB
  have hdE' := hdE
  rw [hdomB] at hsB hdB'
  rw [hdomE] at hsE hdE'
  have hJ := HJ c uIn eps hc hcutJ heJ' S.OmegaSq S.radius S.phi
    S.OmegaEpsSq S.radiusEps S.phiEps hsB hdB' hsE hdE'
  have hQ := HQ c theta uIn eps hc ht.le hcutQ heQ' S.OmegaSq S.radius S.phi
    S.OmegaEpsSq S.radiusEps S.phiEps hsB hdB' hsE hdE'
  rw [← hdomE] at hJ hQ
  have hs2 : IsDoubleNullSolution 2 Λ S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.2⟩
  have hs2B := hs2
  rw [hdomB] at hs2B
  have hK : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hrad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hK hΛ.le hs2B hdB'
  have hRupper := HR c uIn hc hu.2 hcutR S.OmegaSq S.radius S.phi hs2B hdB'
  have hRlower := rr63Dc2I2_epsilonRadiusLower hΛ.le hK hce (uEps_neg heps.1)
    S hdomB hdomE rfl hdB hdE
  have hcomp (q : ℝ × ℝ) (hq : q ∈ D) : S.radius q/3 ≤ S.radiusEps q := by
    have H := (hRupper q (hdomB ▸ hcommon hq)).1
    have L := (hRlower q hq).2
    have hqR : q ∈ regionIEps uIn (uEps eps) c Λ eps := hdomE ▸ hq
    linarith only [H,L,hqR.2.2.1]
  have hpR : p ∈ regionIEps uIn (uEps eps) c Λ eps := hdomE ▸ hp
  have hsub : deltaTriangle (uEps eps) p ⊆ D := by
    dsimp only [D]
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hce (uEps_neg heps.1) hpR
  have hbmem (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      q ∈ Ri211.regionK (c^2) (curveCoeffEps c Λ 0/4) uIn := hdomB ▸ hcommon (hsub hq)
  have hzpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < Z q := by
    have hqR : q ∈ regionIEps uIn (uEps eps) c Λ eps := hdomE ▸ hq
    have hqu := hqR.2.1.trans_lt (uEps_neg heps.1)
    have hqv := hqR.2.2.2.trans_lt (vCurveEps_neg c Λ eps q.1 hΛ hce hqu)
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hqu.ne) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hqv.ne) _)
  have hmono (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p)
      (z : ℝ × ℝ) (hz : z ∈ deltaTriangle (uEps eps) q) :
      S.radius z ≤ S.radius q ∧ Z z ≤ Z q := by
    have hqR : q ∈ regionIEps uIn (uEps eps) c Λ eps := hdomE ▸ hsub hq
    have hqv := hqR.2.2.2.trans_lt (vCurveEps_neg c Λ eps q.1 hΛ hce
      (hqR.2.1.trans_lt (uEps_neg heps.1)))
    have H := (rr63Dc2I2_weightMonotone (a := c^2-1/2+theta) (b := c^2) hqv
      (by linarith only [hc0,ht]) (sq_nonneg c) hz).1
    refine ⟨(hrad q (hbmem q hq)).2.2 z hz,?_⟩
    simpa only [Z,show -(c^2-1/2+theta)-1 = -c^2-1/2-theta by ring] using H
  have hSys := rrF1D_actualSystem hn hΛ hc heps.1 he16 hu1 hecut S hdomB hdomE hdB hdE
  have H := rr63Dc2I2_uniformEnergy S.solutionEps.2.1 (hJ.1.of_le (by norm_num))
    heps.1 hCB hsub
    (fun s hs => by
      have hsi : s ∈ Icc uIn (uEps eps) := ⟨hpR.1.trans hs.1,hs.2.1⟩
      obtain ⟨_,_,_,_,_,_,_,_,hj⟩ := hJ.2 s hsi
      exact ⟨by simpa using hj 1 0 (by norm_num),by simpa using hj 0 1 (by norm_num)⟩)
    (fun t ht' => by
      have hpt : (uEps eps,t) ∈ regionIEps uIn (uEps eps) c Λ eps := hdomE ▸ hsub ht'
      exact (rr63C_zeroCone S hcommon t ⟨ht'.2.2.1,hpt.2.2.2⟩).2)
    (fun z hz => (hSys z (hsub hz)).2.2.1)
    (fun z hz => (hdB.1 z (hcommon (hsub hz))).1)
    (fun z hz hlt => by have H := (hrad z (hbmem z hz)).2.1; linarith only [H,hlt])
    (fun z hz => hzpos z (hsub hz))
    (fun z hz => hcomp z (hsub hz)) hmono
    (fun q hq => (hrad q (hbmem q hq)).2.1)
    (X := fun q : ℝ × ℝ => |q.1/q.2|) (a := c^2+theta) (CS := CS)
    (T := |uIn|^(2-(c^2+theta)*(c^2+theta+1)))
    (by
      intro q hq z hz hzlt
      have hzp := rr63Dc2I2_triangleNested hq hz
      have hqR : q ∈ regionIEps uIn (uEps eps) c Λ eps := hdomE ▸ hsub hq
      have hqv := hqR.2.2.2.trans_lt (vCurveEps_neg c Λ eps q.1 hΛ hce
        (hqR.2.1.trans_lt (uEps_neg heps.1)))
      have hX := (rr63Dc2I2_weightMonotone (a := 0) (b := c^2+theta) hqv (by norm_num)
        (by positivity) hz).2
      have H := hcoef z (hsub hzp) hzlt
      have Hmul := mul_le_mul (hmono q hq z hz).1 hX (by positivity)
        (hdB.1 q (hcommon (hsub hq))).1
      have HH := mul_le_mul_of_nonneg_left Hmul hCB
      dsimp only [D] at H
      calc
        _ = 2*((|partialV S.domainEps S.radiusEps z-1/2|+
          |partialU S.domainEps S.radiusEps z+1/2|)/S.radiusEps z) := by ring
        _ ≤ 2*(CB*(S.radius z*|z.1/z.2|^(c^2+theta))) := by
          exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using H)
            (by norm_num : (0 : ℝ) ≤ 2)
        _ ≤ 2*(CB*(S.radius q*|q.1/q.2|^(c^2+theta))) :=
          mul_le_mul_of_nonneg_left HH (by norm_num)
        _ = _ := by ring)
    (fun z hz => hF z (hsub hz))
    (fun q hq => HS c eps uIn (c^2+theta) hc (by linarith only [ht])
      (by rw [hc]; exact htop.le) heps.1 he16 hu1 q (hdomE ▸ hsub hq)
      (S.radius q) (hdB.1 q (hcommon (hsub hq))).1 (hRupper q (hbmem q hq)).2)
    (fun _ _ => abs_nonneg _) (hQ p hp) (by
      simpa only [d,← hc] using HA |uIn| ⟨abs_nonneg _,hcutA⟩)
  have HE := H p ⟨le_rfl,hpR.2.1,hpR.2.2.1,le_rfl⟩
  refine ⟨HE,?_⟩
  have hzero : f (p.1,p.1) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hj⟩ := hJ.2 p.1 ⟨hpR.1,hpR.2.1⟩
    simpa only [Function.iterate_zero_apply] using hj 0 0 (by norm_num)
  exact rr63Dc2I2_cubicC0 S.solutionEps.2.1 (hJ.1.of_le (by norm_num))
    hpR.2.2.1 hpR.2.1 (hdB.1 p (hcommon hp)).1 (hzpos p hp).le
    (show 0 ≤ 48*CF^2 by positivity) heps.1.le ht
    (fun t ht' => hsub ⟨le_rfl,hpR.2.1,ht'.1,ht'.2⟩) hzero
    (hrad p (hdomB ▸ hcommon hp)).2.1 (by nlinarith only [HE])

end CriticalCollapse.RrChainB
