module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapSource
public import CriticalCollapse.Proofs.RrChainB.DeltaEnergy

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull NCData GammaCe Ri211 RiEps Elem RrChainB

/-- Graph node RR-63-DB, row D0 (RR-63D-64C1 §1.3).
Use the full Region I difference energy and the regular centre trace
to bound the scalar difference on the full closed epsilon region. -/
theorem rr63Db_sourceDifferenceValue {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let δ := (1-c^2)*(3+2*c^2)/2-2*theta
      ∀ p ∈ S.domainEps, |scalarDifference S.phi S.phiEps eps p| ≤
        C*eps*S.radius p*|p.1|^δ := by
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  let U := min UC 1
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min (1/16 : ℝ) eP)
  refine ⟨2*Real.sqrt BC,by positivity,U,lt_min hUC one_pos,e,
    lt_min heC (lt_min (by norm_num) (by dsimp [eP]; positivity)),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE δ p hp
  have huC : uIn ∈ Ico (-UC) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have heC' : eps ∈ Ioo (0:ℝ) (min eC (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hP : eps ≤ eP := he.2.le.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have h16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hu1 : -1 ≤ uIn := by have h := min_le_right UC (1:ℝ); linarith only [h,hu.1]
  let D := S.domainEps
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 h16 hu1 hP
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hdg := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
  let f := scalarDifference S.phi S.phiEps eps
  have hf : ContDiffOn ℝ 2 f D :=
    (S.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
      (contDiffOn_const.mul ((S.solution.2.2.2.2.1.of_le (by norm_num)).mono hsub))
  have hz : f (p.1,p.1) = 0 := by
    dsimp [f,scalarDifference]
    rw [(hdE.2 _ hdg rfl).2.1,(hdB.2 _ (hsub hdg) rfl).2.1]
    simp only [phiCenterLog]
    ring
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hg : p.2-p.1 ≤ 4*S.radius p := by
    have hBg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (1/2 : ℝ) ≤ partialV D S.radius (p.1,t) := by
      have htD := hseg t ht'
      have htB := hsub htD
      rw [Model2.partialV_subset hsub hs.2.1 htD
        (S.solution.2.2.2.1.differentiableOn (by norm_num) _ htB)]
      rw [hdomB]
      exact Prio7.rr63B_backgroundOutgoingLower hK hL.le (hdomB ▸ S.solution)
        (hdomB ▸ hdB) _ (hdomB ▸ htB)
    have hi := Energy2.integral_partialV_segment hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      (a := p.1) (b := p.2) (u := p.1)
      (by simpa only [uIcc_of_le hpR.2.2.1] using hseg)
    rw [(hdB.1 _ (hsub hdg)).2.mpr rfl,sub_zero] at hi
    have hcV := (contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn
    have hint : IntervalIntegrable (fun t => partialV D S.radius (p.1,t)) volume p.1 p.2 :=
      (hcV.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hpR.2.2.1
    have hmono := intervalIntegral.integral_mono_on hpR.2.2.1
      (intervalIntegrable_const (c := (1/2 : ℝ))) hint hBg
    rw [hi,intervalIntegral.integral_const,smul_eq_mul] at hmono
    linarith only [hmono,hpR.2.2.1]
  have hExponent : 2-c^2*(c^2+1)+(c^2*(c^2+1))*(1-c^2)/c^2-4*theta = 2*δ := by
    have hc' : c ≠ 0 := by
      intro hz
      norm_num [hz] at hc0
    dsimp [δ]
    field_simp
    <;> ring
  have heFlux := (HC c hc uIn huC eps heC' S hdomB hdomE hdB hdE p hp).1
  rw [hExponent] at heFlux
  have hh := rr63Db_c0_from_deltaEnergy hs.2.1 hf hpR.2.2.1 hpR.2.1
    ((hdB.1 p (hsub hp)).1) hBC.le he.1.le hseg hz hg
    (show deltaEnergy D f (uEps eps) (p.1,p.2) ≤ BC*eps^2*S.radius p*|p.1|^(2*δ)
      from by simpa only [Prod.mk.eta] using heFlux)
  simpa only [Prod.mk.eta] using hh

end CriticalCollapse.Prio7
