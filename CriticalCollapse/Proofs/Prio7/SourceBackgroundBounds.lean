module

public import CriticalCollapse.Proofs.Prio7.BackgroundScalarJets
public import CriticalCollapse.Proofs.Prio7.BackgroundGeometryJets

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe RiEps Ri211 Elem Rrx294

/-- Graph node RR-63-DC2 (RR-63D-C2, sections 3.1 and 5.1):
source-uniform background scalar, radius and lapse bounds on the entire
actual epsilon region, with every derivative taken within that region.
The z-1 background inclusion and all derivative restrictions are proved;
no analytic supplier or named unproved predecessor is assumed. The
coefficient and background cutoff precede the original source thresholds,
cone/epsilon indices and standing prescribed solution/data. -/
theorem rr63Dc2_sourceBackgroundBounds {n : ℕ} {L : ℝ}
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
    ∀ p ∈ D,
      |partialU D S.phi p| ≤ B/|p.1| ∧
      |partialV D S.phi p| ≤ B*|p.1*p.2|^(-1/2 : ℝ) ∧
      |partialV D (partialV D S.phi) p| ≤
        B*(|p.1|^(-1/2 : ℝ)*|p.2|^(-3/2 : ℝ)+
          S.radius p*|p.1|^(c^2)*|p.2|^(-c^2-1)) ∧
      |partialU D (partialV D (partialV D S.phi)) p| ≤
        B*(|p.1*p.2|^(-3/2 : ℝ)+|p.1|^(c^2)*|p.2|^(-c^2-1)) ∧
      0 ≤ S.radius p ∧ S.radius p ≤ |p.1| ∧
      1/2 ≤ partialV D S.radius p ∧ partialV D S.radius p ≤ 3/4 ∧
      1/4 ≤ -partialU D S.radius p ∧ -partialU D S.radius p ≤ 3/4 ∧
      |S.OmegaSq p| ≤ B*|p.1/p.2|^(c^2) ∧
      |partialV D (partialV D S.radius) p| ≤
        B*S.radius p*|p.1/p.2|^(c^2+1) ∧
      |partialU D (fun q => Real.log (S.OmegaSq q)) p| ≤ B/|p.1| := by
  obtain ⟨BS,hBS,US,hUS,hUS1,HS⟩ := rr63Dc2_backgroundScalarJets hn hL
  obtain ⟨BG,hBG,UG,hUG,hUG1,HG⟩ := rr63Dc2_backgroundGeometryJets hn hL
  let U := min US UG
  let B := BS+BG
  have hBS0 : 0 ≤ BS := by linarith only [hBS]
  have hBG0 : 0 ≤ BG := by linarith only [hBG]
  have hBSB : BS ≤ B := by dsimp [B]; linarith only [hBG0]
  have hBGB : BG ≤ B := by dsimp [B]; linarith only [hBS0]
  refine ⟨B,by dsimp [B]; linarith only [hBS,hBG],U,lt_min hUS hUG,
    (min_le_left _ _).trans hUS1,?_⟩
  intro uRR epsRR huRR heRR heP4 c hc uIn hu eps he S hdom hdomE hd D p hp
  have hcut : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,huRR]
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans heRR
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdom,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hcR.1 hcR.2 he.1 he16
      (by have := hcut.trans ((min_le_left _ _).trans hUS1); linarith only [this,neg_abs_le uIn])
      ((he.2.trans_le (min_le_left _ _)).le.trans heP4)
  have hsB := S.solution
  have hdB := hd
  rw [hdom] at hsB hdB
  have hs := HS c uIn hc hu.2 (hcut.trans (min_le_left _ _))
    S.OmegaSq S.radius S.phi hsB hdB p (hdom ▸ hsub hp)
  have hg := HG c uIn hc hu.2 (hcut.trans (min_le_right _ _))
    S.OmegaSq S.radius S.phi hsB hdB p (hdom ▸ hsub hp)
  rw [← hdom] at hs hg
  have es := rr63Dc2_restrictedScalarJets hsub S.solution.2.1 S.solutionEps.2.1
    S.solution.2.2.2.2.1 p hp
  have er := rr63Dc2_restrictedScalarJets hsub S.solution.2.1 S.solutionEps.2.1
    (S.solution.2.2.2.1.of_le (by norm_num)) p hp
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (S.OmegaSq q)) S.domain :=
    S.solution.2.2.1.log (fun q hq => (S.solution.2.2.2.2.2.1 q hq).ne')
  have el := rr63Dc2_restrictedScalarJets hsub S.solution.2.1 S.solutionEps.2.1 hlog p hp
  rw [← es.1,← es.2.1,← es.2.2.1,← es.2.2.2] at hs
  rw [← er.1,← er.2.1,← er.2.2.1,← el.1] at hg
  obtain ⟨su,sv,svv,suvv⟩ := hs
  obtain ⟨hr,hrU,rvL,rvU,ruL,ruU,hO,hrvv,hl⟩ := hg
  refine ⟨su.trans ?_,sv.trans ?_,svv.trans ?_,suvv.trans ?_,hr,hrU,
    rvL,rvU,ruL,ruU,hO.trans ?_,hrvv.trans ?_,hl.trans ?_⟩
  all_goals gcongr

end CriticalCollapse.Prio7
