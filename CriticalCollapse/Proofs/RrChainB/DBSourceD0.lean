module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapSource

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DB, clause D0 (RR-63D-64C1 §1.3): the full Region I bootstrap
supplies the scalar difference energy used in the centre-to-point
Cauchy–Schwarz argument. Radius comparison, the zero trace and segment
containment follow from the same prescribed source fields. -/
theorem rr63Db_sourceD0 {n : ℕ} {L theta : ℝ}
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
      let alpha := c^2*(c^2+1)
      let delta := 1+alpha/(2*c^2)-alpha
      ∀ p ∈ S.domainEps,
        |scalarDifference S.phi S.phiEps eps p| ≤ C*eps*S.radius p*|p.1|^(delta-2*theta) := by
  obtain ⟨B,hB,U,hU,e,he,H⟩ := rr63C_sourceContract hn hL ht
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let epsRR := min e (min (1/16) eP)
  let uRR := min U 1
  refine ⟨2*Real.sqrt B,by positivity,uRR,lt_min hU one_pos,
    epsRR,lt_min he (lt_min (by norm_num) (by dsimp [eP]; positivity)),?_⟩
  intro c hc uIn hu eps heps S hdomB hdomE hdB hdE alpha delta p hp
  let D := S.domainEps
  let a := uEps eps
  let f := scalarDifference S.phi S.phiEps eps
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hu1 : -1 ≤ uIn := (neg_le_neg (min_le_right _ _)).trans hu.1
  have he1 := heps.2.trans_le (min_le_right _ _)
  have heB := heps.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he16 : eps ≤ 1/16 :=
    heps.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heP : eps ≤ eP :=
    heps.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : D ⊆ S.domain := by
    rw [show D = S.domainEps from rfl,hdomE,hdomB]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 heps.1 he16 hu1 heP
  have hpD : p ∈ regionIEps uIn a c L eps := hdomE ▸ hp
  have hseg (v : ℝ) (hv : v ∈ Icc p.1 p.2) : (p.1,v) ∈ D := by
    rw [show D = S.domainEps from rfl,hdomE]
    exact ⟨hpD.1,hpD.2.1,hv.1,hv.2.trans hpD.2.2.2⟩
  have hctr := hseg p.1 ⟨le_rfl,hpD.2.2.1⟩
  have hz : f (p.1,p.1) = 0 := by
    have hφB := (hdB.2 (p.1,p.1) (hsub hctr) rfl).2.1
    have hφE := (hdE.2 (p.1,p.1) hctr rfl).2.1
    dsimp only [f,scalarDifference]
    rw [hφE,hφB]
    simp only [phiCenterLog]
    ring
  have hsB := LocRi191.gtContU_solution_two S.solution
  have hgeom := rr63Dc2I2_backgroundRadiusGeometry (uE := a)
    (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le
    (hdomB ▸ hsB) (hdomB ▸ hdB) p (hdomB ▸ hsub hp)
  have hfB := (S.solution.2.2.2.2.1.of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).mono hsub
  have hfE := S.solutionEps.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hf : ContDiffOn ℝ 2 f D := hfE.sub (contDiffOn_const.mul hfB)
  have Hpp := (H c hc uIn huU eps ⟨heps.1,lt_min heB he1⟩ S hdomB hdomE hdB hdE p hp).1
  have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
  have hExp : 2*(delta-2*theta) = 2-alpha+alpha*(1-c^2)/c^2-4*theta := by
    dsimp only [delta,alpha]
    field_simp [hcn]
    ring
  have hE : deltaEnergy D f a p ≤ B*eps^2*S.radius p*|p.1|^(2*(delta-2*theta)) := by
    rw [hExp]
    exact Hpp
  exact rr63Db_c0_from_deltaEnergy S.solutionEps.2.1 hf
    hpD.2.2.1 hpD.2.1 hgeom.1 hB.le heps.1.le hseg hz hgeom.2.1 hE

end CriticalCollapse.RrChainB
