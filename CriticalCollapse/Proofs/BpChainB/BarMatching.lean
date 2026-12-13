module

public import CriticalCollapse.Proofs.BpChainB.BarGeometry
public import CriticalCollapse.Proofs.BpChainB.ConeMatching
public import CriticalCollapse.Proofs.Bpx292.GaugeCones
public import CriticalCollapse.Proofs.BpTheta2.BPTheta

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom

/-- BP-PERT-LOC#exact-representations,:
the source exponent is p=5 in BP-FAM. The exact theta shift holds for every
real lambda on every frozen-model development of those data. -/
theorem initial_theta_shift_real {Λ R vStar lam : ℝ}
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hd : IsDevelopment 3 Λ R (phiLam datum vStar lam) D O r phi) :
    ∀ v ∈ Icc vStar (2*R),
      renormDvPhi D r phi (0,v)-renormDvPhi D0 r0 phi0 (0,v) = lam*(v-vStar)^5 := by
  have hdatum : ContDiffOn ℝ 3 datum (Icc 0 R) := by
    have hc := hd0.2.2.2.2.2.1.2.2.2.2.1.comp
      (show ContDiffOn ℝ 3 (fun x : ℝ => ((0,2*x) : ℝ × ℝ)) (Icc 0 R) by fun_prop)
      (fun x hx => hd0.2.2.2.2.1 ⟨rfl,by linarith only [hx.1],by linarith only [hx.2]⟩)
    exact hc.congr (fun x hx => by
      have h := (hd0.2.2.2.2.2.2.2.2 (0,2*x) ⟨rfl,by linarith only [hx.1],by linarith only [hx.2]⟩).2
      simpa using h.symm)
  intro v hv
  have hvFull : v ∈ Icc 0 (2*R) := ⟨hvStar.1.le.trans hv.1,hv.2⟩
  have hs := BpTheta2.bpTheta_closedExterior (lambda := lam)
    (by linarith only [hvStar.1] : 0 < vStar/2)
    (by linarith only [hvStar.2] : vStar/2 < R) hdatum
    (show v/2 ∈ Icc (vStar/2) R from ⟨by linarith only [hv.1],by linarith only [hv.2]⟩)
  dsimp only [renormDvPhi]
  rw [(BpTheta2.gt06_coneRadiusAndScalar hd (p := (0,v)) ⟨rfl,hvFull.1,hvFull.2⟩).1,
    (BpTheta2.gt06_coneRadiusAndScalar hd0 (p := (0,v)) ⟨rfl,hvFull.1,hvFull.2⟩).1,
    BpTheta2.gt06_coneScalarDerivative hd hvFull,
    BpTheta2.gt06_coneScalarDerivative hd0 hvFull,
    BpTheta2.gt06_coneRadiusDerivative hd hvFull,
    BpTheta2.gt06_coneRadiusDerivative hd0 hvFull]
  change Real.sqrt (v/2)*(derivWithin (BpTheta2.family datum (vStar/2) lam) (Icc 0 R) (v/2)/2)/(1/2)-
    Real.sqrt (v/2)*(derivWithin datum (Icc 0 R) (v/2)/2)/(1/2) = _
  rw [show 2*(v/2-vStar/2) = v-vStar by ring] at hs
  nlinarith only [hs]

/-- BP-PERT-LOC#exact-representations,:
the complete original-model reduction supplies all incoming bar-field and
one-sided radius-derivative matching. Both initial cone radius normalizations
and the exact outgoing theta shift are derived, rather than assumed. -/
theorem bar_cone_matching_of_reduction {Λ R vStar lam : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm : IsMaximalDevelopment 3 Λ R (phiLam datum vStar lam) D O r phi)
    (hBPRed : (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn O O0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn phi phi0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint R D (vStar, vStar) ∧ FormsSingularity R D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      O (u, vStar) = O0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      phi (u, vStar) = phi0 (u, vStar))) :
    let E := barD r0 vStar D0
    let F := barD r0 vStar D
    let Ob := barO r0 vStar O0
    let Ol := barO r0 vStar O
    let rb := barPull r0 vStar r0
    let rl := barPull r0 vStar r
    let pb := barPull r0 vStar phi0
    let pl := barPull r0 vStar phi
    (∀ u ∈ Ico (-vStar) 0,
      (u,0) ∈ F ∧ (u,0) ∈ E ∧
      Ol (u,0) = Ob (u,0) ∧ rl (u,0) = rb (u,0) ∧ pl (u,0) = pb (u,0) ∧
      partialV F rl (u,0) = partialV E rb (u,0)) ∧
    (∀ v ∈ Icc 0 (2*R-vStar),
      (-vStar,v) ∈ F ∧ (-vStar,v) ∈ E ∧
      rl (-vStar,v) = (v-(-vStar))/2 ∧ rb (-vStar,v) = (v-(-vStar))/2 ∧
      renormDvPhi F rl pl (-vStar,v)-renormDvPhi E rb pb (-vStar,v) = lam*v^5) := by
  dsimp only
  have hzero : phiLam datum vStar 0 = datum := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam datum vStar 0) D0 O0 r0 phi0 := hzero.symm ▸ hm0
  have hu0 : ∀ p ∈ D0, p.1 < vStar := fun p hp => (hD0 ▸ hp).2
  have hline0 : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ D0 := by
    intro u hu
    rw [hD0]
    exact ⟨⟨hu.1,hu.2.le,hvStar.2.le⟩,hu.2⟩
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD0 hm0 lam hm hBPRed.2.2.1
  have hcov0 := bpGauge_covariance_of_domain hΛ hvStar hD0 hm0 0 hm00 hu0
  have hnorm := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD0 hm0 lam hm hBPRed.2.2.2
  have hnorm0 := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD0 hm0 0 hm00
    (fun u hu => ⟨hline0 u hu,rfl,rfl,rfl⟩)
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD0
  have hmap : ∀ u ∈ Ico (-vStar) 0,
      barMap r0 vStar (incomingInverse r0 vStar u,vStar) = (u,0) := by
    intro u hu
    exact Prod.ext (hf.rightInvOn hu) (by simp [barMap])
  constructor
  · intro u hu
    have hi := hf.mapsTo_inv hu
    have hvd := (hcov.2 _ (hBPRed.2.2.2 _ hi).1 le_rfl).2.2.1
    have hvd0 := (hcov0.2 _ (hline0 _ hi) le_rfl).2.2.1
    rw [hmap u hu] at hvd hvd0
    refine ⟨(hnorm.1 u hu).1,(hnorm0.1 u hu).1,?_,?_,?_,?_⟩
    · dsimp only [barO,barPull]
      rw [zero_add,(hBPRed.2.2.2 _ hi).2.1]
    · dsimp only [barPull]
      rw [zero_add,(hBPRed.2.2.2 _ hi).2.2.1]
    · dsimp only [barPull]
      rw [zero_add,(hBPRed.2.2.2 _ hi).2.2.2]
    · rw [hvd,hvd0]
      apply bpRed_partialV hvStar.1 hvStar.2 hD0 hm0 lam hm hBPRed.1.1 hBPRed.1.2.2.1
      refine ⟨⟨hi.1,hi.2.le,by linarith⟩,?_⟩
      intro he
      have he' := congrArg Prod.fst (mem_singleton_iff.mp he)
      exact hi.2.ne he'
  · intro v hv
    obtain ⟨-, -, hz, -⟩ := bpGauge_regularity hΛ hvStar.1 hvStar.2 hm0.1 hD0
    have hpC : (0,v+vStar) ∈ initialCone R :=
      ⟨rfl,by linarith only [hv.1,hvStar.1],by linarith only [hv.2]⟩
    have hmap0 : barMap r0 vStar (0,v+vStar) = (-vStar,v) := by
      exact Prod.ext hz (by dsimp [barMap]; ring)
    have htheta := (hcov.2 _ (hm.1.2.2.2.2.1 hpC)
      (by change vStar ≤ v+vStar; linarith only [hv.1])).2.2.2.2.1
    have htheta0 := (hcov0.2 _ (hm0.1.2.2.2.2.1 hpC)
      (by change vStar ≤ v+vStar; linarith only [hv.1])).2.2.2.2.1
    rw [hmap0] at htheta htheta0
    refine ⟨(hnorm.2.1 v hv).1,(hnorm0.2.1 v hv).1,
      by linarith only [(hnorm.2.1 v hv).2],by linarith only [(hnorm0.2.1 v hv).2],?_⟩
    change barTheta r0 vStar D r phi (-vStar,v)-barTheta r0 vStar D0 r0 phi0 (-vStar,v) = _
    rw [htheta,htheta0]
    simpa only [add_sub_cancel_right] using initial_theta_shift_real hvStar hm0.1 hm.1
      (v+vStar) ⟨by linarith only [hv.1],by linarith only [hv.2]⟩

end CriticalCollapse.BpChainB
