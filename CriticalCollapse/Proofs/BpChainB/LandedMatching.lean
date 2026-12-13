module

public import CriticalCollapse.Proofs.BpChainB.BarMatching
public import CriticalCollapse.Proofs.Prio17.ExactSource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom

/-- BP-PERT-LOC,: all initial matching
and normalization clauses on the literal source coordinate chart, using
the landed Prio17 agreement and one-sided derivative lemmas. No BP-RED
or matching hypothesis is assumed. -/
theorem landed_bar_cone_matching {p : ℕ} (hp : 2 ≤ p) {Λ R vStar lam : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p datum vStar lam) D O r phi) :
    let E := barD r0 vStar D0
    let F := barD r0 vStar (D ∩ {q | q.1 < vStar})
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
      renormDvPhi F rl pl (-vStar,v)-renormDvPhi E rb pb (-vStar,v) = lam*v^p) := by
  dsimp only
  let DC := D ∩ {q : ℝ × ℝ | q.1 < vStar}
  have hdC := Prio17.development_before hvStar.1 hm.1
  have hDuC : ∀ q ∈ DC, q.1 < vStar := fun _ hq => hq.2
  have ha := Prio17.bpRed_agreement (p := p) hΛ hvStar ⟨hD0,hm0⟩ lam (by exact hm)
  have hj := Prio17.bpRed_firstDerivatives (p := p) hΛ hvStar ⟨hD0,hm0⟩ lam (by exact hm)
  have hlineC : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ DC ∧
      O (u,vStar) = O0 (u,vStar) ∧ r (u,vStar) = r0 (u,vStar) ∧ phi (u,vStar) = phi0 (u,vStar) :=
    fun u hu => ⟨⟨(ha.2 u hu).1,hu.2⟩,(ha.2 u hu).2⟩
  have hu0 : ∀ p ∈ D0, p.1 < vStar := fun p hp => (hD0 ▸ hp).2
  have hline0 : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ D0 := by
    intro u hu
    rw [hD0]
    exact ⟨⟨hu.1,hu.2.le,hvStar.2.le⟩,hu.2⟩
  have hcov := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hdC hDuC
  have hcov0 := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hm0.1 hu0
  have hnorm := Prio17.bpGauge_coneNormalizations_development hΛ hvStar hD0 hm0 hdC hlineC
  have hnorm0 := Prio17.bpGauge_coneNormalizations_development hΛ hvStar hD0 hm0 hm0.1
    (fun u hu => ⟨hline0 u hu,rfl,rfl,rfl⟩)
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD0
  have hmap : ∀ u ∈ Ico (-vStar) 0,
      barMap r0 vStar (incomingInverse r0 vStar u,vStar) = (u,0) := by
    intro u hu
    exact Prod.ext (hf.rightInvOn hu) (by simp [barMap])
  constructor
  · intro u hu
    have hi := hf.mapsTo_inv hu
    have hvd := (hcov.2 _ (hlineC _ hi).1 le_rfl).2.2.1
    have hvd0 := (hcov0.2 _ (hline0 _ hi) le_rfl).2.2.1
    rw [hmap u hu] at hvd hvd0
    refine ⟨(hnorm.1 u hu).1,(hnorm0.1 u hu).1,?_,?_,?_,?_⟩
    · dsimp only [barO,barPull]
      rw [zero_add,(ha.2 _ hi).2.1]
    · dsimp only [barPull]
      rw [zero_add,(ha.2 _ hi).2.2.1]
    · dsimp only [barPull]
      rw [zero_add,(ha.2 _ hi).2.2.2]
    · rw [hvd,hvd0]
      have hpQ : (incomingInverse r0 vStar u,vStar) ∈ domainOfDependence (vStar/2) \ {(vStar,vStar)} := by
        refine ⟨⟨hi.1,hi.2.le,by linarith⟩,?_⟩
        intro he
        exact hi.2.ne (congrArg Prod.fst (mem_singleton_iff.mp he))
      have hsub := partialV_subset (inter_subset_left : DC ⊆ D) hdC.2.2.2.2.2.1.2.1
        (hlineC _ hi).1 (hm.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) _ (ha.2 _ hi).1)
      exact hsub.trans (hj _ hpQ).2.1.2
  · intro v hv
    refine ⟨(hnorm.2.1 v hv).1,(hnorm0.2.1 v hv).1,
      by linarith only [(hnorm.2.1 v hv).2],by linarith only [(hnorm0.2.1 v hv).2],?_⟩
    exact Prio17.theta_bar_cone_shift_development hp hΛ hvStar hm0 hD0 lam hdC hDuC hv

end CriticalCollapse.BpChainB
