module

public import CriticalCollapse.Proofs.C3xK.CentreParity
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Model.IsDevelopment

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt Gt36Q.Gluing

/-- Graph node BN-12, mass transfer in the common gauge
: the mass on a smaller triangle
equals the source-piece mass at every common point. All derivatives
are taken within their respective closed domains. -/
theorem bn12_mass_transfer {Λ rIn : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω r φ Ωs rs φs : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hS : IsDoubleNullSolution 3 Λ S Ωs rs φs)
    (hTD : domainOfDependence rIn ⊆ D) (hSD : S ⊆ D)
    (hT : UniqueDiffOn ℝ (domainOfDependence rIn))
    (eΩ : EqOn Ω Ωs S) (er : EqOn r rs S)
    {p : ℝ × ℝ} (hpT : p ∈ domainOfDependence rIn) (hpS : p ∈ S) :
    hawkingMass Λ (domainOfDependence rIn) Ω r p = hawkingMass Λ S Ωs rs p := by
  have dr := hs.2.2.2.1.differentiableOn (by norm_num) p (hTD hpT)
  have huT := Model2.partialU_subset hTD hT hpT dr
  have hvT := Model2.partialV_subset hTD hT hpT dr
  have huS : partialU S r p = partialU D r p :=
    Model2.partialU_subset hSD hS.2.1 hpS dr
  have hvS : partialV S r p = partialV D r p :=
    Model2.partialV_subset hSD hS.2.1 hpS dr
  have hu : partialU (domainOfDependence rIn) r p = partialU S rs p :=
    huT.trans (huS.symm.trans (DoubleNull.partialU_congr er hpS))
  have hv : partialV (domainOfDependence rIn) r p = partialV S rs p :=
    hvT.trans (hvS.symm.trans (DoubleNull.partialV_congr er hpS))
  simp only [hawkingMass, eΩ hpS, er hpS, hu, hv]

/-- Graph node BN-12, concrete common-gauge gluing
: the backward and forward source
solutions with regular centres and identical full outgoing data yield
a classical C³ development on the entire finite triangle. The landed
BN-09 theorem proves C³/C⁴ across the seam; equation pasting proves
all five frozen equations, and restriction preserves the centre mass
also at the top vertex. These are source-piece inputs, not a presumed
development on the target triangle. -/
theorem bn12_glued_development {Λ rIn c b : ℝ} {d : ℝ → ℝ}
    {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hrIn : 0 < rIn) (hc : 0 < c) (hcb : c < b) (hmargin : 2*rIn < b)
    (hB : IsDoubleNullSolution 3 Λ (centreLeftPiece 0 c b) ΩB rB φB)
    (hF : IsDoubleNullSolution 3 Λ (centreTriangle c b) ΩF rF φF)
    (hRCB : GluingRegularCentre Λ (centreLeftPiece 0 c b) ΩB rB)
    (hRCF : GluingRegularCentre Λ (centreTriangle c b) ΩF rF)
    (hΩ : ∀ v ∈ Icc c b, ΩB (c,v)=ΩF (c,v))
    (hr : ∀ v ∈ Icc c b, rB (c,v)=rF (c,v))
    (hφ : ∀ v ∈ Icc c b, φB (c,v)=φF (c,v))
    (hdata : ∀ v ∈ Icc 0 (2*rIn), rB (0,v)=v/2 ∧ φB (0,v)=d (v/2)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩB (domainOfDependence rIn ∩ {p | p.1 ≤ c}) ∧
      EqOn Ω ΩF (domainOfDependence rIn ∩ {p | c ≤ p.1}) ∧
      EqOn r rB (domainOfDependence rIn ∩ {p | p.1 ≤ c}) ∧
      EqOn r rF (domainOfDependence rIn ∩ {p | c ≤ p.1}) ∧
      EqOn φ φB (domainOfDependence rIn ∩ {p | p.1 ≤ c}) ∧
      EqOn φ φF (domainOfDependence rIn ∩ {p | c ≤ p.1}) ∧
      IsDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ := by
  obtain ⟨Ω,r,φ,eΩB,eΩF,erB,erF,eφB,eφF,hΩc,hrc,hφc⟩ :=
    C3xK.bn09_triangular_gluing hc hcb hB hF hRCB hRCF hΩ hr hφ
  have hBL : centreLeftPiece 0 c b ⊆ centreTriangle 0 b := inter_subset_left
  have hFR : centreTriangle c b ⊆ centreTriangle 0 b := by
    intro p hp
    exact ⟨hc.le.trans hp.1,hp.2⟩
  have hcover : centreLeftPiece 0 c b ∪ centreTriangle c b = centreTriangle 0 b := by
    apply Subset.antisymm (union_subset hBL hFR)
    intro p hp
    rcases le_total p.1 c with h | h
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨h,hp.2⟩
  have hsol : IsDoubleNullSolution 3 Λ (centreTriangle 0 b) Ω r φ := by
    rw [← hcover] at hΩc hrc hφc ⊢
    exact B0ChainA.glue_solution_of_field_agreement hB hF
      ⟨eΩB,erB,eφB⟩ ⟨eΩF,erF,eφF⟩ hΩc hrc hφc
  have hTD : domainOfDependence rIn ⊆ centreTriangle 0 b := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans hmargin.le⟩
  have hT : UniqueDiffOn ℝ (domainOfDependence rIn) :=
    uniqueDiffOn_centreTriangle (by linarith : (0:ℝ) < 2*rIn)
  have hTB : domainOfDependence rIn ∩ {p | p.1 ≤ c} ⊆ centreLeftPiece 0 c b :=
    fun _ hp => ⟨hTD hp.1,hp.2⟩
  have hTF : domainOfDependence rIn ∩ {p | c ≤ p.1} ⊆ centreTriangle c b :=
    fun _ hp => ⟨hp.2,(hTD hp.1).2⟩
  refine ⟨Ω,r,φ,eΩB.mono hTB,eΩF.mono hTF,erB.mono hTB,erF.mono hTF,
    eφB.mono hTB,eφF.mono hTF,hrIn,Subset.rfl,⟨univ,isOpen_univ,by simp⟩,
    ?_,?_,Model2.isDoubleNullSolution_mono hsol hTD hT,?_,?_,?_⟩
  · intro p hp q hq _ _
    exact hq
  · intro p hp
    exact ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩
  · intro p hp
    have hside : p.1 ≤ p.2 := hp.2.1
    rcases le_total p.1 c with hpc | hpc
    · have hpB : p ∈ centreLeftPiece 0 c b := hTB ⟨hp,hpc⟩
      rw [erB hpB]
      by_cases hcentre : p.1=p.2
      · have hz : rB p=0 := by
          have he : p=(p.1,p.1) := Prod.ext rfl hcentre.symm
          rw [he]
          exact hRCB.radiusZero _ (he ▸ hpB)
        exact ⟨hz.ge,fun _ => hcentre,fun _ => hz⟩
      · have hpos := hRCB.radiusPositive p hpB (lt_of_le_of_ne hside hcentre)
        exact ⟨hpos.le,fun hz => (hpos.ne' hz).elim,fun he => (hcentre he).elim⟩
    · have hpF : p ∈ centreTriangle c b := hTF ⟨hp,hpc⟩
      rw [erF hpF]
      by_cases hcentre : p.1=p.2
      · have hz : rF p=0 := by
          have he : p=(p.1,p.1) := Prod.ext rfl hcentre.symm
          rw [he]
          exact hRCF.radiusZero _ (he ▸ hpF)
        exact ⟨hz.ge,fun _ => hcentre,fun _ => hz⟩
      · have hpos := hRCF.radiusPositive p hpF (lt_of_le_of_ne hside hcentre)
        exact ⟨hpos.le,fun hz => (hpos.ne' hz).elim,fun he => (hcentre he).elim⟩
  · intro p hp hcentre
    have he : p=(p.1,p.1) := Prod.ext rfl hcentre.symm
    rcases le_total p.1 c with hpc | hpc
    · have hpB := hTB ⟨hp,hpc⟩
      rw [bn12_mass_transfer hsol hB hTD hBL hT eΩB erB hp hpB,he]
      exact hRCB.massZero _ (he ▸ hpB)
    · have hpF := hTF ⟨hp,hpc⟩
      rw [bn12_mass_transfer hsol hF hTD hFR hT eΩF erF hp hpF,he]
      exact hRCF.massZero _ (he ▸ hpF)
  · intro p hp
    have hpT : p ∈ domainOfDependence rIn := by
      exact ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩
    have hpB := hTB ⟨hpT,by change p.1 ≤ c; rw [hp.1]; exact hc.le⟩
    rw [erB hpB,eφB hpB]
    have he : p=(0,p.2) := Prod.ext hp.1 rfl
    rw [he]
    exact hdata p.2 ⟨hp.2.1,hp.2.2⟩

end CriticalCollapse.BnChainC
