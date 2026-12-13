module

public import CriticalCollapse.Proofs.P66ExtA.PrescribedStripBridge
public import CriticalCollapse.Proofs.RrChainD.StripComparisonIdentification
public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.RrChainD.AttainedSeamGeometry
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 BnChainA BdFam DoubleNull GammaCe Geom Gcc258 Gt36 LocRi191
  P66ExtA RrChainC RrChainD Rrx294

set_option autoImplicit false

/-- Graph nodes RR-65-6 and BD-GBAR/BD-NPHI (BDFAM-CLOSE §§2.4–2.5).
Identification on the old closed strip transports all the Bondi comparison
families to the restriction of the full integral chart. The lapse uses the
same inverse Jacobian at both closed edges, including the zero ray. -/
theorem secondStrip_bondiFamilies_inFullIntegralChart
    {a t eps Λ v S V₀ q : ℝ} {B : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData B v S V₀)
    (hS : S < 0) (hV₀ : 0 < V₀)
    {K J : ℝ → ℝ} (hJ : ∀ z, HasDerivAt K (J z) z)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let w := tildeV eps q |t|
      (fun z => E.OmegaSq (t,z) / partialV E.domain E.radius (t,z))
    let f := Function.invFunOn w (Icc S 0)
    let F := Function.invFunOn w (Icc S V₀)
    let H := K ∘ F
    let D := strip2 a t (w S)
    let Ωstrip := fun p : ℝ × ℝ =>
      E.OmegaEpsSq (p.1,f p.2) * Real.exp (-coneLogJacobian E q (f p.2))
    let rstrip := fun p : ℝ × ℝ => E.radiusEps (p.1,f p.2)
    let φstrip := fun p : ℝ × ℝ => E.phiEps (p.1,f p.2)
    let Ωfull := outgoingChartLapse (Icc (w S) (w V₀)) H Ω
    let rfull := outgoingChartField H r
    let φfull := outgoingChartField H φ
    IsIncrDiffeoOn 4 w F (Icc S V₀) (Icc (w S) (w V₀)) →
    (∀ p ∈ strip2 a t S,
      Ω (p.1,K p.2) * derivWithin K (Icc S 0) p.2 = E.OmegaEpsSq p ∧
      r (p.1,K p.2) = E.radiusEps p ∧ φ (p.1,K p.2) = E.phiEps p) →
    (∀ k : KFamily, EqOn (k.value D Ωstrip rstrip φstrip)
      (k.value D Ωfull rfull φfull) D) ∧
    EqOn (bondiGammabar D rstrip) (bondiGammabar D rfull) D ∧
    EqOn (partialU D φstrip) (partialU D φfull) D := by
  intro w f F H D Ωstrip rstrip φstrip Ωfull rfull φfull hChart hFields
  let g := fun x => Real.exp (coneLogJacobian E q x)
  have hg : ContDiffOn ℝ 3 g (Icc S V₀) := (strip2G_actualLogJacobianC3 E).exp
  obtain ⟨_,_,_,_,_,_,_,_,hFTC,_⟩ :=
    integralCoordinate_chart hS.le hV₀ hg (fun x _ => Real.exp_pos _)
  have hIntegral : EqOn (fun z => ∫ x in (0 : ℝ)..z, g x) w (Icc S V₀) := by
    intro z hz
    apply intervalIntegral.integral_congr
    intro x hx
    have hxE := uIcc_subset_Icc ⟨hS.le,hV₀.le⟩ hz hx
    have hγ : 0 < E.OmegaSq (t,x) / partialV E.domain E.radius (t,x) :=
      div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hxE)) (E.dRadius_pos x hxE)
    change g x = _
    dsimp only [g,coneLogJacobian]
    rw [Real.exp_log (Real.rpow_pos_of_pos
      (div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr B.ha.ne) _)) hγ) _)]
  have hDeriv : ∀ z ∈ Icc S V₀, derivWithin w (Icc S V₀) z = g z := by
    intro z hz
    rw [← derivWithin_congr hIntegral (hIntegral hz)]
    exact hFTC z hz
  have hw₀ : w 0 = 0 := intervalIntegral.integral_same
  obtain ⟨_,hΩ,hr,hφ⟩ := exteriorStrip_negativeChart_eq_full
    (a := a) (b := t) hS hV₀ hw₀ hChart hDeriv hJ Ω r φ
  have hNegative := strip2G_actualChartC4 (a := q) E hS hV₀.le
  have hPoint (p : ℝ × ℝ) (hp : p ∈ D) : (p.1,f p.2) ∈ strip2 a t S :=
    ⟨hp.1,hp.2.1,hNegative.mapsTo_inv hp.2.2⟩
  have hProduct {p : ℝ × ℝ} (hp : p ∈ D) : p ∈ Icc a t ×ˢ Icc (w S) 0 :=
    ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
  apply strip2_bondiFamilies_congr
  · intro p hp
    exact (congrArg (fun x => x * Real.exp (-coneLogJacobian E q (f p.2)))
      (hFields _ (hPoint p hp)).1.symm).trans
        (by simpa only [g,Real.log_exp] using hΩ (hProduct hp))
  · intro p hp
    exact (hFields _ (hPoint p hp)).2.1.symm.trans (hr (hProduct hp))
  · intro p hp
    exact (hFields _ (hPoint p hp)).2.2.symm.trans (hφ (hProduct hp))

/-- Definition 6.2 and RR-65-6 (BDFAM-CLOSE §2.5). The attained strip
and the full-width mixed development share the incoming seam by centre
normalization and the outgoing traces by prescription. This identifies
the entire paired Bondi comparison on the full integral chart. -/
theorem secondStrip_bondiFamilies_of_attainedDevelopment
    {n : ℕ} (hn : 1 ≤ n) {Λ a t eps X X' v b vStar V₀ q : ℝ}
    {ψ K J : ℝ → ℝ} {XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hat : a < t) (htv : t < v) (hvb : v ≤ b) (hb : b < 0)
    (hStar : vStar ∈ Ioo v 0) (hV₀ : 0 < V₀)
    (hK : EqOn K (inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hChart : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0Vchart n t) V₀))
      (Icc (b0Vchart n t) V₀) (Icc t X))
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine ψ
      (fun p => Real.exp (mixedDatum t ψ XL p).2.1)
      (fun p => (mixedDatum t ψ XL p).1) (fun p => (mixedDatum t ψ XL p).2.2))
    (d' : BackwardDevelopment 3 Λ (kM a t X') (dataM a t X') centerLine ψ
      (fun p => Real.exp (mixedDatum t ψ XL' p).2.1)
      (fun p => (mixedDatum t ψ XL' p).1) (fun p => (mixedDatum t ψ XL' p).2.2))
    {B : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData B v (b0Vchart n v) V₀)
    (hCone : MapsTo (fun V => (t,V)) (Icc (b0Vchart n t) V₀) E.domain)
    (hTrace : ∀ V ∈ Icc (b0Vchart n t) V₀,
      d.radius (t,K V) = E.radius (t,V) ∧ d.scalar (t,K V) = (1-eps)*E.phi (t,V))
    (hTrace' : ∀ V ∈ Icc (b0Vchart n t) V₀,
      d'.radius (t,bnc01CommonCoordinate n vStar V) = E.radius (t,V) ∧
      d'.scalar (t,bnc01CommonCoordinate n vStar V) = (1-eps)*E.phi (t,V)) :
    let S := b0Vchart n v
    let T := strip2 a t S
    let H' := bnc01CommonCoordinate n vStar
    let w := tildeV eps q |t|
      (fun z => E.OmegaSq (t,z) / partialV E.domain E.radius (t,z))
    let f := Function.invFunOn w (Icc S 0)
    let F := Function.invFunOn w (Icc S V₀)
    let H := K ∘ F
    let D := strip2 a t (w S)
    let Ωstrip := fun p : ℝ × ℝ =>
      E.OmegaEpsSq (p.1,f p.2) * Real.exp (-coneLogJacobian E q (f p.2))
    let rstrip := fun p : ℝ × ℝ => E.radiusEps (p.1,f p.2)
    let φstrip := fun p : ℝ × ℝ => E.phiEps (p.1,f p.2)
    let Ωfull := outgoingChartLapse (Icc (w S) (w V₀)) H d.lapse
    let rfull := outgoingChartField H d.radius
    let φfull := outgoingChartField H d.scalar
    IsIncrDiffeoOn 4 w F (Icc S V₀) (Icc (w S) (w V₀)) →
    MapsTo (fun p => (p.1,K p.2)) T d.domain →
    MapsTo (fun p => (p.1,H' p.2)) T d'.domain →
    T ⊆ E.domainEps →
    (∀ p ∈ T, E.OmegaEpsSq p = d'.lapse (p.1,H' p.2)*derivWithin H' (Icc S 0) p.2 ∧
      E.radiusEps p = d'.radius (p.1,H' p.2) ∧ E.phiEps p = d'.scalar (p.1,H' p.2)) →
    (∀ k : KFamily, EqOn (k.value D Ωstrip rstrip φstrip)
      (k.value D Ωfull rfull φfull) D) ∧
    EqOn (bondiGammabar D rstrip) (bondiGammabar D rfull) D ∧
    EqOn (partialU D φstrip) (partialU D φfull) D := by
  intro S T H' w f F H D Ωstrip rstrip φstrip Ωfull rfull φfull
    hw hCover hCover' hStrip hPhysical
  have hv : v < 0 := hvb.trans_lt hb
  have hS : S < 0 := b0Vchart_neg hv
  have hSLeft : b0Vchart n t < S := (b0Vchart_lt_iff hn (htv.trans hv) hv).2 htv
  have hS₀ : S ∈ Icc (b0Vchart n t) V₀ := ⟨hSLeft.le,hS.le.trans hV₀.le⟩
  have hSlope := trace_hasDerivWithinAt hCone
    (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (hCone hS₀))
  have hSlopePos : 0 < partialV E.domain E.radius (t,S) :=
    E.dRadius_pos S ⟨le_rfl,hS₀.2⟩
  have hFields := strip2_prescribedPhysicalAgreement hn hΛ hat htv hvb hb hStar hV₀.le
    hK hJ hChart d d' E hSlope hSlopePos hTrace hTrace' hCover hCover' hStrip hPhysical
  exact secondStrip_bondiFamilies_inFullIntegralChart E hS hV₀ (fun V => (hJ V).1)
    d.lapse d.radius d.scalar hw hFields

/-- RR-65-6, BD-GBAR and BD-NPHI (BDFAM-CLOSE §2.5). Keeping
all six paired second-strip estimates transports the entire comparison
to the common integral chart. At both the zero ray and the other
paired points the two incoming comparisons use the full background
carrier, as required by the exterior transport. -/
theorem secondStrip_comparisons_andExteriorInputs
    {a t S eps eta α C : ℝ} {w : ℝ → ℝ}
    {Ωs rs φs Ωe re φe Ωb rb φb : ℝ × ℝ → ℝ} {Db : Set (ℝ × ℝ)}
    (hat : a < t) (hS : S < 0)
    (hw : MapsTo w (Icc S 0) (Icc (w S) 0)) (hw₀ : w 0 = 0)
    (hBackground : strip2 a t S ⊆ Db)
    (hrb : DifferentiableOn ℝ rb Db) (hφb : DifferentiableOn ℝ φb Db) :
    let D := strip2 a t (w S)
    let T := strip2 a t S
    (∀ k : KFamily, EqOn (k.value D Ωs rs φs) (k.value D Ωe re φe) D) →
    EqOn (bondiGammabar D rs) (bondiGammabar D re) D →
    EqOn (partialU D φs) (partialU D φe) D →
    (∀ u ∈ Icc a t, ∀ x ∈ Icc S 0,
      (∀ k : KFamily,
        |k.value D Ωs rs φs (u,w x) - k.scale eps * k.value T Ωb rb φb (u,x)| ≤
          C * eps * (|u| ^ (-k.weight-eta) + |w S| ^ (1/2 : ℝ)*|u| ^ (-20 : ℝ))) ∧
      |bondiGammabar D rs (u,w x) - bondiGammabar T rb (u,x)| ≤ C*eps*|u|^(2-eta) ∧
      |partialU D φs (u,w x) - (1-eps)*partialU T φb (u,x)| ≤ C*eps*|u|^(1-α-eta)) →
    (∀ u ∈ Icc a t, ∀ x ∈ Icc S 0, ∀ k : KFamily,
      |k.value D Ωe re φe (u,w x) - k.scale eps * k.value T Ωb rb φb (u,x)| ≤
        C * eps * (|u| ^ (-k.weight-eta) + |w S| ^ (1/2 : ℝ)*|u| ^ (-20 : ℝ))) ∧
    (∀ u ∈ Icc a t,
      |bondiGammabar (Icc a t ×ˢ Icc (w S) 0) re (u,0) - bondiGammabar Db rb (u,0)| ≤
        C*eps*|u|^(2-eta)) ∧
    (∀ u ∈ Icc a t, ∀ x ∈ Icc S 0,
      |bondiGammabar (Icc a t ×ˢ Icc (w S) 0) re (u,w x) - bondiGammabar Db rb (u,x)| ≤
        C*eps*|u|^(2-eta)) ∧
    ∀ u ∈ Icc a t, ∀ x ∈ Icc S 0,
      |partialU (Icc a t ×ˢ Icc (w S) 0) φe (u,w x) -
        (1-eps)*partialU Db φb (u,x)| ≤ C*eps*|u|^(1-α-eta) := by
  intro D T hK hG hN hRows
  have hT : UniqueDiffOn ℝ T := by
    rw [show T = Icc a t ×ˢ Icc S 0 from strip2_eq_prod a t S]
    exact (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc hS)
  have hOld {u x : ℝ} (hu : u ∈ Icc a t) (hx : x ∈ Icc S 0) : (u,x) ∈ T :=
    ⟨hu.1,hu.2,hx⟩
  have hNew {u x : ℝ} (hu : u ∈ Icc a t) (hx : x ∈ Icc S 0) : (u,w x) ∈ D :=
    ⟨hu.1,hu.2,hw hx⟩
  have hGB (u : ℝ) (hu : u ∈ Icc a t) (x : ℝ) (hx : x ∈ Icc S 0) :
      |bondiGammabar D re (u,w x) - bondiGammabar Db rb (u,x)| ≤ C*eps*|u|^(2-eta) := by
    have hRestore : bondiGammabar T rb (u,x) = bondiGammabar Db rb (u,x) :=
      congrArg (fun z : ℝ => -2*z)
        (Model2.partialU_subset hBackground hT (hOld hu hx) (hrb _ (hBackground (hOld hu hx))))
    rw [← hG (hNew hu hx), ← hRestore]
    exact (hRows u hu x hx).2.1
  have hNP (u : ℝ) (hu : u ∈ Icc a t) (x : ℝ) (hx : x ∈ Icc S 0) :
      |partialU D φe (u,w x) - (1-eps)*partialU Db φb (u,x)| ≤ C*eps*|u|^(1-α-eta) := by
    have he := (hRows u hu x hx).2.2
    rw [hN (hNew hu hx), Model2.partialU_subset hBackground hT
      (hOld hu hx) (hφb _ (hBackground (hOld hu hx)))] at he
    exact he
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu x hx k
    rw [← hK k (hNew hu hx)]
    exact (hRows u hu x hx).1 k
  all_goals rw [← strip2_eq_prod a t (w S)]
  · intro u hu
    simpa only [hw₀] using hGB u hu 0 ⟨hS.le,le_rfl⟩
  · exact hGB
  · exact hNP

end CriticalCollapse.NonColl
