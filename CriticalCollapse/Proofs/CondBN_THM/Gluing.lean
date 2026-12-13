module

public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
import CriticalCollapse.Proofs.C3xK.CentreParity
import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
import CriticalCollapse.Proofs.Model2.DiffeoOf
import CriticalCollapse.Proofs.DoubleNull.GT32
import CriticalCollapse.Proofs.GammaCe.GammaFormula
import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section

namespace CriticalCollapse.Cond.BNThm

open Set Function Geom DoubleNull CentreExt Gt36Q.Gluing BnChainB Elem LocRi191 CextO

set_option autoImplicit false

-- Specialize the source gauge assembly in BnChainB/Gauge{,Domains,Data}.lean
-- and BnChainC/{Development,GaugeDevelopment}.lean to the retained cone.
/-- Graph node BN-11(i), the actual area-radius model gauge
. Its C4 inverse is constructed from
C4 radius and the positive within-cone derivative. -/
private theorem bn11_model_gauge {u a b : ℝ} {r : ℝ × ℝ → ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 4 (fun x => r (u,x)) (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin (fun y => r (u,y)) (Icc a b) x)
    (hcentre : r (u,a) = 0) :
    let G := fun x => 2*r (u,x)
    IsIncrDiffeoOn 4 G (Function.invFunOn G (Icc a b)) (Icc a b)
      (Icc 0 (2*r (u,b))) ∧ G a = 0 := by
  intro G
  have hG : ContDiffOn ℝ 4 G (Icc a b) := contDiffOn_const.mul hr
  have hGp : ∀ x ∈ Icc a b, 0 < derivWithin G (Icc a b) x := by
    intro x hx
    have he := ((hr.differentiableOn (by norm_num) x hx).hasDerivWithinAt.const_mul 2).derivWithin
      (uniqueDiffOn_Icc hab x hx)
    change derivWithin G (Icc a b) x = _ at he
    rw [he]
    exact mul_pos (by norm_num) (hpos x hx)
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩ hG (by norm_num) hGp
  have hGa : G a = 0 := by dsimp [G]; rw [hcentre]; ring
  have himage : G '' Icc a b = Icc 0 (2*r (u,b)) := by
    rw [hG.continuousOn.image_Icc_of_monotoneOn hab.le hd.strictMonoOn.monotoneOn,hGa]
  exact ⟨by rwa [← himage],hGa⟩

/-- Graph node BN-11(ii), the source coordinate composition H=G o g^-1
. Both forward and inverse C4 regularity
are proved, and the common-cone identity is retained. -/
private theorem bn11_composed_gauge {I J K : Set ℝ} {G Gi g gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi I K) (hg : IsIncrDiffeoOn 4 g gi I J) :
    IsIncrDiffeoOn 4 (G ∘ gi) (g ∘ Gi) J K ∧
      ∀ x ∈ I, (G ∘ gi) (g x) = G x := by
  refine ⟨{
    ordConnected := hg.ordConnected'
    ordConnected' := hG.ordConnected'
    nontrivial := hg.nontrivial'
    mapsTo := hG.mapsTo.comp hg.mapsTo_inv
    mapsTo_inv := hg.mapsTo.comp hG.mapsTo_inv
    leftInvOn := ?_
    rightInvOn := ?_
    contDiffOn := hG.contDiffOn.comp hg.contDiffOn_inv hg.mapsTo_inv
    contDiffOn_inv := hg.contDiffOn.comp hG.contDiffOn_inv hG.mapsTo_inv
    strictMonoOn := ?_ },?_⟩
  · intro y hy
    simp only [comp_apply]
    rw [hG.leftInvOn (hg.mapsTo_inv hy),hg.rightInvOn hy]
  · intro y hy
    simp only [comp_apply]
    rw [hg.leftInvOn (hG.mapsTo_inv hy),hG.rightInvOn hy]
  · intro y hy z hz hyz
    exact hG.strictMonoOn (hg.mapsTo_inv hy) (hg.mapsTo_inv hz)
      (hg.symm.strictMonoOn hy hz hyz)
  · intro x hx
    exact congrArg G (hg.leftInvOn hx)

/-- Graph node BN-11(iv), exact initial-cone radius and scalar trace
. The inverse of 2r and the inverse of r
are identified on the actual common radial interval. -/
private theorem bn11_initial_data {u a b rIn : ℝ} {r φ : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 (fun x => 2*r (u,x))
      (Function.invFunOn (fun x => 2*r (u,x)) (Icc a b)) (Icc a b) (Icc 0 (2*r (u,b))))
    (hR : BijOn (fun x => r (u,x)) (Icc a b) (Icc 0 (r (u,b))))
    (hrIn : rIn ≤ r (u,b)) {W : ℝ} (hW : W ∈ Icc 0 (2*rIn)) :
    let xi := Function.invFunOn (fun x => 2*r (u,x)) (Icc a b) W
    r (u,xi) = W/2 ∧ φ (u,xi) = coneDatum u a b r φ (W/2) := by
  intro xi
  have hW' : W ∈ Icc 0 (2*r (u,b)) := ⟨hW.1,hW.2.trans (by linarith)⟩
  have hρ : W/2 ∈ Icc 0 (r (u,b)) := ⟨by linarith [hW.1],by linarith [hW'.2]⟩
  have hxi : xi ∈ Icc a b := hG.mapsTo_inv hW'
  have hxiR : r (u,xi) = W/2 := by
    have he := hG.rightInvOn hW'
    change 2*r (u,xi) = W at he
    linarith
  have hradInv : Function.invFunOn (fun x => r (u,x)) (Icc a b) (W/2) ∈ Icc a b :=
    hR.surjOn.mapsTo_invFunOn hρ
  have heq : xi = Function.invFunOn (fun x => r (u,x)) (Icc a b) (W/2) :=
    hR.injOn hxi hradInv (hxiR.trans (hR.surjOn.rightInvOn_invFunOn hρ).symm)
  exact ⟨hxiR,by rw [heq]; rfl⟩

/-- Graph node BN-11(i)-(ii), exact occupied polygon
. Applying the same increasing gauge to
both null coordinates gives precisely the stated closed polygon. -/
private theorem bn11_polygon_image {a b c d e : ℝ} {G Gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d)) (he : e ∈ Icc a b) :
    (fun p : ℝ × ℝ => (G p.1,G p.2)) '' kM a e b = kM c (G e) d := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hq1 : q.1 ∈ Icc a b := ⟨hq.1,hq.2.1.trans he.2⟩
    have hq2 : q.2 ∈ Icc a b := ⟨hq.1.trans hq.2.2.1,hq.2.2.2⟩
    exact ⟨(hG.mapsTo hq1).1,hG.strictMonoOn.monotoneOn hq1 he hq.2.1,
      hG.strictMonoOn.monotoneOn hq1 hq2 hq.2.2.1,(hG.mapsTo hq2).2⟩
  · intro hp
    have hp1 : p.1 ∈ Icc c d := ⟨hp.1,hp.2.1.trans (hG.mapsTo he).2⟩
    have hp2 : p.2 ∈ Icc c d := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
    have hGi : Gi p.1 ≤ e := by
      have hh := hG.symm.strictMonoOn.monotoneOn hp1 (hG.mapsTo he) hp.2.1
      rwa [hG.leftInvOn he] at hh
    refine ⟨(Gi p.1,Gi p.2),⟨(hG.mapsTo_inv hp1).1,hGi,
      hG.symm.strictMonoOn.monotoneOn hp1 hp2 hp.2.2.1,(hG.mapsTo_inv hp2).2⟩,?_⟩
    exact Prod.ext (hG.rightInvOn hp1) (hG.rightInvOn hp2)

/-- Graph node BN-11(ii), restricting the initial-cone gauge to the
shared outgoing cone. The inverse and
its C4 regularity are inherited; no new gauge is postulated. -/
private theorem bn11_restrict_gauge {a b c d e : ℝ} {G Gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d))
    (he : e ∈ Ico a b) :
    IsIncrDiffeoOn 4 G Gi (Icc e b) (Icc (G e) d) := by
  have he' : e ∈ Icc a b := ⟨he.1,he.2.le⟩
  have hsub : Icc e b ⊆ Icc a b := Icc_subset_Icc he.1 le_rfl
  have hsub' : Icc (G e) d ⊆ Icc c d := Icc_subset_Icc (hG.mapsTo he').1 le_rfl
  refine ⟨ordConnected_Icc,ordConnected_Icc,
    ⟨e,⟨le_rfl,he.2.le⟩,b,⟨he.2.le,le_rfl⟩,he.2.ne⟩,
    ?_,?_,fun x hx => hG.leftInvOn (hsub hx),fun x hx => hG.rightInvOn (hsub' hx),
    hG.contDiffOn.mono hsub,hG.contDiffOn_inv.mono hsub',hG.strictMonoOn.mono hsub⟩
  · intro x hx
    exact ⟨hG.strictMonoOn.monotoneOn he' (hsub hx) hx.1,(hG.mapsTo (hsub hx)).2⟩
  · intro y hy
    refine ⟨?_,(hG.mapsTo_inv (hsub' hy)).2⟩
    have hh := hG.symm.strictMonoOn.monotoneOn (hG.mapsTo he') (hsub' hy) hy.1
    rwa [hG.leftInvOn he'] at hh

/-- Graph node BN-11(iii), solution transport on the exact occupied
polygon. All three transformed fields
are explicit pullbacks of the same solution; the lapse includes both
Jacobian factors. GT-32 supplies all five equations and the full C3/C4
regularity. -/
private theorem bn11_polygon_solution {Λ a b c d e : ℝ} {G Gi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d)) (he : e ∈ Icc a b)
    (hsol : IsDoubleNullSolution 3 Λ (kM a e b) Ω r φ) :
    IsDoubleNullSolution 3 Λ (kM c (G e) d)
      (fun p => Ω (Gi p.1,Gi p.2)/
        (derivWithin G (Icc a b) (Gi p.1)*derivWithin G (Icc a b) (Gi p.2)))
      (fun p => r (Gi p.1,Gi p.2)) (fun p => φ (Gi p.1,Gi p.2)) := by
  have hsub : kM a e b ⊆ Icc a b ×ˢ Icc a b := by
    intro p hp
    exact ⟨⟨hp.1,hp.2.1.trans he.2⟩,⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩⟩
  have hids (p : ℝ × ℝ) (hp : p ∈ kM a e b) :
      Gi (G p.1) = p.1 ∧ Gi (G p.2) = p.2 :=
    ⟨hG.leftInvOn (hsub hp).1,hG.leftInvOn (hsub hp).2⟩
  apply (isDoubleNullSolution_reparam_iff
    (show IsNullReparam 4 G Gi G Gi (Icc a b) (Icc c d) (Icc a b) (Icc c d)
      (kM a e b) (kM c (G e) d) from
      ⟨hG,hG,hsub,(bn11_polygon_image hG he).symm⟩) ?_ ?_ ?_).mpr hsol
  · intro p hp
    simp only [(hids p hp).1,(hids p hp).2]
  · intro p hp
    simp only [(hids p hp).1,(hids p hp).2]
  · intro p hp
    simp only [(hids p hp).1,(hids p hp).2]

/-- Graph node BN-11(ii), endpoint labels. Increasing surjectivity fixes both endpoint images, so
the final forward polygon has exactly the source top boundary. -/
private theorem bn11_gauge_endpoints {a b c d : ℝ} {G Gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d)) (hab : a ≤ b) :
    G a = c ∧ G b = d := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hcd : c ≤ d := (hG.mapsTo ha).1.trans (hG.mapsTo ha).2
  have hc : c ∈ Icc c d := ⟨le_rfl,hcd⟩
  have hd : d ∈ Icc c d := ⟨hcd,le_rfl⟩
  constructor
  · apply le_antisymm _ (hG.mapsTo ha).1
    have hh := hG.strictMonoOn.monotoneOn ha (hG.mapsTo_inv hc) (hG.mapsTo_inv hc).1
    rwa [hG.rightInvOn hc] at hh
  · apply le_antisymm (hG.mapsTo hb).2
    have hh := hG.strictMonoOn.monotoneOn (hG.mapsTo_inv hd) hb (hG.mapsTo_inv hd).2
    rwa [hG.rightInvOn hd] at hh

/-- Graph node BN-11(ii)-(iii), the forward triangle in the common
gauge. The source gauges are composed
on their actual common cone interval. The occupied forward polygon
and the shared-cone identity are both conclusions. -/
private theorem bn11_forward_polygon {Λ a b e L D : ℝ} {G Gi g gi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc 0 D))
    (hg : IsIncrDiffeoOn 4 g gi (Icc e b) (Icc 0 L))
    (he : e ∈ Ico a b)
    (hsol : IsDoubleNullSolution 3 Λ (kM 0 L L) Ω r φ) :
    let H := G ∘ gi
    let Hi := g ∘ Gi
    IsIncrDiffeoOn 4 H Hi (Icc 0 L) (Icc (G e) D) ∧
    (∀ ξ ∈ Icc e b, H (g ξ) = G ξ) ∧
    H 0 = G e ∧ H L = D ∧
    (fun p : ℝ × ℝ => (H p.1,H p.2)) '' kM 0 L L = kM (G e) D D ∧
    IsDoubleNullSolution 3 Λ (kM (G e) D D)
      (fun p => Ω (Hi p.1,Hi p.2)/
        (derivWithin H (Icc 0 L) (Hi p.1)*derivWithin H (Icc 0 L) (Hi p.2)))
      (fun p => r (Hi p.1,Hi p.2)) (fun p => φ (Hi p.1,Hi p.2)) := by
  intro H Hi
  obtain ⟨hH,hcone⟩ := bn11_composed_gauge (bn11_restrict_gauge hG he) hg
  have hL : L ∈ Icc 0 L := by
    have hb := hg.mapsTo (show b ∈ Icc e b from ⟨he.2.le,le_rfl⟩)
    exact ⟨hb.1.trans hb.2,le_rfl⟩
  have hend := bn11_gauge_endpoints hH hL.1
  refine ⟨hH,hcone,hend.1,hend.2,?_,?_⟩
  · simpa only [hend.2] using bn11_polygon_image hH hL
  · simpa only [hend.2] using bn11_polygon_solution hH hL hsol

/-- Graph node BN-11, backward model-gauge application
(BRANCH-NEGATIVE L.344-355). The gauge, inverse, exact occupied
polygon and transformed solution are constructed from the original
fields, along with the initial radius and scalar traces. -/
private theorem bn11_backward_data {Λ a e b R : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hae : a < e) (heb : e < b) (hcap : R ≤ r (a,b))
    (hs : IsDoubleNullSolution 3 Λ (kM a e b) Ω r φ)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) r p)
    (hzero : r (a,a) = 0) :
    let G := fun x => 2*r (a,x)
    let Gi := Function.invFunOn G (Icc a b)
    let Ωm := fun p : ℝ × ℝ => Ω (Gi p.1,Gi p.2)/
      (derivWithin G (Icc a b) (Gi p.1)*derivWithin G (Icc a b) (Gi p.2))
    let rm := fun p : ℝ × ℝ => r (Gi p.1,Gi p.2)
    let φm := fun p : ℝ × ℝ => φ (Gi p.1,Gi p.2)
    IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc 0 (2*r (a,b))) ∧
    G a = 0 ∧
    (fun p : ℝ × ℝ => (G p.1,G p.2)) '' kM a e b = kM 0 (G e) (2*r (a,b)) ∧
    IsDoubleNullSolution 3 Λ (kM 0 (G e) (2*r (a,b))) Ωm rm φm ∧
    ∀ W ∈ Icc 0 (2*R), rm (0,W) = W/2 ∧ φm (0,W) = coneDatum a a b r φ (W/2) := by
  intro G Gi Ωm rm φm
  have hab := hae.trans heb
  have hcone : ∀ x ∈ Icc a b, (a,x) ∈ kM a e b :=
    fun x hx => ⟨le_rfl,hae.le,hx.1,hx.2⟩
  have hr4 : ContDiffOn ℝ 4 (fun x => r (a,x)) (Icc a b) :=
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hrp : ∀ x ∈ Icc a b, 0 < derivWithin (fun y => r (a,y)) (Icc a b) x := by
    intro x hx
    have he := (GammaCe.trace_hasDerivWithinAt hcone
      (hs.2.2.2.1.differentiableOn (by norm_num) (a,x) (hcone x hx))).derivWithin
        (uniqueDiffOn_Icc hab x hx)
    rw [he]
    exact hpos (a,x) (hcone x hx)
  obtain ⟨hG,hGa⟩ := bn11_model_gauge hab hr4 hrp hzero
  have he : e ∈ Icc a b := ⟨hae.le,heb.le⟩
  have hsol := bn11_polygon_solution hG he hs
  have hGi : Gi 0 = a := hGa ▸ hG.leftInvOn ⟨le_rfl,hab.le⟩
  have hbij : BijOn (fun x => r (a,x)) (Icc a b) (Icc 0 (r (a,b))) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      have hh := hG.mapsTo hx
      constructor <;> linarith [hh.1,hh.2]
    · intro x hx y hy hxy
      apply hG.strictMonoOn.injOn hx hy
      change r (a,x) = r (a,y) at hxy
      change 2*r (a,x) = 2*r (a,y)
      rw [hxy]
    · intro ρ hρ
      have hρ2 : 2*ρ ∈ Icc 0 (2*r (a,b)) := ⟨by linarith [hρ.1],by linarith [hρ.2]⟩
      refine ⟨Gi (2*ρ),hG.mapsTo_inv hρ2,?_⟩
      have hh := hG.rightInvOn hρ2
      change 2*r (a,Gi (2*ρ)) = 2*ρ at hh
      linarith
  have htrace : ∀ W ∈ Icc 0 (2*R),
      rm (0,W) = W/2 ∧ φm (0,W) = coneDatum a a b r φ (W/2) := by
    intro W hW
    dsimp [rm,φm]
    rw [hGi]
    exact bn11_initial_data hG hbij hcap hW
  exact ⟨hG,hGa,bn11_polygon_image hG he,hsol,htrace⟩

/-- Graph node BN-12, mass transfer in the common gauge
: the mass on a smaller triangle
equals the source-piece mass at every common point. All derivatives
are taken within their respective closed domains. -/
private theorem bn12_mass_transfer {Λ rIn : ℝ} {D S : Set (ℝ × ℝ)}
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
private theorem bn12_glued_development {Λ rIn c b : ℝ} {d : ℝ → ℝ}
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

/-- BN-12. Regular centres on both
sides fix the lapse at the seam vertex from the common radius trace.
Raychaudhuri then identifies the lapse along the entire closed seam. -/
private theorem bn12_seam_lapse {Λ c b : ℝ} {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hc : 0 < c) (hcb : c < b)
    (hB : IsDoubleNullSolution 3 Λ (centreLeftPiece 0 c b) ΩB rB φB)
    (hF : IsDoubleNullSolution 3 Λ (centreTriangle c b) ΩF rF φF)
    (hRCB : GluingRegularCentre Λ (centreLeftPiece 0 c b) ΩB rB)
    (hRCF : GluingRegularCentre Λ (centreTriangle c b) ΩF rF)
    (hr : ∀ w ∈ Icc c b, rB (c,w) = rF (c,w))
    (hφ : ∀ w ∈ Icc c b, φB (c,w) = φF (c,w))
    (hpos : ∀ w ∈ Icc c b, 0 < partialV (centreLeftPiece 0 c b) rB (c,w)) :
    ∀ w ∈ Icc c b, ΩB (c,w) = ΩF (c,w) := by
  have hconeB (w : ℝ) (hw : w ∈ Icc c b) :
      (c,w) ∈ centreLeftPiece 0 c b := ⟨⟨hc.le,hw.1,hw.2⟩,by change c ≤ c; rfl⟩
  have hconeF (w : ℝ) (hw : w ∈ Icc c b) :
      (c,w) ∈ centreTriangle c b := ⟨le_rfl,hw.1,hw.2⟩
  have hslope (w : ℝ) (hw : w ∈ Icc c b) :
      partialV (centreLeftPiece 0 c b) rB (c,w) =
        partialV (centreTriangle c b) rF (c,w) := by
    have dB := GammaCe.trace_hasDerivWithinAt hconeB
      (hB.2.2.2.1.differentiableOn (by norm_num) _ (hconeB w hw))
    have dF := GammaCe.trace_hasDerivWithinAt hconeF
      (hF.2.2.2.1.differentiableOn (by norm_num) _ (hconeF w hw))
    have hunique := uniqueDiffOn_Icc hcb w hw
    exact ((dB.congr (fun v hv => (hr v hv).symm) (hr w hw).symm).derivWithin hunique).symm.trans
      (dF.derivWithin hunique)
  have hcc : c ∈ Icc c b := ⟨le_rfl,hcb.le⟩
  obtain ⟨G⟩ := C3xK.bn09_triangular_geometry hc hcb
  have firstB := BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hB hRCB (fun _ hp => hp.1.2.1) G.segmentsL) (hconeB c hcc)
  have firstF := BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hF hRCF (fun _ hp => hp.2.1) G.segmentsR) (hconeF c hcc)
  refine RrChainD.strip2G_outgoingLapse_unique hcb hB hF hconeB hconeF hr hφ ?_ ?_
  · intro w hw
    rw [← hslope w hw]
    exact hpos w hw
  · rw [firstB.2.2.1,firstF.2.2.1,hslope c hcc]

/-- BN-11/BN-12. A common increasing
null coordinate on both axes preserves the regular centre and the
positive outgoing radius derivative under the explicit pullback. -/
private theorem bn12_chart_centre {Λ a b c d : ℝ} {D E : Set (ℝ × ℝ)}
    {G Gi : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (R : IsNullReparam 4 G Gi G Gi (Icc a b) (Icc c d) (Icc a b) (Icc c d) D E)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hRC : GluingRegularCentre Λ D Ω r) :
    let Ωm := fun p : ℝ × ℝ => Ω (Gi p.1,Gi p.2)/
      (derivWithin G (Icc a b) (Gi p.1)*derivWithin G (Icc a b) (Gi p.2))
    let rm := fun p : ℝ × ℝ => r (Gi p.1,Gi p.2)
    GluingRegularCentre Λ E Ωm rm ∧
      ∀ p ∈ E, 0 < partialV D r (Gi p.1,Gi p.2) → 0 < partialV E rm p := by
  intro Ωm rm
  have hmass (q : ℝ × ℝ) (hq : q ∈ D) :
      hawkingMass Λ E Ωm rm (G q.1,G q.2) = hawkingMass Λ D Ω r q ∧
      SignType.sign (partialV E rm (G q.1,G q.2)) = SignType.sign (partialV D r q) := by
    exact hawkingMass_sign_reparam R
      (φ := fun p : ℝ × ℝ => φ (Gi p.1,Gi p.2))
      (fun z hz => by simp only [rm,R.hf.leftInvOn (R.sub hz).1,R.hg.leftInvOn (R.sub hz).2])
      (fun z hz => by simp only [R.hf.leftInvOn (R.sub hz).1,R.hg.leftInvOn (R.sub hz).2])
      (fun z hz => by simp only [Ωm,R.hf.leftInvOn (R.sub hz).1,R.hg.leftInvOn (R.sub hz).2])
      hs hq
  have preimage (p : ℝ × ℝ) (hp : p ∈ E) : (Gi p.1,Gi p.2) ∈ D := (R.mem hp).1
  have imageEq (p : ℝ × ℝ) (hp : p ∈ E) : (G (Gi p.1),G (Gi p.2)) = p := (R.mem hp).2.1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht
    exact hRC.radiusZero _ (preimage _ ht)
  · intro p hp hlt
    have hpre := preimage p hp
    have hltImage : (G (Gi p.1),G (Gi p.2)).1 < (G (Gi p.1),G (Gi p.2)).2 := by
      rw [imageEq p hp]
      exact hlt
    have hstrict := (R.hf.strictMonoOn.lt_iff_lt (R.sub hpre).1 (R.sub hpre).2).mp hltImage
    exact hRC.radiusPositive _ hpre hstrict
  · intro t ht
    have eq := (hmass _ (preimage _ ht)).1
    rw [imageEq _ ht] at eq
    exact eq.trans (hRC.massZero _ (preimage _ ht))
  · intro p hp hpos
    have eq := (hmass _ (preimage _ hp)).2
    rw [imageEq _ hp, sign_pos hpos] at eq
    exact sign_eq_one_iff.mp eq

/-- BN-12. Start with the backward
solution in its paper polygon and the forward solution in area-radius
gauge on the outgoing cone. The two gauges and the shared cone are
identified before applying BN-09 and restricting the glued solution. -/
private theorem bn12_development_from_source_gauges {Λ rIn a e b : ℝ}
    {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hrIn : 0 < rIn) (hae : a < e) (heb : e < b)
    (hmargin : rIn < rB (a,b))
    (hB : IsDoubleNullSolution 3 Λ (kM a e b) ΩB rB φB)
    (hRCB : GluingRegularCentre Λ (kM a e b) ΩB rB)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) rB p)
    (hF : IsDoubleNullSolution 3 Λ (centreTriangle 0 (2*rB (e,b))) ΩF rF φF)
    (hRCF : GluingRegularCentre Λ (centreTriangle 0 (2*rB (e,b))) ΩF rF)
    (hFdata : ∀ w ∈ Icc 0 (2*rB (e,b)),
      rF (0,w) = w/2 ∧ φF (0,w) = coneDatum e e b rB φB (w/2)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b rB φB) (domainOfDependence rIn) Ω r φ := by
  let G := fun x => 2*rB (a,x)
  let Gi := invFunOn G (Icc a b)
  let g := fun x => 2*rB (e,x)
  let gi := invFunOn g (Icc e b)
  let H := G ∘ gi
  let Hi := g ∘ Gi
  let B := 2*rB (a,b)
  let L := 2*rB (e,b)
  let c := G e
  have ha : (a,a) ∈ kM a e b := ⟨le_rfl,hae.le,le_rfl,(hae.trans heb).le⟩
  have hcone (t : ℝ) (ht : t ∈ Icc a e) (x : ℝ) (hx : x ∈ Icc t b) :
      (t,x) ∈ kM a e b := ⟨ht.1,ht.2,hx.1,hx.2⟩
  have hchart (t : ℝ) (ht : t ∈ Icc a e) (htb : t < b) :
      IsIncrDiffeoOn 4 (fun x => 2*rB (t,x)) (invFunOn (fun x => 2*rB (t,x)) (Icc t b))
        (Icc t b) (Icc 0 (2*rB (t,b))) := by
    have htrace := hB.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (hcone t ht)
    have hrp (x : ℝ) (hx : x ∈ Icc t b) :
        0 < derivWithin (fun y => rB (t,y)) (Icc t b) x := by
      rw [(GammaCe.trace_hasDerivWithinAt (hcone t ht)
        (hB.2.2.2.1.differentiableOn (by norm_num) _ (hcone t ht x hx))).derivWithin
          (uniqueDiffOn_Icc htb x hx)]
      exact hpos _ (hcone t ht x hx)
    exact (bn11_model_gauge htb htrace hrp (hRCB.radiusZero t
      (hcone t ht t ⟨le_rfl,htb.le⟩))).1
  have hg : IsIncrDiffeoOn 4 g gi (Icc e b) (Icc 0 L) :=
    hchart e ⟨hae.le,le_rfl⟩ heb
  have heI : e ∈ Ico a b := ⟨hae.le,heb⟩
  have heI' : e ∈ Icc a b := ⟨hae.le,heb.le⟩
  obtain ⟨hG,hGa,imageB,solB,dataB⟩ :=
    bn11_backward_data hae heb hmargin.le hB hpos (hRCB.radiusZero _ ha)
  have hcb : c < B := hG.strictMonoOn heI' ⟨(hae.trans heb).le,le_rfl⟩ heb
  have hc : 0 < c := by
    have h := hG.strictMonoOn ⟨le_rfl,(hae.trans heb).le⟩ heI' hae
    change G a < c at h
    change G a = 0 at hGa
    rwa [hGa] at h
  have triangle_eq (t T : ℝ) : kM t T T = centreTriangle t T := by
    ext p
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.1.trans h.2.2,h.2⟩⟩
  obtain ⟨hH,_,hH0,_,imageF,solF⟩ :=
    bn11_forward_polygon hG hg heI (by rwa [triangle_eq] : IsDoubleNullSolution 3 Λ
      (kM 0 L L) ΩF rF φF)
  have back_eq : kM 0 c B = centreLeftPiece 0 c B := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  rw [back_eq] at imageB solB
  rw [triangle_eq,triangle_eq] at imageF
  rw [triangle_eq] at solF
  have chartB : IsNullReparam 4 G Gi G Gi (Icc a b) (Icc 0 B) (Icc a b) (Icc 0 B)
      (kM a e b) (centreLeftPiece 0 c B) :=
    ⟨hG,hG,fun _ hp => ⟨⟨hp.1,hp.2.1.trans heb.le⟩,⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩⟩,
      imageB.symm⟩
  have chartF : IsNullReparam 4 H Hi H Hi (Icc 0 L) (Icc c B) (Icc 0 L) (Icc c B)
      (centreTriangle 0 L) (centreTriangle c B) :=
    ⟨hH,hH,fun _ hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩,imageF.symm⟩
  obtain ⟨rcB,posB⟩ := bn12_chart_centre chartB hB hRCB
  obtain ⟨rcF,_⟩ := bn12_chart_centre chartF hF hRCF
  have hGiC : Gi c = e := hG.leftInvOn heI'
  have hHiC : Hi c = 0 := by
    have hL : 0 ≤ L := by
      have h := hg.mapsTo (show e ∈ Icc e b from ⟨le_rfl,heb.le⟩)
      exact h.1.trans h.2
    have eq := hH.leftInvOn (show 0 ∈ Icc 0 L from ⟨le_rfl,hL⟩)
    rwa [hH0] at eq
  have gMap (w : ℝ) (hw : w ∈ Icc c B) : Gi w ∈ Icc e b :=
    (bn11_restrict_gauge hG heI).mapsTo_inv hw
  have seam (w : ℝ) (hw : w ∈ Icc c B) :
      rB (Gi c,Gi w) = rF (Hi c,Hi w) ∧ φB (Gi c,Gi w) = φF (Hi c,Hi w) := by
    have hx := gMap w hw
    have hx' : Hi w ∈ Icc 0 L := hg.mapsTo hx
    obtain ⟨hr,hφ⟩ := hFdata (Hi w) hx'
    rw [hGiC,hHiC,hr,hφ]
    have hxRad : Hi w / 2 = rB (e,Gi w) := by dsimp [Hi,g]; ring
    rw [hxRad]
    have hInj : InjOn (fun x => rB (e,x)) (Icc e b) := by
      intro x hx y hy hxy
      apply hg.strictMonoOn.injOn hx hy
      change 2*rB (e,x) = 2*rB (e,y)
      exact congrArg (2 * ·) hxy
    rw [coneDatum,hInj.leftInvOn_invFunOn hx]
    exact ⟨rfl,rfl⟩
  have lapse := bn12_seam_lapse hc hcb solB solF rcB rcF
    (fun w hw => (seam w hw).1) (fun w hw => (seam w hw).2)
    (fun w hw => by
      have hmem : (c,w) ∈ centreLeftPiece 0 c B :=
        ⟨⟨hc.le,hw.1,hw.2⟩,by change c ≤ c; rfl⟩
      exact posB _ hmem (hpos _ (chartB.mem hmem).1))
  obtain ⟨Ω,r,φ,_,_,_,_,_,_,hdev⟩ := bn12_glued_development hrIn hc hcb
    (show 2*rIn < B by dsimp [B]; linarith) solB solF rcB rcF lapse
    (fun w hw => (seam w hw).1) (fun w hw => (seam w hw).2) dataB
  exact ⟨Ω,r,φ,hdev⟩

/-- Restrict the classical forward development and transfer its centre
mass to the triangle on the actual finite cut. -/
private theorem developOnForwardRestriction {Λ rIn R a e b : ℝ}
    {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ} {dF : ℝ → ℝ}
    (hrIn : 0 < rIn) (hae : a < e) (heb : e < b)
    (hmargin : rIn < rB (a,b)) (hcut : rB (e,b) ≤ R)
    (hB : IsDoubleNullSolution 3 Λ (kM a e b) ΩB rB φB)
    (hRCB : GluingRegularCentre Λ (kM a e b) ΩB rB)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) rB p)
    (hF : IsDevelopment 3 Λ R dF (domainOfDependence R) ΩF rF φF)
    (hmatch : EqOn dF (coneDatum e e b rB φB) (Icc 0 (rB (e,b)))) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b rB φB) (domainOfDependence rIn) Ω r φ := by
  let L := rB (e,b)
  have hL : 0 < L := hRCB.radiusPositive (e,b) ⟨hae.le,le_rfl,heb.le,le_rfl⟩ heb
  have hsol3 := hF.2.2.2.2.2.1
  have hsub : centreTriangle 0 (2*L) ⊆ domainOfDependence R :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans (mul_le_mul_of_nonneg_left hcut (by norm_num))⟩
  have hUD : UniqueDiffOn ℝ (centreTriangle 0 (2*L)) :=
    uniqueDiffOn_centreTriangle (by positivity)
  have hRC : GluingRegularCentre Λ (centreTriangle 0 (2*L)) ΩF rF := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      exact (hF.2.2.2.2.2.2.1 _ (hsub ht)).2.mpr rfl
    · intro p hp hlt
      obtain ⟨hn,he⟩ := hF.2.2.2.2.2.2.1 _ (hsub hp)
      exact lt_of_le_of_ne hn (fun hz => hlt.ne (he.mp hz.symm))
    · intro t ht
      have hp := hsub ht
      have dr := hsol3.2.2.2.1.differentiableOn (by norm_num) _ hp
      have hu := Model2.partialU_subset hsub hUD ht dr
      have hv := Model2.partialV_subset hsub hUD ht dr
      simpa only [hawkingMass,hu,hv] using hF.2.2.2.2.2.2.2.1 _ hp rfl
  refine bn12_development_from_source_gauges hrIn hae heb hmargin hB hRCB hpos
    (Model2.isDoubleNullSolution_mono hsol3 hsub hUD) hRC ?_
  intro w hw
  have hcone : (0,w) ∈ initialCone R :=
    ⟨rfl,hw.1,hw.2.trans (mul_le_mul_of_nonneg_left hcut (by norm_num))⟩
  obtain ⟨hr,hφ⟩ := hF.2.2.2.2.2.2.2.2 _ hcone
  exact ⟨hr,hφ.trans (hmatch ⟨by linarith [hw.1],by linarith [hw.2]⟩)⟩

/-- BN-12. The Def. 6.1 radius and
scaled scalar traces identify the datum on the common outgoing cone
with the physical forward datum. A point on the cut supplies a
preimage on both closed cone intervals, including their endpoints. -/
private theorem bn12_development_of_source_cone {n : ℕ} {Λ rIn a b ε V0 : ℝ}
    {ΩB rB φB ΩF rF φF rbg φbg : ℝ × ℝ → ℝ} {χ : ℝ → ℝ}
    (hrIn : 0 < rIn) (hae : a < Elem.uEps ε) (heb : Elem.uEps ε < b)
    (hmargin : rIn < rB (a,b))
    (hB : IsDoubleNullSolution 3 Λ (kM a (Elem.uEps ε) b) ΩB rB φB)
    (hRCB : GluingRegularCentre Λ (kM a (Elem.uEps ε) b) ΩB rB)
    (hpos : ∀ p ∈ kM a (Elem.uEps ε) b, 0 < partialV (kM a (Elem.uEps ε) b) rB p)
    (hF : IsDevelopment 3 Λ (CextO.forwardRadius rbg V0 ε) (CextO.forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (CextO.forwardRadius rbg V0 ε)) ΩF rF φF)
    (hχ : MapsTo χ (Icc (Elem.uEps ε) b) (CextO.forwardConeInterval n V0 ε))
    (hMono : StrictMonoOn (fun V => rbg (Elem.uEps ε,V)) (CextO.forwardConeInterval n V0 ε))
    (htrace : ∀ x ∈ Icc (Elem.uEps ε) b,
      rB (Elem.uEps ε,x) = rbg (Elem.uEps ε,χ x) ∧
      φB (Elem.uEps ε,x) = (1-ε)*φbg (Elem.uEps ε,χ x)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b rB φB) (domainOfDependence rIn) Ω r φ := by
  let e := Elem.uEps ε
  let J := CextO.forwardConeInterval n V0 ε
  have hb : b ∈ Icc e b := ⟨heb.le,le_rfl⟩
  have hV0 : V0 ∈ J := ⟨(hχ hb).1.trans (hχ hb).2,le_rfl⟩
  have hcut : rB (e,b) ≤ CextO.forwardRadius rbg V0 ε :=
    (htrace b hb).1.le.trans (hMono.monotoneOn (hχ hb) hV0 (hχ hb).2)
  refine developOnForwardRestriction hrIn hae heb hmargin hcut
    hB hRCB hpos hF ?_
  have hcone (x : ℝ) (hx : x ∈ Icc e b) : (e,x) ∈ kM a e b :=
    ⟨hae.le,le_rfl,hx.1,hx.2⟩
  have hzero : rB (e,e) = 0 := hRCB.radiusZero _ (hcone e ⟨le_rfl,heb.le⟩)
  have hrCont : ContinuousOn (fun x => rB (e,x)) (Icc e b) :=
    hB.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hcone
  intro ρ hρ
  obtain ⟨x,hx,hxρ⟩ := intermediate_value_Icc heb.le hrCont
    (show ρ ∈ Icc (rB (e,e)) (rB (e,b)) by simpa only [hzero] using hρ)
  let y := invFunOn (fun x => rB (e,x)) (Icc e b) ρ
  have hy : y ∈ Icc e b := invFunOn_mem ⟨x,hx,hxρ⟩
  have hyρ : rB (e,y) = ρ :=
    invFunOn_eq (f := fun z => rB (e,z)) (s := Icc e b) (b := ρ) ⟨x,hx,hxρ⟩
  have hχρ : rbg (e,χ y) = ρ := (htrace y hy).1.symm.trans hyρ
  have hinv := hMono.injOn.leftInvOn_invFunOn (hχ hy)
  change (1-ε)*φbg (e,invFunOn (fun V => rbg (e,V)) J ρ) = φB (e,y)
  rw [← hχρ,hinv]
  exact (htrace y hy).2.symm

/-- Graph node BN-12 (BRANCH-NEGATIVE L.344–365). Glue the actual
full-triangle forward solution to the compact retained portion of the
prescribed mixed development. The datum of the glued solution is the
literal area-radius parametrization of that development on the initial
cone. -/
theorem glueRetained
    {n : ℕ} {Λ a V₀ ε X b rIn : ℝ} {rbg φbg Ωd rd φd ΩF rF φF : ℝ × ℝ → ℝ}
    {K centreDatum : ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEps ε) X) (dataM a (uEps ε) X)
      centerLine centreDatum Ωd rd φd)
    (ha : a < uEps ε) (hb : uEps ε < b) (hbX : b ≤ X)
    (hDom : d.domain = kM a (uEps ε) X) (hrIn : 0 < rIn)
    (hMargin : rIn < d.radius (a,b))
    (hSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p)
    (hK : IsIncrDiffeoOn 4 K (invFunOn K (forwardConeInterval n V₀ ε))
      (forwardConeInterval n V₀ ε) (Icc (uEps ε) X))
    (hTrace : ∀ V ∈ forwardConeInterval n V₀ ε,
      d.radius (uEps ε,K V) = rbg (uEps ε,V) ∧
      d.scalar (uEps ε,K V) = (1-ε)*φbg (uEps ε,V))
    (hMono : StrictMonoOn (fun V => rbg (uEps ε,V)) (forwardConeInterval n V₀ ε))
    (hForward : IsDevelopment 3 Λ (forwardRadius rbg V₀ ε) (forwardDatum n rbg φbg V₀ ε)
      (domainOfDependence (forwardRadius rbg V₀ ε)) ΩF rF φF) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b d.radius d.scalar) (domainOfDependence rIn) Ω r φ := by
  let t := uEps ε
  let D := kM a t b
  let I := forwardConeInterval n V₀ ε
  let χ := invFunOn K I
  have hSub : D ⊆ d.domain := by
    rw [hDom]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hbX⟩
  have hUnique := gtContU_uniqueDiff_kM ha hb
  have hSolution := Model2.isDoubleNullSolution_mono d.solution hSub hUnique
  have hDeriv {p : ℝ × ℝ} (hp : p ∈ D) :
      partialV D d.radius p = partialV d.domain d.radius p :=
    Model2.partialV_subset hSub hUnique hp
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))
  have hCentre (s : ℝ) (hs : (s,s) ∈ D) :=
    d.centre (s,s) ⟨hSub hs,rfl⟩
  have hRegCentre : Gt36Q.Gluing.GluingRegularCentre Λ D d.lapse d.radius := by
    refine ⟨fun s hs => (hCentre s hs).1,fun p hp hlt => d.positive p (hSub hp) hlt.ne,?_⟩
    intro s hs
    have hMap (x : ℝ) (hx : x ∈ Icc a t) : (x,x) ∈ D :=
      ⟨hx.1,hx.2,le_rfl,hx.2.trans hb.le⟩
    have hLine : HasDerivWithinAt (fun x : ℝ => (x,x)) (1,1) (Icc a t) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_id s)).hasDerivWithinAt
    have hDiag : HasDerivWithinAt (fun x => d.radius (x,x))
        (partialU D d.radius (s,s) + partialV D d.radius (s,s)) (Icc a t) s := by
      have hDiff := hSolution.2.2.2.1.differentiableOn (by norm_num) _ hs
      have h := hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun x : ℝ => (x,x)) s hLine hMap
      rw [CentreExt.clm_apply_pair] at h
      simpa only [one_mul, Function.comp_def, partialU, partialV] using h
    have hZero : HasDerivWithinAt (fun x => d.radius (x,x)) 0 (Icc a t) s :=
      (hasDerivWithinAt_const s (Icc a t) (0 : ℝ)).congr
        (fun x hx => (hCentre x (hMap x hx)).1) (hCentre s hs).1
    have hSum : partialU D d.radius (s,s) + partialV D d.radius (s,s) = 0 :=
      (uniqueDiffOn_Icc ha s ⟨hs.1,hs.2.1⟩).eq_deriv _ hDiag hZero
    have hv : partialV D d.radius (s,s) = 1/2 := (hDeriv hs).trans (hCentre s hs).2.1
    have hu : partialU D d.radius (s,s) = -1/2 := by linarith
    norm_num [hawkingMass,(hCentre s hs).1,(hCentre s hs).2.2.1,hu,hv]
  have hχ : MapsTo χ (Icc t b) I :=
    hK.mapsTo_inv.comp (Icc_subset_Icc le_rfl hbX)
  have hTrace' (v : ℝ) (hv : v ∈ Icc t b) :
      d.radius (t,v) = rbg (t,χ v) ∧ d.scalar (t,v) = (1-ε)*φbg (t,χ v) := by
    have h := hTrace (χ v) (hχ hv)
    rwa [hK.rightInvOn (Icc_subset_Icc le_rfl hbX hv)] at h
  exact bn12_development_of_source_cone hrIn ha hb hMargin hSolution hRegCentre
    (fun p hp => hDeriv hp ▸ hSlope p (hSub hp)) hForward hχ hMono hTrace'

end CriticalCollapse.Cond.BNThm
