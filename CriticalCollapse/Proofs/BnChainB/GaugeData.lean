module

public import CriticalCollapse.Proofs.BnChainB.GaugeDomains
public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function Geom DoubleNull

/-- Graph node BN-11(iv), Ray-v on a model initial cone
(BRANCH-NEGATIVE L.354-355). The radius trace implies its derivative
is one half, and the actual frozen Ray-v equation then determines the
logarithmic lapse derivative. All derivatives include both endpoints. -/
theorem bn11_cone_ray {Λ R : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hR : 0 < R) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcone : ∀ W ∈ Icc 0 (2*R), (0,W) ∈ D)
    (hr : ∀ W ∈ Icc 0 (2*R), r (0,W) = W/2) :
    ∀ W ∈ Icc 0 (2*R), HasDerivWithinAt (fun w => Real.log (Ω (0,w)))
      (W*(derivWithin (fun w => φ (0,w)) (Icc 0 (2*R)) W)^2)
      (Icc 0 (2*R)) W := by
  let I := Icc (0 : ℝ) (2*R)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hvr : ∀ W ∈ I, partialV D r (0,W) = 1/2 := by
    intro W hW
    have hd := GammaCe.trace_hasDerivWithinAt hcone
      ((hs.2.2.2.1.differentiableOn (by norm_num)) (0,W) (hcone W hW))
    have he := ((hasDerivWithinAt_id W I).div_const 2).congr
      (fun y hy => hr y hy) (hr W hW)
    exact (hd.derivWithin (hI W hW)).symm.trans (he.derivWithin (hI W hW))
  intro W hW
  have hd := GammaCe.solution_logGamma_derivative hs hcone
    (fun y hy => by rw [hvr y hy]; norm_num) hW
  have hφ := GammaCe.trace_hasDerivWithinAt hcone
    (hs.2.2.2.2.1.differentiableOn (by norm_num) (0,W) (hcone W hW))
  have hφeq := hφ.derivWithin (hI W hW)
  rw [hr W hW,hvr W hW,← hφeq] at hd
  have heq (y : ℝ) (hy : y ∈ I) :
      Real.log (Ω (0,y)/partialV D r (0,y))-Real.log 2 = Real.log (Ω (0,y)) := by
    rw [hvr y hy,div_eq_mul_inv,show (1/2 : ℝ)⁻¹=2 by norm_num,
      Real.log_mul (hs.2.2.2.2.2.1 _ (hcone y hy)).ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  convert (hd.sub_const (Real.log 2)).congr_of_mem (fun y hy => (heq y hy).symm) hW using 1
  ring

/-- Graph node BN-11(i),(iv), normalization at the model vertex
(BRANCH-NEGATIVE L.344-347, L.355). The derivative of G=2r at the
old vertex is exactly one, so the two Jacobian factors preserve the
unit lapse. The inverse vertex and derivative identities are derived. -/
theorem bn11_gauge_vertex {Λ a e b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hae : a < e) (heb : e < b)
    (hs : IsDoubleNullSolution 3 Λ (kM a e b) Ω r φ)
    (hzero : r (a,a) = 0) (hΩ : Ω (a,a) = 1)
    (hvr : partialV (kM a e b) r (a,a) = 1/2)
    (hG : IsIncrDiffeoOn 4 (fun x => 2*r (a,x))
      (Function.invFunOn (fun x => 2*r (a,x)) (Icc a b))
      (Icc a b) (Icc 0 (2*r (a,b)))) :
    let G := fun x => 2*r (a,x)
    let Gi := Function.invFunOn G (Icc a b)
    Gi 0 = a ∧ derivWithin G (Icc a b) a = 1 ∧
      Ω (Gi 0,Gi 0)/(derivWithin G (Icc a b) (Gi 0)*
        derivWithin G (Icc a b) (Gi 0)) = 1 := by
  intro G Gi
  have hab := hae.trans heb
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hcone : ∀ x ∈ Icc a b, (a,x) ∈ kM a e b :=
    fun x hx => ⟨le_rfl,hae.le,hx.1,hx.2⟩
  have hGa : G a = 0 := by dsimp [G]; rw [hzero]; ring
  have hGi : Gi 0 = a := by
    have hh : Gi (G a) = a := hG.leftInvOn ha
    rwa [hGa] at hh
  have hslice := GammaCe.trace_hasDerivWithinAt hcone
    (hs.2.2.2.1.differentiableOn (by norm_num) (a,a) (hcone a ha))
  have hder : derivWithin G (Icc a b) a = 1 := by
    have hh := (hslice.const_mul 2).derivWithin (uniqueDiffOn_Icc hab a ha)
    change derivWithin G (Icc a b) a = _ at hh
    rw [hh,hvr]
    norm_num
  refine ⟨hGi,hder,?_⟩
  rw [hGi,hder,hΩ]
  norm_num

/-- Graph node BN-11, backward model-gauge application
(BRANCH-NEGATIVE L.344-355). The gauge, inverse, exact occupied
polygon and transformed solution are constructed from the original
fields. Its initial radius/scalar data, unit vertex lapse and complete
Ray-v cone equation are derived, with no independent lapse datum. -/
theorem bn11_backward_data {Λ a e b R : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hae : a < e) (heb : e < b) (hR : 0 < R) (hcap : R ≤ r (a,b))
    (hs : IsDoubleNullSolution 3 Λ (kM a e b) Ω r φ)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) r p)
    (hzero : r (a,a) = 0) (hΩ : Ω (a,a) = 1)
    (hvr : partialV (kM a e b) r (a,a) = 1/2) :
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
    Ωm (0,0) = 1 ∧
    (∀ W ∈ Icc 0 (2*R), rm (0,W) = W/2 ∧ φm (0,W) = coneDatum a a b r φ (W/2)) ∧
    (∀ W ∈ Icc 0 (2*R), HasDerivWithinAt (fun w => Real.log (Ωm (0,w)))
      (W*(derivWithin (fun w => φm (0,w)) (Icc 0 (2*R)) W)^2)
      (Icc 0 (2*R)) W) := by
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
  obtain ⟨hGi,_,hvertex⟩ := bn11_gauge_vertex hae heb hs hzero hΩ hvr hG
  change Gi 0 = a at hGi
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
  have hconeM : ∀ W ∈ Icc 0 (2*R), (0,W) ∈ kM 0 (G e) (2*r (a,b)) := by
    intro W hW
    exact ⟨le_rfl,(hG.mapsTo he).1,hW.1,hW.2.trans (by linarith)⟩
  exact ⟨hG,hGa,bn11_polygon_image hG he,hsol,hvertex,htrace,
    bn11_cone_ray hR hsol hconeM (fun W hW => (htrace W hW).1)⟩

end CriticalCollapse.BnChainB
