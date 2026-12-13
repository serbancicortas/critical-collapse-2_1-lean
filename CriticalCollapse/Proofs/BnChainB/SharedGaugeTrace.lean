module

public import CriticalCollapse.Proofs.BnChainB.GaugeData
public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.Elem.DataMass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function CextO Geom DoubleNull

/-- Graph node BN-11(ii) (BRANCH-NEGATIVE L.348–350).
On the entire common matching cone, the BN-04 development's model
radius and scalar traces are those of the backward member. The
physical outgoing label may be any source chart identification
preserving the prescribed radius and rescaled scalar there. -/
theorem bn11_shared_forward_trace
    {n : ℕ} {Λ ε V₀ Vcut b : ℝ} {V : ℝ → ℝ}
    {rbg φbg rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hV : MapsTo V (Icc (Elem.uEps ε) b) (forwardConeInterval n V₀ ε))
    (hMono : StrictMonoOn (fun v => rbg (Elem.uEps ε,v)) (forwardConeInterval n V₀ ε))
    (hdata : ∀ ξ ∈ Icc (Elem.uEps ε) b,
      rB (Elem.uEps ε,ξ) = rbg (Elem.uEps ε,V ξ) ∧
      φB (Elem.uEps ε,ξ) = (1-ε)*φbg (Elem.uEps ε,V ξ))
    (hdev : IsDevelopment 2 Λ (rbg (Elem.uEps ε,Vcut)) (forwardDatum n rbg φbg V₀ ε)
      (domainOfDependence (rbg (Elem.uEps ε,Vcut))) ΩF rF φF)
    (hg : IsIncrDiffeoOn 4 (fun ξ => 2*rB (Elem.uEps ε,ξ))
      (invFunOn (fun ξ => 2*rB (Elem.uEps ε,ξ)) (Icc (Elem.uEps ε) b))
      (Icc (Elem.uEps ε) b) (Icc 0 (2*rB (Elem.uEps ε,b))))
    (hcut : V b = Vcut) :
    ∀ ξ ∈ Icc (Elem.uEps ε) b,
      rF (0,2*rB (Elem.uEps ε,ξ)) = rB (Elem.uEps ε,ξ) ∧
      φF (0,2*rB (Elem.uEps ε,ξ)) = φB (Elem.uEps ε,ξ) := by
  intro ξ hξ
  have hbound := hg.mapsTo hξ
  have htop := (hdata b ⟨hξ.1.trans hξ.2,le_rfl⟩).1
  rw [hcut] at htop
  have hcone : (0,2*rB (Elem.uEps ε,ξ)) ∈ initialCone (rbg (Elem.uEps ε,Vcut)) := by
    refine ⟨rfl,hbound.1,?_⟩
    exact hbound.2.trans_eq (congrArg (fun r : ℝ => 2*r) htop)
  have htrace := hdev.2.2.2.2.2.2.2.2 _ hcone
  have hrad : (2*rB (Elem.uEps ε,ξ))/2 = rB (Elem.uEps ε,ξ) := by ring
  refine ⟨htrace.1.trans hrad,?_⟩
  rw [htrace.2, hrad, (hdata ξ hξ).1, forwardDatum, forwardAreaInverse,
    hMono.injOn.leftInvOn_invFunOn (hV hξ), (hdata ξ hξ).2]

/-- Graph node BN-11(ii) (BRANCH-NEGATIVE L.348–350).
Specialize the matching-cone trace to the BNC-01 common coordinate and
the same physical cutoff used by the BN-04 forward restriction. The
centre identity and monotone chart determine the whole matching
interval, including the correspondence at the outer endpoint. -/
theorem bn11_canonical_shared_forward_trace
    {n : ℕ} (hn : 1 ≤ n) {Λ ε V₀ Vcut : ℝ} (hε : 0 < ε)
    {rbg φbg rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hcut : Vcut ∈ Icc 0 V₀)
    (hMono : StrictMonoOn (fun v => rbg (Elem.uEps ε,v)) (forwardConeInterval n V₀ ε))
    (hdev : IsDevelopment 2 Λ (rbg (Elem.uEps ε,Vcut)) (forwardDatum n rbg φbg V₀ ε)
      (domainOfDependence (rbg (Elem.uEps ε,Vcut))) ΩF rF φF) :
    let e := Elem.uEps ε
    let ξ := BnChainA.bnc01CommonCoordinate n (e/2)
    let b := ξ Vcut
    let g := fun x => 2*rB (e,x)
    (∀ V ∈ Icc (B0.b0VGamma n e) Vcut,
      rB (e,ξ V) = rbg (e,V) ∧ φB (e,ξ V) = (1-ε)*φbg (e,V)) →
    IsIncrDiffeoOn 4 g (invFunOn g (Icc e b)) (Icc e b) (Icc 0 (g b)) →
    ∀ x ∈ Icc e b, rF (0,g x) = rB (e,x) ∧ φF (0,g x) = φB (e,x) := by
  intro e ξ b g hdata hg
  let Vmin := B0.b0VGamma n e
  let J := Icc Vmin Vcut
  let V := invFunOn ξ J
  have he := Elem.uEps_neg hε
  have hneg : e/2 < 0 := by dsimp [e]; linarith
  have hcentre : ξ Vmin = e := BnChainA.bnc01_common_centre hn hneg (by
    dsimp [e]; linarith)
  obtain ⟨hreg,hmono,_⟩ := BnChainA.bnc01_common_smooth hn hneg
  have hcont : Continuous ξ := hreg.continuous
  change StrictMono ξ at hmono
  have hJ : Vmin ≤ Vcut := (B0.b0Vchart_neg he).le.trans hcut.1
  have himage : ξ '' J = Icc e b := by
    rw [hcont.continuousOn.image_Icc_of_monotoneOn hJ (hmono.monotone.monotoneOn _),
      hcentre]
  have hV : ∀ x ∈ Icc e b, V x ∈ J ∧ ξ (V x) = x := by
    intro x hx
    have hxImage : x ∈ ξ '' J := by rwa [himage]
    have hpre : ∃ t ∈ J, ξ t = x := hxImage
    exact ⟨invFunOn_mem hpre,invFunOn_eq hpre⟩
  refine bn11_shared_forward_trace (V := V) (Vcut := Vcut) ?_ hMono ?_ hdev hg ?_
  · intro x hx
    exact ⟨(hV x hx).1.1,(hV x hx).1.2.trans hcut.2⟩
  · intro x hx
    have h := hdata (V x) (hV x hx).1
    rwa [(hV x hx).2] at h
  · exact hmono.injective.injOn.leftInvOn_invFunOn (show Vcut ∈ J from ⟨hJ,le_rfl⟩)

/-- Graph node BN-11(iv) (BRANCH-NEGATIVE L.354–355).
The unit vertex lapse and the Ray-v equation on the closed model cone
determine exactly the area-radius data lapse. The derivative in the
integrand is on the original closed area-radius interval. -/
theorem bn11_ray_lapse_eq_dataOmega2 {R : ℝ} {Ω d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 1 d (Icc 0 R)) (hΩ : ∀ w ∈ Icc 0 (2*R), 0 < Ω w)
    (hzero : Ω 0 = 1)
    (hRay : ∀ w ∈ Icc 0 (2*R), HasDerivWithinAt (fun v => Real.log (Ω v))
      (w*(derivWithin (fun v => d (v/2)) (Icc 0 (2*R)) w)^2) (Icc 0 (2*R)) w) :
    ∀ ρ ∈ Icc 0 R, Ω (2*ρ) = Elem.dataOmega2 R d ρ := by
  let I := Icc (0 : ℝ) R
  let f := fun s : ℝ => Real.log (Ω (2*s))
  let F := fun s : ℝ => s*(derivWithin d I s)^2
  have hscale : MapsTo (fun s : ℝ => 2*s) I (Icc 0 (2*R)) := by
    intro s hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hdiff : ∀ s ∈ I, HasDerivWithinAt f (F s) I s := by
    intro s hs
    have hhalf : MapsTo (fun v : ℝ => v/2) (Icc 0 (2*R)) I := by
      intro v hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hhalf' : HasDerivAt (fun v : ℝ => v/2) (1/2) (2*s) := by
      simpa using (hasDerivAt_id (2*s)).div_const 2
    have h2s : 2*s/2 = s := by ring
    have hD := (hd.differentiableOn (by norm_num) s hs).hasDerivWithinAt
    have hD' : HasDerivWithinAt d (derivWithin d I s) I (2*s/2) := by
      rw [h2s]
      exact hD
    have hp := (hD'.comp (2*s) hhalf'.hasDerivWithinAt hhalf).derivWithin
      (uniqueDiffOn_Icc (by linarith : 0 < 2*R) _ (hscale hs))
    have hmul : HasDerivAt (fun v : ℝ => 2*v) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    have heq : (2*s*(derivWithin d I s*(1/2))^2)*2 = F s := by
      dsimp [F]
      ring
    rw [← heq, ← hp]
    exact (hRay _ (hscale hs)).comp s hmul.hasDerivWithinAt hscale
  have hcont : ContinuousOn f I := fun s hs => (hdiff s hs).continuousWithinAt
  have hF : ContinuousOn F I :=
    continuousOn_id.mul ((hd.continuousOn_derivWithin (uniqueDiffOn_Icc hR) (by norm_num)).pow 2)
  intro ρ hρ
  have hsub : Icc 0 ρ ⊆ I := Icc_subset_Icc_right hρ.2
  have hInt : (∫ s in (0:ℝ)..ρ, F s) = f ρ-f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.1 (hcont.mono hsub) ?_ ?_
    · intro s hs
      exact ((hdiff s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    · exact (hF.mono hsub).intervalIntegrable_of_Icc hρ.1
  have hz : f 0 = 0 := by simp [f,hzero]
  rw [hz,sub_zero] at hInt
  rw [Elem.dataOmega2]
  change Ω (2*ρ) = Real.exp (∫ s in (0:ℝ)..ρ, F s)
  rw [hInt]
  exact (Real.exp_log (hΩ _ (hscale hρ))).symm

/-- Graph node BN-11(iv) (BRANCH-NEGATIVE L.354–355).
The initial cone of the model-gauge backward member carries the exact
constraint lapse of its area-radius datum, including both endpoints. -/
theorem bn11_backward_lapse {Λ a e b R : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hae : a < e) (heb : e < b) (hR : 0 < R) (hcap : R ≤ r (a,b))
    (hs : IsDoubleNullSolution 3 Λ (kM a e b) Ω r φ)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) r p)
    (hzero : r (a,a) = 0) (hΩ : Ω (a,a) = 1)
    (hvr : partialV (kM a e b) r (a,a) = 1/2) :
    let G := fun x => 2*r (a,x)
    let Gi := invFunOn G (Icc a b)
    let Ωm := fun p : ℝ × ℝ => Ω (Gi p.1,Gi p.2)/
      (derivWithin G (Icc a b) (Gi p.1)*derivWithin G (Icc a b) (Gi p.2))
    ∀ W ∈ Icc 0 (2*R),
      Ωm (0,W) = Elem.dataOmega2 R (coneDatum a a b r φ) (W/2) := by
  intro G Gi Ωm
  let φm := fun p : ℝ × ℝ => φ (Gi p.1,Gi p.2)
  let d := coneDatum a a b r φ
  obtain ⟨hG,_,_,hsol,hunit,htrace,hRay⟩ :=
    bn11_backward_data hae heb hR hcap hs hpos hzero hΩ hvr
  change IsDoubleNullSolution 3 Λ (kM 0 (G e) (2*r (a,b))) Ωm
    (fun p => r (Gi p.1,Gi p.2)) φm at hsol
  have hCone : MapsTo (fun W : ℝ => (0,W)) (Icc 0 (2*R)) (kM 0 (G e) (2*r (a,b))) :=
    fun W hW => ⟨le_rfl,(hG.mapsTo (show e ∈ Icc a b from ⟨hae.le,heb.le⟩)).1,
      hW.1,hW.2.trans (by linarith)⟩
  have htraceEq : EqOn (fun W : ℝ => φm (0,W)) (fun W : ℝ => d (W/2)) (Icc 0 (2*R)) :=
    fun W hW => (htrace W hW).2
  have hArea : ContDiffOn ℝ 1 d (Icc 0 R) := by
    have hmap : MapsTo (fun ρ : ℝ => (0,2*ρ)) (Icc 0 R) (kM 0 (G e) (2*r (a,b))) :=
      fun ρ hρ => hCone (show 2*ρ ∈ Icc 0 (2*R) from
        ⟨by linarith [hρ.1],by linarith [hρ.2]⟩)
    have hφ1 : ContDiffOn ℝ 1 φm (kM 0 (G e) (2*r (a,b))) :=
      hsol.2.2.2.2.1.of_le (by norm_num)
    refine (hφ1.comp
      (contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_id)) hmap).congr ?_
    intro ρ hρ
    have hW : 2*ρ ∈ Icc 0 (2*R) := ⟨by linarith [hρ.1],by linarith [hρ.2]⟩
    simpa only [Function.comp_apply, id_eq, show 2*ρ/2 = ρ by ring] using (htraceEq hW).symm
  have hRay' (W : ℝ) (hW : W ∈ Icc 0 (2*R)) :
      HasDerivWithinAt (fun w => Real.log (Ωm (0,w)))
        (W*(derivWithin (fun w => d (w/2)) (Icc 0 (2*R)) W)^2) (Icc 0 (2*R)) W := by
    have h := hRay W hW
    rw [derivWithin_congr htraceEq (htraceEq hW)] at h
    exact h
  have hray := bn11_ray_lapse_eq_dataOmega2 hR hArea
    (fun W hW => hsol.2.2.2.2.2.1 _ (hCone hW)) hunit hRay'
  intro W hW
  have hρ : W/2 ∈ Icc 0 R := ⟨by linarith [hW.1],by linarith [hW.2]⟩
  simpa only [show 2*(W/2) = W by ring] using hray (W/2) hρ

end CriticalCollapse.BnChainB
