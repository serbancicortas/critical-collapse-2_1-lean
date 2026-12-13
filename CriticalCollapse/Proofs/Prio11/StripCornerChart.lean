module

public import CriticalCollapse.Proofs.P66ExtB.PowerCoordinate
public import CriticalCollapse.Proofs.B0.Mono
public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer
public import CriticalCollapse.Proofs.RrChainD.SourceCornerLapse
public import CriticalCollapse.Proofs.LocRi191.Backward

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set GammaCe RrChainC RrChainD Rrx294 P66ExtB DoubleNull

/-- Graph node P66-CORNER (TeX L.2686–2692, P66-BOOTSTRAP L421–432).
The inverse on the negative STRIP2-G chart is the restriction of the
full-cone inverse used in P66, with the same inverse Jacobian.
The lapse normalization follows from the characteristic Raychaudhuri
equation on the actual prescribed exterior data. -/
theorem p66Corner_stripChartIdentification {b ε Λ v x y q : ℝ}
    {D : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData D v x y) (hx : x < 0) (hy : 0 < y)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hData : ∀ z ∈ Icc x y,
      E.OmegaSq (b,z) = Ω (b,z) ∧ E.radius (b,z) = r (b,z) ∧ E.phi (b,z) = φ (b,z)) :
    let S := Icc x y
    let γ := fun z => Ω (b,z)/derivWithin (fun t => r (b,t)) S z
    let F := fun z => ∫ t in (0 : ℝ)..z, (2*|b|^q/γ t)^(ε*(2-ε))
    let T := Icc (F x) (F y)
    let V := Function.invFunOn F S
    let w := tildeV ε q |b| (fun z => E.OmegaSq (b,z)/partialV E.domain E.radius (b,z))
    let fi := Function.invFunOn w (Icc x 0)
    F x < 0 ∧ 0 < F y ∧ EqOn w F S ∧
    ∀ z ∈ Icc (F x) 0,
      fi z = V z ∧
      Real.exp (-coneLogJacobian E q (fi z)) = derivWithin V T z ∧
      E.radiusEps (b,fi z) = r (b,V z) ∧
      E.phiEps (b,fi z) = (1-ε)*φ (b,V z) ∧
      Real.log (E.OmegaEpsSq (b,fi z) * derivWithin V T z) =
        -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V z)) := by
  intro S γ F T V w fi
  let g := fun z => E.OmegaSq (b,z)/partialV E.domain E.radius (b,z)
  have hgpos (z : ℝ) (hz : z ∈ S) : 0 < g z :=
    div_pos (E.solution.2.2.2.2.2.1 _ (E.cone z hz)) (E.dRadius_pos z hz)
  have hEq : EqOn g γ S := by
    intro z hz
    have hd := B0.hasDerivWithinAt_vslice
      (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone z hz)) E.cone
    have hR : EqOn (fun t => r (b,t)) (fun t => E.radius (b,t)) S :=
      fun t ht => (hData t ht).2.1.symm
    dsimp [g,γ]
    rw [(hData z hz).1,derivWithin_congr hR (hR hz),
      hd.derivWithin (uniqueDiffOn_Icc (hx.trans hy) z hz)]
  have hg : ContDiffOn ℝ 3 g S := by
    have hmap : ContDiffOn ℝ 3 (fun z : ℝ => (b,z)) S := by fun_prop
    exact (E.solution.2.2.1.comp hmap E.cone).div
      ((contDiffOn_partialV (n := 3)
        (by convert E.solution.2.2.2.1 using 1; norm_num) E.solution.2.1).comp hmap E.cone)
      (fun z hz => (E.dRadius_pos z hz).ne')
  have hk : 0 < 2*|b|^q :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) q)
  have hγpos (z : ℝ) (hz : z ∈ S) : 0 < γ z := hEq hz ▸ hgpos z hz
  obtain ⟨hFzero,_,_,hF,hmap,hleft,hright,_,hDF,_,hDV⟩ :=
    powerCoordinate_chart (s := ε*(2-ε)) hx.le hy hk (hg.congr hEq.symm) hγpos
  change F 0 = 0 at hFzero
  have hFm : StrictMonoOn F S := Model2.strictMonoOn_of_derivWithin_pos
    ordConnected_Icc hF.continuousOn (fun z hz => by
      rw [hDF z hz]
      exact Real.rpow_pos_of_pos (div_pos hk (hγpos z hz)) _)
  have hl : F x < 0 :=
    (hFm ⟨le_rfl,(hx.trans hy).le⟩ ⟨hx.le,hy.le⟩ hx).trans_eq hFzero
  have hr : 0 < F y :=
    hFzero.symm.trans_lt (hFm ⟨hx.le,hy.le⟩ ⟨(hx.trans hy).le,le_rfl⟩ hy)
  have hChart : EqOn w F S := by
    intro z hz
    dsimp only [w,tildeV,F]
    apply intervalIntegral.integral_congr
    intro t ht
    have htS : t ∈ S := by
      rw [uIcc] at ht
      exact ⟨(le_min hx.le hz.1).trans ht.1,ht.2.trans (max_le hy.le hz.2)⟩
    change (2*|b|^q/g t)^_ = (2*|b|^q/γ t)^_
    rw [hEq htS]
  have hxS : x ∈ S := ⟨le_rfl,(hx.trans hy).le⟩
  have hwx := hChart hxS
  have hSmall := strip2G_actualChartC4 (a := q) E hx hy.le
  refine ⟨hl,hr,hChart,?_⟩
  intro z hz
  have hzT : z ∈ T := ⟨hz.1,hz.2.trans hr.le⟩
  have hzsmall : z ∈ Icc (w x) 0 := by rwa [hwx]
  have hfi := hSmall.mapsTo_inv hzsmall
  have hfiS : fi z ∈ S := ⟨hfi.1,hfi.2.trans hy.le⟩
  have hInv : fi z = V z :=
    hFm.injOn hfiS (hmap hzT)
      ((hChart hfiS).symm.trans ((hSmall.rightInvOn hzsmall).trans (hright hzT).symm))
  have hJacLog (u : ℝ) (hu : u ∈ S) :
      coneLogJacobian E q u =
        ε*(2-ε)*(Real.log (2*|b|^q)-Real.log (g u)) := by
    change Real.log ((2*|b|^q/g u)^(ε*(2-ε))) = _
    rw [Real.log_rpow (div_pos hk (hgpos u hu)),Real.log_div hk.ne' (hgpos u hu).ne']
  have hJ : Real.exp (-coneLogJacobian E q (fi z)) = derivWithin V T z := by
    rw [hJacLog _ hfiS,hDV z hzT]
    change _ = Real.exp (-(ε*(2-ε))*Real.log (2*|b|^q)+ε*(2-ε)*Real.log (γ (V z)))
    rw [← hInv,← hEq hfiS]
    congr 1
    ring
  refine ⟨hInv,hJ,?_,?_,?_⟩
  · rw [E.radius_data _ hfiS, (hData _ hfiS).2.1,hInv]
  · rw [E.scalar_data _ hfiS, (hData _ hfiS).2.2,hInv]
  have hbg := E.solution.2.2.2.2.2.1 _ (E.cone _ hfiS)
  have hp := E.solutionEps.2.2.2.2.2.1 _ (E.coneEps _ hfiS)
  have hdr := E.dRadius_pos _ hfiS
  have hGamma := gammaFormulaOnCEps_exterior E _ hfiS
  rw [E.dRadius_eq hfiS,Real.log_div hp.ne' hdr.ne'] at hGamma
  change _ = (1-ε)^2 * Real.log (g (fi z)) + ε*(2-ε)*Real.log 2 at hGamma
  have hlogg : Real.log (g (fi z)) =
      Real.log (E.OmegaSq (b,fi z)) - Real.log (partialV E.domain E.radius (b,fi z)) :=
    Real.log_div hbg.ne' hdr.ne'
  rw [← hJ, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,hJacLog _ hfiS,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) q).ne',
    Real.log_rpow (abs_pos.mpr D.ha.ne),← hInv,← (hData _ hfiS).1]
  linear_combination hGamma + hlogg

/-- Graph node P66-CORNER, RG clause (P66-BOOTSTRAP L421–432).
On a covered mixed strip the actual STRIP2-G fields give the equations,
positive radius and all normalized outgoing traces in the P66 chart.
The prescribed outgoing radius and scalar traces determine the lapse
from the centre normalization, through the seam and up to zero. -/
theorem p66Corner_rgFromPrescribedStrip {a b ε Λ v x y q : ℝ}
    {D : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData D v x y)
    (hab : a < b) (hx : x < 0) (hy : 0 < y)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hData : ∀ z ∈ Icc x y,
      E.OmegaSq (b,z) = Ω (b,z) ∧ E.radius (b,z) = r (b,z) ∧ E.phi (b,z) = φ (b,z))
    {K A : Set (ℝ × ℝ)} {α : ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (d : LocRi191.BackwardDevelopment 3 Λ K A centerLine α Ω₀ r₀ φ₀)
    {ξ ξi : ℝ → ℝ}
    (hξ : IsIncrDiffeoOn 4 ξ ξi (Icc x 0) (Icc (ξ x) (ξ 0)))
    (hbv : b < v) (hξx : ξ x = v) (hDer : HasDerivAt ξ E.jacobian x)
    (hInner : ∀ z ∈ Icc b v, (b,z) ∈ d.domain)
    (hInnerR : ∀ z ∈ Icc b v, d.radius (b,z) = D.radius (b,z))
    (hInnerP : ∀ z ∈ Icc b v, d.scalar (b,z) = (1-ε)*D.phi (b,z))
    (hCover : Icc a b ×ˢ Icc (ξ x) (ξ 0) ⊆ d.domain)
    (hR : ∀ z ∈ Icc x 0, d.radius (b,ξ z) = E.radius (b,z))
    (hP : ∀ z ∈ Icc x 0, d.scalar (b,ξ z) = (1-ε)*E.phi (b,z)) :
    let γ := fun z => Ω (b,z)/derivWithin (fun t => r (b,t)) (Icc x y) z
    let F := fun z => ∫ t in (0 : ℝ)..z, (2*|b|^q/γ t)^(ε*(2-ε))
    let V := Function.invFunOn F (Icc x y)
    let N := Icc a b ×ˢ Icc (F x) 0
    let w := tildeV ε q |b| (fun z => E.OmegaSq (b,z)/partialV E.domain E.radius (b,z))
    let fi := Function.invFunOn w (Icc x 0)
    let Ωw := fun p : ℝ × ℝ => d.lapse (p.1,ξ (fi p.2))*
      derivWithin ξ (Icc x 0) (fi p.2)*Real.exp (-coneLogJacobian E q (fi p.2))
    let rw := fun p : ℝ × ℝ => d.radius (p.1,ξ (fi p.2))
    let φw := fun p : ℝ × ℝ => d.scalar (p.1,ξ (fi p.2))
    F x < 0 ∧ 0 < F y ∧
    IsDoubleNullSolution 3 Λ N Ωw rw φw ∧
    (∀ p ∈ N, 0 < rw p) ∧
    ∀ z ∈ Icc (F x) 0,
      φw (b,z) = (1-ε)*φ (b,V z) ∧
      Real.log (Ωw (b,z)) = -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V z)) ∧
      rw (b,z) = r (b,V z) := by
  intro γ F V N w fi Ωw rw φw
  obtain ⟨hl,hr,hChart,hTraces⟩ := p66Corner_stripChartIdentification (q := q) E hx hy hData
  have hwx : w x = F x := hChart ⟨le_rfl,(hx.trans hy).le⟩
  have hN : strip2 a b (w x) = N := by
    rw [hwx]
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩⟩
  have hOld := strip2G_physicalSolution_fromMixed hab hx hξ d.solution hCover
  have hSol := (strip2G_renormalizedSolution_fromMixed (a := q)
    E hab hx hy.le hξ d.solution hCover).1
  have hVertex : d.lapse (b,b) = 1 :=
    (d.centre (b,b) ⟨hInner b ⟨le_rfl,hbv.le⟩,rfl⟩).2.2.1
  have hCorner := strip2G_outgoingCorner_fromPrescribedNegativeTrace D E hbv hx
    hξx hDer d.solution hInner hInnerR hInnerP hVertex
  have hOldTrace := strip2G_prescribedOutgoingTrace E hx hy.le hab.le hOld hR hP hCorner
  have hSmall := strip2G_actualChartC4 (a := q) E hx hy.le
  have hInvMem (z : ℝ) (hz : z ∈ Icc (F x) 0) : fi z ∈ Icc x 0 :=
    hSmall.mapsTo_inv (show z ∈ Icc (w x) 0 from hwx.symm ▸ hz)
  refine ⟨hl,hr,hN ▸ hSol,?_,?_⟩
  · intro p hp
    have hv := hξ.mapsTo (hInvMem p.2 hp.2)
    exact d.positive _ (hCover ⟨hp.1,hv⟩)
      (ne_of_lt (hp.1.2.trans_lt ((hξx.symm ▸ hbv).trans_le hv.1)))
  · intro z hz
    obtain ⟨_,hJ,hrw,hφw,hΩw⟩ := hTraces z hz
    obtain ⟨hΩ',hr',hφ'⟩ := hOldTrace (fi z) (hInvMem z hz)
    exact ⟨hφ'.trans hφw,
      (congrArg Real.log (congrArg₂ (· * ·) hΩ' hJ)).trans hΩw,hr'.trans hrw⟩

end CriticalCollapse.Prio11
