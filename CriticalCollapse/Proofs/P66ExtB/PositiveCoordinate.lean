module

public import CriticalCollapse.Proofs.P66ExtB.LandedCoordinate

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set GammaCe

/-- P66-TRANS, TeX L2686 and L2779. The positive strip of the integral chart
and the transformed actual data are independent of which negative endpoint
was used to construct the chart. This uses equality of the background traces
on the positive interval, so the two negative portions need not be identified. -/
theorem sourceRenormalizedCoordinate_positive {b ε Λ vC VC lo V₀ q : ℝ}
    {D : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData D vC VC V₀) (hVC : VC ≤ 0) (hlo : lo ≤ 0)
    (hV₀ : 0 < V₀) (Ω r φ : ℝ → ℝ)
    (hr : DifferentiableOn ℝ r (Icc lo V₀))
    (eΩ : EqOn Ω (fun v => E.OmegaSq (b,v)) (Icc 0 V₀))
    (er : EqOn r (fun v => E.radius (b,v)) (Icc 0 V₀))
    (eφ : EqOn φ (fun v => E.phi (b,v)) (Icc 0 V₀)) :
    let S := Icc lo V₀
    let γ := fun v => Ω v / derivWithin r S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
    let W := F V₀
    let T := Icc (F lo) W
    let V := Function.invFunOn F S
    let P := Icc 0 W
    0 < W → P ⊆ T → ContDiffOn ℝ 4 V T →
    MapsTo V P (Icc 0 V₀) → RightInvOn V F T →
    EqOn (fun w => E.phiEps (b,V w)) (fun w => (1-ε)*φ (V w)) P ∧
    EqOn (fun w => Real.log (E.OmegaEpsSq (b,V w)*derivWithin V T w))
      (fun w => -ε*q*(2-ε)*Real.log |b| + Real.log (Ω (V w))) P ∧
    EqOn (fun w => E.radiusEps (b,V w)) (fun w => r (V w)) P := by
  intro S γ F W T V P hW hPT hV hMap hRight
  let Se := Icc VC V₀
  let γe := fun v => E.OmegaSq (b,v) / derivWithin (fun v => E.radius (b,v)) Se v
  let Fe := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γe t)^(ε*(2-ε))
  let Te := Icc (Fe VC) (Fe V₀)
  let Ve := Function.invFunOn Fe Se
  have hp : Icc (0 : ℝ) V₀ ⊆ S := Icc_subset_Icc hlo le_rfl
  have hpe : Icc (0 : ℝ) V₀ ⊆ Se := Icc_subset_Icc hVC le_rfl
  have hre : DifferentiableOn ℝ (fun v => E.radius (b,v)) Se :=
    (E.solution.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) E.cone).differentiableOn
      (by norm_num)
  have hγ : EqOn γ γe (Icc 0 V₀) := by
    intro v hv
    have hdiff := uniqueDiffOn_Icc hV₀ v hv
    dsimp [γ,γe]
    rw [eΩ hv, ← derivWithin_subset hp hdiff (hr _ (hp hv)),
      derivWithin_congr er (er hv), derivWithin_subset hpe hdiff (hre _ (hpe hv))]
  have hF : EqOn F Fe (Icc 0 V₀) := by
    intro v hv
    dsimp [F,Fe]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv.1] at ht
    dsimp only
    rw [hγ ⟨ht.1,ht.2.trans hv.2⟩]
  have hTop : W = Fe V₀ := hF ⟨hV₀.le,le_rfl⟩
  obtain ⟨hZero,_,hIm,_,hVe,_,hLeft,_,_,hNorm,_⟩ :=
    sourceRenormalizedCoordinate_inverse (q := q) E hVC hV₀
  change Fe 0 = 0 at hZero
  change Fe '' Se = Te at hIm
  change ContDiffOn ℝ 4 Ve Te at hVe
  change LeftInvOn Ve Fe Se at hLeft
  change ∀ w ∈ Te, E.OmegaEpsSq (b,Ve w)*derivWithin Ve Te w =
    |b|^(-ε*q*(2-ε))*E.OmegaSq (b,Ve w) at hNorm
  have hPTe : P ⊆ Te := by
    have hFe0 : Fe 0 ∈ Te := hIm ▸ mem_image_of_mem Fe ⟨hVC,hV₀.le⟩
    rw [hZero] at hFe0
    intro w hw
    exact ⟨hFe0.1.trans hw.1,hw.2.trans_eq hTop⟩
  have hInv : EqOn V Ve P := by
    intro w hw
    have hx := hMap hw
    have he : Fe (V w) = w := (hF hx).symm.trans (hRight (hPT hw))
    exact (hLeft (hpe hx)).symm.trans (congrArg Ve he)
  have hDeriv (w : ℝ) (hw : w ∈ P) : derivWithin V T w = derivWithin Ve Te w := by
    have hdiff := uniqueDiffOn_Icc hW w hw
    rw [← derivWithin_subset hPT hdiff ((hV.differentiableOn (by norm_num)) _ (hPT hw)),
      derivWithin_congr hInv (hInv hw),
      derivWithin_subset hPTe hdiff ((hVe.differentiableOn (by norm_num)) _ (hPTe hw))]
  refine ⟨?_,?_,?_⟩
  · intro w hw
    change E.phiEps (b,V w) = (1-ε)*φ (V w)
    rw [eφ (hMap hw)]
    exact E.scalar_data _ (hpe (hMap hw))
  · intro w hw
    change Real.log (E.OmegaEpsSq (b,V w)*derivWithin V T w) =
      -ε*q*(2-ε)*Real.log |b| + Real.log (Ω (V w))
    have hpΩ : 0 < Ω (V w) := by
      rw [eΩ (hMap hw)]
      exact E.solution.2.2.2.2.2.1 _ (E.cone _ (hpe (hMap hw)))
    have hTrace : Ω (V w) = E.OmegaSq (b,V w) := eΩ (hMap hw)
    rw [hDeriv w hw,hInv hw,hNorm w (hPTe hw),← hInv hw,← hTrace,
      Real.log_mul (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _).ne'
        hpΩ.ne',Real.log_rpow (abs_pos.mpr D.ha.ne)]
  · intro w hw
    change E.radiusEps (b,V w) = r (V w)
    rw [er (hMap hw)]
    exact E.radius_data _ (hpe (hMap hw))


/-- P66-TRANS, TeX L2322–2328, L2342–2345 and L2681. Propagate the
quotient-lapse identity from the overlap endpoint using the prescribed
exterior Raychaudhuri ODE on the cone. The perturbation here consists
only of the characteristic traces supplied by Definition 6.1. -/
theorem sourceExterior_lapse_from_normalization {b ε Λ VC V₀ : ℝ}
    {P : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hV : VC < V₀) (hsol : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hCone : ∀ v ∈ Icc VC V₀, (b,v) ∈ P)
    (hSlope : ∀ v ∈ Icc VC V₀, 0 < partialV P r (b,v))
    (Ωold : ℝ → ℝ) :
    let S := Icc VC V₀
    let rC := fun v => r (b,v)
    let d := derivWithin rC S
    let p := derivWithin (fun v => φ (b,v)) S
    let γ := fun v => Ω (b,v)/d v
    (∀ v ∈ S, 0 < Ωold v) →
    (∀ v ∈ S, HasDerivWithinAt (fun t => Real.log (Ωold t))
      ((derivWithin d S v + rC v*((1-ε)*p v)^2)/d v) S v) →
    Real.log (Ωold VC/d VC) = (1-ε)^2*Real.log (γ VC)+ε*(2-ε)*Real.log 2 →
    ∀ v ∈ S, Ωold v = (2/γ v)^(ε*(2-ε))*Ω (b,v) := by
  intro S rC d p γ hOld hRay hMatch
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hV
  have hR : ContDiffOn ℝ 4 rC S :=
    hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hCone
  have hRd (x : ℝ) (hx : x ∈ S) : d x = partialV P r (b,x) :=
    (trace_hasDerivWithinAt hCone
      ((hsol.2.2.2.1.differentiableOn (by norm_num)) _ (hCone x hx))).derivWithin (hU x hx)
  have hPd (x : ℝ) (hx : x ∈ S) : p x = partialV P φ (b,x) :=
    (trace_hasDerivWithinAt hCone
      ((hsol.2.2.2.2.1.differentiableOn (by norm_num)) _ (hCone x hx))).derivWithin (hU x hx)
  have hd (x : ℝ) (hx : x ∈ S) : 0 < d x := (hRd x hx).symm ▸ hSlope x hx
  have hdReg : ContDiffOn ℝ 1 d S := hR.derivWithin hU (by norm_num)
  have hdDiff : DifferentiableOn ℝ d S := hdReg.differentiableOn (by norm_num)
  let f := fun x => Real.log (Ωold x/d x)
  let g := fun x => (1-ε)^2*Real.log (γ x)+ε*(2-ε)*Real.log 2
  let rhs := fun x => (1-ε)^2*(rC x*(p x)^2/d x)
  have hf (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt f (rhs x) S x := by
    have h := (hRay x hx).sub ((hdDiff x hx).hasDerivWithinAt.log (hd x hx).ne')
    have hEq : EqOn (fun y => Real.log (Ωold y)-Real.log (d y)) f S := by
      intro y hy
      exact (Real.log_div (hOld y hy).ne' (hd y hy).ne').symm
    convert h.congr_of_mem hEq.symm hx using 1
    dsimp [rhs]
    ring
  have hg (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt g (rhs x) S x := by
    have h := solution_logGamma_derivative hsol hCone hSlope hx
    have hEq : EqOn (fun y => Real.log (Ω (b,y)/partialV P r (b,y)))
        (fun y => Real.log (γ y)) S := by
      intro y hy
      change Real.log (Ω (b,y)/partialV P r (b,y)) = Real.log (Ω (b,y)/d y)
      rw [hRd y hy]
    rw [← hRd x hx,← hPd x hx] at h
    simpa [g,rhs,rC,add_comm] using
      ((h.congr_of_mem hEq.symm hx).const_mul ((1-ε)^2)).const_add (ε*(2-ε)*Real.log 2)
  have hLog : EqOn f g S :=
    eq_of_has_deriv_right_eq
      (fun x hx => (hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
      (fun x hx => (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
      (fun x hx => (hf x hx).continuousWithinAt) (fun x hx => (hg x hx).continuousWithinAt) hMatch
  intro v hv
  have hΩ := hsol.2.2.2.2.2.1 _ (hCone v hv)
  have hγ : 0 < γ v := div_pos hΩ (hd v hv)
  have hratio : 0 < 2/γ v := div_pos (by norm_num) hγ
  have hFactor : 0 < (2/γ v)^(ε*(2-ε)) := Real.rpow_pos_of_pos hratio _
  apply Real.log_injOn_pos (hOld v hv) (mul_pos hFactor hΩ)
  have he := hLog hv
  change Real.log (Ωold v/d v) = (1-ε)^2*Real.log (γ v)+ε*(2-ε)*Real.log 2 at he
  have hγLog : Real.log (γ v) = Real.log (Ω (b,v))-Real.log (d v) :=
    Real.log_div hΩ.ne' (hd v hv).ne'
  rw [Real.log_div (hOld v hv).ne' (hd v hv).ne'] at he
  rw [Real.log_mul hFactor.ne' hΩ.ne',Real.log_rpow hratio,
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hγ.ne']
  linear_combination he + hγLog

end CriticalCollapse.P66ExtB
