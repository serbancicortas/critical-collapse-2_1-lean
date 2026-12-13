module

public import CriticalCollapse.Proofs.BnChainA.ExteriorSeamTrace
public import CriticalCollapse.Proofs.BnChainA.LapseRescaling
public import CriticalCollapse.Proofs.RrChainD.GSourceChart

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set DoubleNull Elem GammaCe RrChainC RrChainD
open scoped ContDiff

/-- For the actual exterior cone carrier, the whole-cone P66 derivative
takes the same value as the source integrand, and the normalized
outgoing trace is the prescribed perturbed lapse divided by this
derivative (BNASM-CLOSE §2 and P66-BOOTSTRAP L.169–185). -/
theorem bnasm_full_integral_outgoing_lapse {n : ℕ} {t eps Λ v V V₀ : ℝ}
    (hV : V < 0) (hV₀ : 0 < V₀)
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v V V₀) :
    let I := Icc V V₀
    let γ := fun x => E.OmegaSq (t,x) / derivWithin (fun y => E.radius (t,y)) I x
    let W := fun x => ∫ z in (0 : ℝ)..x, (2*|t|^(b0c n^2)/γ z)^(eps*(2-eps))
    ∀ x ∈ I, 0 < derivWithin W I x ∧
      E.OmegaEpsSq (t,x) / derivWithin W I x =
        |t|^(-eps*(b0c n^2)*(2-eps)) * E.OmegaSq (t,x) := by
  intro I γ W
  let L := coneLogJacobian E (b0c n^2)
  let g := fun x => Real.exp (L x)
  have hL := strip2G_actualLogJacobianC3 (a := b0c n^2) E
  have hg : ContDiffOn ℝ 3 g I := hL.exp
  have hgp : ∀ x ∈ I, 0 < g x := fun _ _ => Real.exp_pos _
  obtain ⟨_,_,_,_,_,_,_,_, hDer,_⟩ :=
    P66ExtB.integralCoordinate_chart hV.le hV₀ hg hgp
  have hD (x : ℝ) (hx : x ∈ I) :
      derivWithin (fun y => E.radius (t,y)) I x = partialV E.domain E.radius (t,x) := by
    have hLine : HasDerivWithinAt (fun y : ℝ => (t,y)) (0,1) I x := by
      simpa using (hasDerivWithinAt_const x I t).prodMk (hasDerivWithinAt_id x I)
    have hr := (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone x hx)).hasFDerivWithinAt
    exact (hr.comp_hasDerivWithinAt x hLine E.cone).derivWithin
      (uniqueDiffOn_Icc (hV.trans hV₀) x hx)
  have hLapse (x : ℝ) (hx : x ∈ I) : 0 < E.OmegaSq (t,x) :=
    E.solution.2.2.2.2.2.1 _ (E.cone x hx)
  have hgt (x : ℝ) (hx : x ∈ I) :
      g x = (2*|t|^(b0c n^2)/γ x)^(eps*(2-eps)) := by
    dsimp [g,L,γ,coneLogJacobian]
    rw [hD x hx]
    have hBase : 0 < 2*|t|^(b0c n^2)/(E.OmegaSq (t,x)/partialV E.domain E.radius (t,x)) :=
      div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
        (div_pos (hLapse x hx) (E.dRadius_pos x hx))
    exact Real.exp_log (Real.rpow_pos_of_pos hBase _)
  have hW : EqOn W (fun x => ∫ z in (0 : ℝ)..x, g z) I := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro z hz
    exact (hgt z (uIcc_subset_Icc ⟨hV.le,hV₀.le⟩ hx hz)).symm
  intro x hx
  rw [derivWithin_congr hW (hW hx), hDer x hx]
  refine ⟨hgp x hx,?_⟩
  rw [hgt x hx]
  change E.OmegaEpsSq (t,x) /
    (2*|t|^(b0c n^2)/(E.OmegaSq (t,x)/derivWithin (fun y => E.radius (t,y)) I x))^(eps*(2-eps)) = _
  rw [hD x hx]
  have he : 0 < E.OmegaEpsSq (t,x) :=
    E.solutionEps.2.2.2.2.2.1 _ (E.coneEps x hx)
  have hLog := gammaFormulaOnCEps_exterior E x hx
  rw [E.dRadius_eq hx] at hLog
  exact bn02_lapse_rescaling_algebra (hLapse x hx) he (E.dRadius_pos x hx)
    (abs_pos.mpr D.ha.ne) hLog

end CriticalCollapse.BnChainA
