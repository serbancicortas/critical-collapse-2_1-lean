module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE2-M (source L.896): the derivative along a
fixed-u slice is the frozen outgoing partial, even on a closed edge. -/
theorem fixed_slice_hasDeriv {B : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {u x : ℝ}
    (hF : DifferentiableWithinAt ℝ F B (u,x)) :
    HasDerivWithinAt (fun rho => F (u,rho)) (partialV B F (u,x)) (fixedUSlice B u) x := by
  have ht := hF.hasFDerivWithinAt.comp_hasDerivWithinAt x
    (((hasDerivAt_const x u).prodMk (hasDerivAt_id x)).hasDerivWithinAt)
    (fun _ hs => hs)
  exact ht

/-- Graph node RIIE2-M (source L.790 and L.896), elementary chain rule:
the frozen radial partial of log gamma is gamma_r/gamma. -/
theorem model_partialV_log {B : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hB : UniqueDiffWithinAt ℝ B q) (hg : DifferentiableWithinAt ℝ g B q) (hne : g q ≠ 0) :
    partialV B (fun z => Real.log (g z)) q = partialV B g q/g q := by
  have hh := (Real.hasDerivAt_log hne).comp_hasFDerivWithinAt q hg.hasFDerivWithinAt
  have he := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (0,1)) (hh.fderivWithin hB)
  simpa [partialV,Function.comp_def,div_eq_mul_inv,mul_comm] using he

/-- Graph node RIIE2-M (source L.765, L.790, L.896): the three actual
Bondi radial equations used in the weighted assembly follow from the frozen
double-null solution and the defining coordinate pullbacks. No transport or
weighted estimate is assumed. All scalar derivatives remain within their domains. -/
theorem model_bondi_radial_identities {D : Set (ℝ × ℝ)} {L u : ℝ}
    {Omega2 r phi Phi gamma bar N : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D Omega2 r phi)
    (hclosed : D ⊆ closure (interior D))
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    (hPhi : EqOn (fun p => Phi (bondiMap r p)) phi D)
    (hgamma : EqOn (fun p => gamma (bondiMap r p)) (bondiGamma D Omega2 r) D)
    (hbar : EqOn (fun p => bar (bondiMap r p)) (bondiGammabar D r) D)
    (hnull : EqOn (fun p => N (bondiMap r p)) (partialU D phi) D)
    (dPhi : DifferentiableOn ℝ Phi (bondiMap r '' D))
    (dgamma : DifferentiableOn ℝ gamma (bondiMap r '' D))
    (dbar : DifferentiableOn ℝ bar (bondiMap r '' D))
    (dN : DifferentiableOn ℝ N (bondiMap r '' D))
    (hJ : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D) u)) :
    ∀ x ∈ fixedUSlice (bondiMap r '' D) u, x ≠ 0 →
      HasDerivWithinAt (fun rho => gamma (u,rho))
        (gamma (u,x)*x*(derivWithin (fun rho => Phi (u,rho))
          (fixedUSlice (bondiMap r '' D) u) x)^2)
        (fixedUSlice (bondiMap r '' D) u) x ∧
      HasDerivWithinAt (fun rho => bar (u,rho)) (-L*gamma (u,x)*x)
        (fixedUSlice (bondiMap r '' D) u) x ∧
      HasDerivWithinAt (fun rho => N (u,rho))
        (bar (u,x)*derivWithin (fun rho => Phi (u,rho))
          (fixedUSlice (bondiMap r '' D) u) x/(4*x)-N (u,x)/(2*x))
        (fixedUSlice (bondiMap r '' D) u) x := by
  intro x hx hx0
  have hB := BdBondi.bdBondi_image_uniqueDiff hsol.2.1
    (hsol.2.2.2.1.differentiableOn (by norm_num)) (fun p hp => (hpos p hp).ne')
  have hxB : (u,x) ∈ bondiMap r '' D := hx
  obtain ⟨p,hp,hep⟩ := hxB
  have hxB : (u,x) ∈ bondiMap r '' D := by exact ⟨p,hp,hep⟩
  have hrv : partialV D r p ≠ 0 := (hpos p hp).ne'
  have hr : r p = x := congrArg Prod.snd hep
  have hpB : bondiMap r p ∈ bondiMap r '' D := mem_image_of_mem _ hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num : (4 : WithTop ℕ∞) ≠ 0) p hp
  have dP := dPhi (u,x) hxB
  have dG := dgamma (u,x) hxB
  have dB := dbar (u,x) hxB
  have dNN := dN (u,x) hxB
  have hGne : gamma (u,x) ≠ 0 := by
    have hh : gamma (u,x) = bondiGamma D Omega2 r p := by simpa only [hep] using hgamma hp
    rw [hh]
    exact div_ne_zero (hsol.2.2.2.2.2.1 p hp).ne' hrv
  have hphiRad := (gt36_conversion_identities hsol.2.1 hp dr (dPhi _ hpB) hrv).1
  rw [Calc.partialV_congr hPhi hp] at hphiRad
  rw [hep] at hphiRad
  have hphiSlice : derivWithin (fun rho => Phi (u,rho))
      (fixedUSlice (bondiMap r '' D) u) x = partialV (bondiMap r '' D) Phi (u,x) :=
    (fixed_slice_hasDeriv dP).derivWithin (hJ x hx)
  have hlog := BdBondi.bdBondi_logGamma_bondi hsol hgamma hPhi hp hrv
    (dgamma _ hpB) (dPhi _ hpB)
  rw [hep,hr,model_partialV_log (hB _ hxB) dG hGne] at hlog
  have hgeq : partialV (bondiMap r '' D) gamma (u,x) =
      gamma (u,x)*x*(derivWithin (fun rho => Phi (u,rho))
        (fixedUSlice (bondiMap r '' D) u) x)^2 := by
    rw [hphiSlice]
    field_simp [hGne] at hlog
    nlinarith only [hlog]
  have hbeq := BdBondi.bdBondi_gammabar_bondi hsol hgamma hbar hp (hclosed hp) hrv (dbar _ hpB)
  rw [hep,hr] at hbeq
  have hnRad := (gt36_conversion_identities hsol.2.1 hp dr (dN _ hpB) hrv).1
  rw [Calc.partialV_congr hnull hp,
    BdBondi.bdBondi_nullPhi_w hsol hp (hclosed hp) (by simpa only [hr] using hx0)] at hnRad
  have hnvalue : N (u,x) = partialU D phi p := by simpa only [hep] using hnull hp
  have hbvalue : bar (u,x) = -2*partialU D r p := by
    simpa only [hep,bondiGammabar] using hbar hp
  rw [hep] at hnRad
  have hneq : partialV (bondiMap r '' D) N (u,x) =
      bar (u,x)*derivWithin (fun rho => Phi (u,rho))
        (fixedUSlice (bondiMap r '' D) u) x/(4*x)-N (u,x)/(2*x) := by
    rw [hnRad,hphiSlice,hphiRad,hnvalue,hbvalue,← hr]
    field_simp [hrv,show r p ≠ 0 by simpa only [hr] using hx0]
    ring
  exact ⟨by simpa only [hgeq] using fixed_slice_hasDeriv dG,
    by simpa only [hbeq] using fixed_slice_hasDeriv dB,
    by simpa only [hneq] using fixed_slice_hasDeriv dNN⟩

end CriticalCollapse.RiiEps
