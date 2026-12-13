module

public import CriticalCollapse.Proofs.Upg277.ScheduledRadiusBound
public import CriticalCollapse.Proofs.Upg277.ShiftGaugeBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual second model-gauge chart
(619–622): the actual restart map G(v)=2r(u,v)
has uniform low jets and explicit fourth sup/Holder caps. Every chart
and piece Holder input is supplied internally from the source low
data and actual old/far tracked radius sizes. -/
theorem c3Upg_scheduledGauge_bounds {Λ R a α K C τ eta l0 T Q : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hd : MemY3 α R d) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a ≤ 2*R) (hK : 1 ≤ K)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a) (hstep : eta=l0/4)
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hOld : c3xHolderDerivativeSize 4 (α-1/2)
      (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T)
    (hFar : c3xHolderDerivativeSize 4 (α-1/2)
      (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q) :
    let u := τ-eta
    let t := min a (u+2*l0)
    let G := fun v => 2*r (u,v)
    let H := a*K+K+|geometryBound K a (|Λ|)|+C
    let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
      (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
    ContDiffOn ℝ 4 G (Icc u t) ∧
      (∀ v ∈ Icc u t,
        2*K⁻¹ ≤ derivWithin G (Icc u t) v ∧ derivWithin G (Icc u t) v ≤ 2*K ∧
        |iteratedDerivWithin 2 G (Icc u t) v| ≤ 2*H ∧
        |iteratedDerivWithin 3 G (Icc u t) v| ≤ 2*H ∧
        |iteratedDerivWithin 4 G (Icc u t) v| ≤ 2*(2*H/eta+F*(8*eta)^(α-1/2))) ∧
      holderSemi1 (α-1/2) (Icc u t) (iteratedDerivWithin 4 G (Icc u t)) ≤ ENNReal.ofReal (2*F) := by
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let H := a*K+K+|geometryBound K a (|Λ|)|+C
  let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
    (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
  have ht : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith
  have hl : 0 < l := by dsimp [l,u]; linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hchart := c3Upg_scheduledRadius_bounds hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar
  have hcap : ∀ x ∈ Icc (0:ℝ) l,
      K⁻¹ ≤ derivWithin (fun x => r (u,u+x)) (Icc 0 l) x ∧
      derivWithin (fun x => r (u,u+x)) (Icc 0 l) x ≤ (K⁻¹)⁻¹ ∧
      |iteratedDerivWithin 2 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 3 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 4 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ 2*H/eta+F*(8*eta)^(α-1/2) := by
    simpa only [inv_inv] using hchart.2.2.1
  have hs := c3Upg_shiftGauge_bounds (u := u) hl hF hchart.1 hcap hchart.2.2.2
  have he : (fun v => 2*r (u,u+(v-u)))=(fun v => 2*r (u,v)) := by
    funext v
    rw [add_sub_cancel]
  have hend : u+l=t := by dsimp [l]; ring
  simpa only [u,t,l,H,F,inv_inv,add_sub_cancel_left,add_sub_cancel] using hs

end CriticalCollapse.Upg277
