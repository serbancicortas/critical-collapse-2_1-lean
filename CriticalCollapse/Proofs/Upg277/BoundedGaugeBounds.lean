module

public import CriticalCollapse.Proofs.Upg277.BoundedGeometry
public import CriticalCollapse.Proofs.Upg277.ScheduledGaugeBound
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
theorem c3Upg_scheduledGauge_boundedScale {Λ R a s α K C τ eta l0 T Q : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hd : MemY3 α R d) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (has : a ≤ s) (haR : a ≤ 2*R) (hK : 1 ≤ K)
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
    let H := s*K+K+|geometryBound K s (|Λ|)|+C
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
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hHa : 0 ≤ a*K+K+|geometryBound K a (|Λ|)|+C := by positivity
  have hmono := c3Upg_lowGeometry_envelope (C_P := s/2) (C := C) hK0 (abs_nonneg Λ) ha.le (by linarith only [has])
  have hs2 : 2*(s/2)=s := by ring
  rw [hs2] at hmono
  have hcap : a*K+K+|geometryBound K a (|Λ|)|+C ≤ s*K+K+|geometryBound K s (|Λ|)|+C :=
    hmono.1.trans (by linarith only [le_abs_self (geometryBound K s (|Λ|))])
  have hh := c3Upg_scheduledGauge_bounds hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar
  refine ⟨hh.1,?_,hh.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro v hv'
    have hx := hh.2.1 v hv'
    refine ⟨hx.1,hx.2.1,hx.2.2.1.trans ?_,hx.2.2.2.1.trans ?_,hx.2.2.2.2.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr
  · gcongr

end CriticalCollapse.Upg277
