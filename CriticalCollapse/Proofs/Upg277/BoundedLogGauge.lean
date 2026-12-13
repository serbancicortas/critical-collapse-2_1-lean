module

public import CriticalCollapse.Proofs.Upg277.BoundedGeometry
public import CriticalCollapse.Proofs.Upg277.LogGaugeAffine

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), uniform actual additive lapse transport
(619–622): the scheduled physical log-slope's
third Holder cap is affine in old/far radius sizes. The single low-data
coefficient precedes the fields, restart time and both high sizes. -/
theorem c3Upg_scheduledLogGauge_boundedScale (K s L α eta C : ℝ)
    (hK : 1 ≤ K) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → Λ<0 → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY3 α R d → centreTriangle 0 a ⊆ D →
      (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C) →
      eta ≤ τ → τ<a → eta=l0/4 →
      ∀ T Q : ℝ, 0 ≤ T → 0 ≤ Q →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q →
      let u := τ-eta
      let l := min a (u+2*l0)-u
      let G := fun v => 2*r (u,u+v)
      ContDiffOn ℝ 3 (fun v => Real.log (derivWithin G (Icc 0 l) v)) (Icc 0 l) ∧
        holderSemi1 (α-1/2) (Icc 0 l)
          (iteratedDerivWithin 3 (fun v => Real.log (derivWithin G (Icc 0 l) v)) (Icc 0 l)) ≤
            ENNReal.ofReal (A*(1+T+Q)) := by
  let H := s*K+K+|geometryBound K s L|+C
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hc : 0 < 2*K⁻¹ := by positivity
  obtain ⟨A,hA,hbound⟩ := c3Upg_logGauge_numeric_affine (2*K⁻¹) H eta α hc hH hη
  refine ⟨A,hA,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hD hv hb hTop hητ hτa hstep T Q hT hQ hOld hFar
  have hh := c3Upg_scheduledLogGauge_bound hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [hL]
  have hHa : 0 ≤ a*K+K+|geometryBound K a L|+C := by positivity
  have hmono := c3Upg_lowGeometry_envelope (C_P := s/2) (C := C) (zero_le_one.trans hK) hL0 ha.le (by linarith only [has])
  have hcap : a*K+K+|geometryBound K a L|+C ≤ H := by
    have hs2 : 2*(s/2)=s := by ring
    rw [hs2] at hmono
    exact hmono.1.trans (by dsimp [H]; linarith only [le_abs_self (geometryBound K s L)])
  apply le_trans ?_ (hbound T Q hT hQ)
  gcongr

end CriticalCollapse.Upg277
