module

public import CriticalCollapse.Proofs.Upg277.BoundedGeometry
public import CriticalCollapse.Proofs.Upg277.ScheduledCanonicalBound
public import CriticalCollapse.Proofs.Upg277.CanonicalAffineArithmetic

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi Rs264
open scoped ENNReal

/-- Graph node C3-UPG(iv), uniform actual canonical restart estimate
(619–622): one low-data coefficient is fixed
before the fields and restart time, and bounds the actual canonical
Y3 norm affinely in old scalar/radius and far tracked sizes. The full
physical chart and inverse normalization are proved internally. -/
theorem c3Upg_scheduledCanonical_boundedScale (K M s L α eta C : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → Λ<0 → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY3 α R d → yNorm α R d ≤ M → centreTriangle 0 a ⊆ D →
      (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C) →
      eta ≤ τ → τ<a → eta=l0/4 → l0 ≤ 1 →
      ∀ P T Q : ℝ, 0 ≤ P → 0 ≤ T → 0 ≤ Q →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) ≤ ENNReal.ofReal Q →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q →
      let u := τ-eta
      let l := min a (u+2*l0)-u
      MemY3 α (r (u,u+l)) (coneDatum r φ u l) ∧
        y3Norm α (r (u,u+l)) (coneDatum r φ u l) ≤ A*(1+P+T+Q) := by
  let H := s*K+K+|geometryBound K s L|+C
  let B := 4*(M+s*K+K+2*C)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨A,hA,hbound⟩ := c3Upg_canonical_numeric_affine K H B eta α
    (zero_le_one.trans hK) hH hB hη
  refine ⟨A,hA,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hNorm hD hv hb hTop hητ hτa hstep hl01 P T Q hP hT hQ hp hr hfp hfr
  have hh := c3Upg_scheduledCanonical_y3Norm_le hdev hΛ hd hNorm hα ha haR hK hD hv hb
    hC hTop hη hητ hτa hstep hl01 hP hT hQ hp hr hfp hfr
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [hL]
  have hHa : 0 ≤ a*K+K+|geometryBound K a L|+C := by positivity
  have hBa : 0 ≤ 4*(M+a*K+K+2*C) := by positivity
  have hmono := c3Upg_lowGeometry_envelope (C_P := s/2) (C := C) (zero_le_one.trans hK) hL0 ha.le (by linarith only [has])
  have hcap : a*K+K+|geometryBound K a L|+C ≤ H := by
    have hs2 : 2*(s/2)=s := by ring
    rw [hs2] at hmono
    exact hmono.1.trans (by dsimp [H]; linarith only [le_abs_self (geometryBound K s L)])
  have hBcap : 4*(M+a*K+K+2*C) ≤ B := by dsimp [B]; gcongr
  apply le_trans ?_ (hbound P T Q hP hT hQ)
  gcongr

end CriticalCollapse.Upg277
