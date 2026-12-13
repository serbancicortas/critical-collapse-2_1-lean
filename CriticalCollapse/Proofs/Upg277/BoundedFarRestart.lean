module

public import CriticalCollapse.Proofs.Upg277.BoundedCanonical
public import CriticalCollapse.Proofs.Upg277.BoundedFarAffine
public import CriticalCollapse.Proofs.Upg277.FarAffineArithmetic

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi Rs264
open scoped ENNReal

/-- Graph node C3-UPG(iv), full actual far-to-restart chain
(619–622): the actual far estimate supplies its
own physical edge caps, and the actual canonical restart estimate
supplies its own radius chart. Both bounds are affine in the original
Y3 norm and the three old tracked sizes, with coefficients chosen
before the fields and restart time. No far or chart estimate remains
an input of this theorem. -/
theorem c3Upg_far_and_restart_boundedScale (K M s L α eta C : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ F A : ℝ, 0 ≤ F ∧ 0 ≤ A ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → Λ<0 → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY3 α R d → yNorm α R d ≤ M → centreTriangle 0 a ⊆ D →
      (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C) →
      eta ≤ τ → τ<a → eta=l0/4 → l0 ≤ 1 →
      ∀ P W T : ℝ, 0 ≤ P → 0 ≤ W → 0 ≤ T →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P →
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal W →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      let Z := 1+y3Norm α R d+P+W+T
      let S := rhoTDomain (c3RestartFar a τ eta l0)
      let u := τ-eta
      let l := min a (u+2*l0)-u
      c3xWeightedDerivativeSize 3 α S (pullbackRhoT φ)+
        c3xHolderDerivativeSize 4 (α-1/2) S (pullbackRhoT r)+
        c3xHolderDerivativeSize 3 (α-1/2) S (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (F*Z) ∧
      MemY3 α (r (u,u+l)) (coneDatum r φ u l) ∧
      y3Norm α (r (u,u+l)) (coneDatum r φ u l) ≤ A*Z := by
  obtain ⟨F0,hF0,hfar⟩ := c3Upg_far_affine_boundedScale K M s L α eta C hK hM hs hL0 hα hη hC
  obtain ⟨A0,hA0,hrestart⟩ := c3Upg_scheduledCanonical_boundedScale K M s L α eta C hK hM hs hL0 hα hη hC
  let ell := s+1
  let q := (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ))
  let H := ((eta/4)^(-(1/2:ℝ))+4*(eta/4)^(-α))/8
  obtain ⟨E0,hE0,hE⟩ := c3Upg_far_numeric_affine M ell q H C eta hM
    (by dsimp [ell]; linarith) (by dsimp [q]; positivity) (by dsimp [H]; positivity) hC hη
  let F := F0*E0
  let A := A0*(1+F)
  have hF : 0 ≤ F := mul_nonneg hF0.le hE0
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨F,A,hF,hA,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hNorm hD hv hb hTop hητ hτa hstep hl01 P W T hP hW hT hp hw hr
  dsimp only
  let Z := 1+y3Norm α R d+P+W+T
  let Q := F*Z
  have hY : 0 ≤ y3Norm α R d := y3Norm_nonneg
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hQ : 0 ≤ Q := mul_nonneg hF hZ
  have hreg := Cxt273.c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  have hOld : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧ ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 τ) := by
    have hs : centreTriangle 0 τ ⊆ centreTriangle 0 a := fun p hp' => ⟨hp'.1,hp'.2.1,hp'.2.2.trans hτa.le⟩
    exact ⟨hreg.1.mono hs,hreg.2.1.mono hs,hreg.2.2.1.mono hs⟩
  have hraw := hfar a ha has Λ R τ l0 d D Ω r φ hL hητ hτa hstep haR hdev hd hNorm hD hb
    (hTop τ ⟨hη.trans_le hητ,hτa.le⟩) hOld P W T hP hW hT hp hw hr
  have hbound := hE (y3Norm α R d) P W T hY hP hW hT
  have hFar : c3xWeightedDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal Q := by
    apply hraw.trans
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ F0*(E0*Z) := mul_le_mul_of_nonneg_left hbound hF0.le
      _ = Q := by dsimp [Q,F]; ring
  have hpFar : c3xWeightedDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) ≤ ENNReal.ofReal Q :=
    (le_self_add.trans le_self_add).trans hFar
  have hrFar : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q :=
    (le_add_self.trans le_self_add).trans hFar
  have hcan := hrestart a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hNorm hD hv hb hTop
    hητ hτa hstep hl01 P T Q hP hT hQ hp hr hpFar hrFar
  refine ⟨hFar,hcan.1,hcan.2.trans ?_⟩
  have hs : 1+P+T ≤ Z := by dsimp [Z]; linarith
  calc A0*(1+P+T+Q) ≤ A0*(Z+F*Z) := mul_le_mul_of_nonneg_left (by dsimp [Q]; linarith) hA0
    _ = A*Z := by dsimp [A]; ring

end CriticalCollapse.Upg277
