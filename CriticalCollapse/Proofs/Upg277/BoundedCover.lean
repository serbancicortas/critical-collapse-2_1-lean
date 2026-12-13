module

public import CriticalCollapse.Proofs.Upg277.BoundedFarRestart
public import CriticalCollapse.Proofs.Upg277.FarCapBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), numerical cover completion
(619–622): the proved far estimate restricts to
the actual capped far cover, and the source three-piece cover turns
a numerical restart estimate into the full affine next-triangle bound.
The restart estimate is the remaining quantitative transport input;
this helper is not an unconditional C3-UPG root. -/
theorem c3Upg_step_tracked_boundedScale (K M s L α eta C G : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) (hG : 0 ≤ G) :
    ∃ A : ℝ, 1 ≤ A ∧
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
      let S := rhoTDomain (centreTriangle (τ-eta) (min a (τ+3*l0/4)))
      c3xWeightedDerivativeSize 3 α S (pullbackRhoT φ)+
        c3xHolderDerivativeSize 4 (α-1/2) S (pullbackRhoT r)+
        c3xHolderDerivativeSize 3 (α-1/2) S (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (G*Z) →
      let Q := rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4)))
      c3xWeightedDerivativeSize 3 α Q (pullbackRhoT φ)+
        c3xHolderDerivativeSize 4 (α-1/2) Q (pullbackRhoT r)+
        c3xHolderDerivativeSize 3 (α-1/2) Q (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (A*Z) := by
  obtain ⟨F,_,hF,_,hfar⟩ := c3Upg_far_and_restart_boundedScale K M s L α eta C hK hM hs hL0 hα hη hC
  let A := 6*(1+F+G)
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hF,hG]
  refine ⟨A,hA,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hNorm hD hv hb hTop hητ hτa hstep hl01
    P W T hP hW hT hp hw hr
  dsimp only
  intro hRestart
  let Z := 1+y3Norm α R d+P+W+T
  have hY : 0 ≤ y3Norm α R d := y3Norm_nonneg
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hreg := Cxt273.c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (centreTriangle 0 a) :=
    hreg.1.log (fun p hp => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (hD hp)).ne')
  have hfarD : c3RestartFar a τ eta l0 ⊆ centreTriangle 0 a := by
    intro p hp
    exact ⟨hp.1.1,by linarith only [hp.1.2,hp.2.1,hη],hp.2.2.trans (min_le_left _ _)⟩
  have hcap := c3Upg_farCap_sum_le (α := α) hη hητ hτa hstep
    (hreg.2.1.mono hfarD) (hreg.2.2.1.mono hfarD) (hω.mono hfarD)
  have hfullfar := (hfar a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hNorm hD hv hb hTop
    hητ hτa hstep hl01 P W T hP hW hT hp hw hr).1
  have hFar := hcap.trans hfullfar
  have holdD : centreTriangle 0 τ ⊆ centreTriangle 0 a := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le⟩
  have hrestartD : centreTriangle (τ-eta) (min a (τ+3*l0/4)) ⊆ centreTriangle 0 a := by
    intro p hp
    exact ⟨by linarith only [hp.1,hητ],hp.2.1,hp.2.2.trans (min_le_left _ _)⟩
  have hcapD : c3RestartFarCap a τ eta l0 ⊆ centreTriangle 0 a := fun p hp => hfarD hp.1
  have hcover := c3Upg_tracked_cover_le hα.1 hτa hη hstep hητ
    ⟨hreg.2.2.1.mono holdD,hreg.2.1.mono holdD,hω.mono holdD⟩
    ⟨hreg.2.2.1.mono hcapD,hreg.2.1.mono hcapD,hω.mono hcapD⟩
    ⟨hreg.2.2.1.mono hrestartD,hreg.2.1.mono hrestartD,hω.mono hrestartD⟩
  have hOld := add_le_add (add_le_add hp hr) hw
  rw [← ENNReal.ofReal_add hP hT,← ENNReal.ofReal_add (add_nonneg hP hT) hW] at hOld
  apply hcover.trans
  calc _ ≤ 6*(ENNReal.ofReal (P+T+W)+ENNReal.ofReal (F*Z)+ENNReal.ofReal (G*Z)) := by gcongr
       _ = ENNReal.ofReal (6*((P+T+W)+F*Z+G*Z)) := by
         rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
         rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
         norm_num
       _ ≤ ENNReal.ofReal (A*Z) := ENNReal.ofReal_le_ofReal (by
         have hs : P+T+W ≤ Z := by dsimp [Z]; linarith only [hY]
         calc _ ≤ 6*(Z+F*Z+G*Z) := by gcongr
              _ = A*Z := by dsimp [A]; ring)

end CriticalCollapse.Upg277
