module

public import CriticalCollapse.Proofs.Znorm186.ScalarRowH2
public import CriticalCollapse.Proofs.Znorm186.RadiusH2
public import CriticalCollapse.Proofs.ReadyD179.Invariance

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b GtCt14 Flat
open scoped ENNReal

/-- Graph node C3X-H2: the three exact row
constants sum to the displayed `400ℓ₂⁵+1100ℓ₂⁴Z₂`. -/
theorem c3xH2_rows_arithmetic {L l Z : ℝ} (hL : 0 ≤ L) (hLl : L ≤ l)
    (hl : 2 ≤ l) (hZ : 0 ≤ Z) :
    (72*L^3+90*l^4*(l+3*Z))+(72*L^3+54*l^2*(l+3*Z))+
      4*(72*L^3+54*l^2*(l+3*Z)) ≤ 400*l^5+1100*l^4*Z := by
  have hl0 : 0 ≤ l := by linarith
  have hL3 : L^3 ≤ l^3 := pow_le_pow_left₀ hL hLl 3
  have hl24 : l^2 ≤ l^4 := by nlinarith [mul_nonneg (sq_nonneg l) (show 0 ≤ l^2-1 by nlinarith)]
  have hl35 : 4*l^3 ≤ l^5 := by nlinarith [mul_nonneg (pow_nonneg hl0 3) (show 0 ≤ l^2-4 by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right hl24 hZ,pow_nonneg hl0 5,
    mul_nonneg (pow_nonneg hl0 4) hZ]

/-- Graph node C3X-H2: the complete one-step
Z₂ estimate in the amended concrete-kappa2 setting. All three rows
are proved, including the source-defined N/R/Q terms. -/
theorem c3xH2_oneStep {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (cA α*etaJ t₀ δ α 2 F+δ^(1-(α-1/2))*
        (400*smallL2 Λ (kappa2 t₀ δ F)^5+1100*smallL2 Λ (kappa2 t₀ δ F)^4*
          (zTwo α (deltaJ t₀ δ) X).toReal)) := by
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let l := smallL2 Λ (kappa2 t₀ δ F)
  let Z := (zTwo α (deltaJ t₀ δ) X).toReal
  let d := δ^(1-(α-1/2))
  have hκ1 : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hfacts := l_facts (Λ := Λ) hκ1
  have hLl : L ≤ l := hfacts.2.2.2.2.2.1
  have hl : 2 ≤ l := by have := hfacts.2.2.2.2.2.2; dsimp [l]; linarith
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hr := c3xH2_radius hΛ hα hα1 hδ0 hF hδ hX hZ
  have hw := c3xH2_lapse hΛ hα hα1 hδ0 hF hδ hX hZ
  have hφ := c3xH2_scalar hΛ hα hα1 hδ0 hF hFH hδ hX hZ
  change zTop 3 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).1+
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.1+
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.2 ≤ _
  refine (add_le_add (add_le_add hr hw) hφ).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change d*(72*L^3+90*l^4*(l+3*Z))+d*(72*L^3+54*l^2*(l+3*Z))+
    (cA α*etaJ t₀ δ α 2 F+d*(4*(72*L^3+54*l^2*(l+3*Z)))) ≤
    cA α*etaJ t₀ δ α 2 F+d*(400*l^5+1100*l^4*Z)
  have hsum := mul_le_mul_of_nonneg_left (c3xH2_rows_arithmetic hL0 hLl hl hZ0) hd
  nlinarith

/-- Graph node C3X-H2 (320): the actual sublevel set
`Z₂≤Z₂*` is Phi-invariant in the amended concrete-kappa2 setting. -/
theorem c3xH2_phiInvariant {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZx : zTwo α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) :
    zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) := by
  have hZ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZx
  have hs := c3xH2_oneStep hΛ hα hα1 hδ0 hF hFH hδ hX hZ
  have hκ : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hl0 := (smallL2_pos Λ (kappa2 t₀ δ F)).le
  have hstar0 : 0 ≤ z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) := by dsimp [z2Star]; positivity
  have hstep0 : 0 ≤ cA α*etaJ t₀ δ α 2 F+δ^(1-(α-1/2))*
      (400*smallL2 Λ (kappa2 t₀ δ F)^5+1100*smallL2 Λ (kappa2 t₀ δ F)^4*(zTwo α (deltaJ t₀ δ) X).toReal) := by positivity
  have hsreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal hstep0] at hsreal
  have hxreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZx
  rw [ENNReal.toReal_ofReal hstar0] at hxreal
  have hp := c3xH2_invariance_arith hα1 hκ hη hδ0 hδ ENNReal.toReal_nonneg hxreal hsreal
  have hfinp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  calc zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) =
      ENNReal.ofReal (zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X)).toReal := (ENNReal.ofReal_toReal hfinp).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hp

end CriticalCollapse.Znorm186
