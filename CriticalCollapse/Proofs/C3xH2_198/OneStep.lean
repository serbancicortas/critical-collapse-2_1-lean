module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Lapse6
public import CriticalCollapse.Proofs.C3xH2_198.Lapse
public import CriticalCollapse.Proofs.C3xH2_198.Radius
public import CriticalCollapse.Proofs.C3xH2_198.Scalar

@[expose] public section
namespace CriticalCollapse.C3xH2_198
open Set ZClass ReadyD179 Loc4 Loc4b GtCt14 Flat
open scoped ENNReal
open CriticalCollapse.Znorm186 hiding c3xH2_radiusFactors c3xH2_radius c3xH2_scalarFactors
  c3xH2_scalar_regular c3xH2_scalar c3xH2_oneStep c3xH2_phiInvariant c3xH2_start
  c3xH2_exists_bounded c3xH2_solutionBound c3xH2_sourceNorm c3xH2_classes
open scoped ENNReal

/-- Graph node C3X-H2: the complete one-step
Z₂ estimate in the free kappa2/eta2 setting. All three rows
are proved, including the source-defined N/R/Q terms. -/
theorem c3xH2_oneStep {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ η : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hηle : etaJ t₀ δ α 2 F ≤ η) (hδ : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (cA α*η+δ^(1-(α-1/2))*
        (400*smallL2 Λ κ^5+1100*smallL2 Λ κ^4*
          (zTwo α (deltaJ t₀ δ) X).toReal)) := by
  let L := bigL2 Λ κ
  let l := smallL2 Λ κ
  let Z := (zTwo α (deltaJ t₀ δ) X).toReal
  let d := δ^(1-(α-1/2))
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hfacts := l_facts (Λ := Λ) hκ1
  have hLl : L ≤ l := hfacts.2.2.2.2.2.1
  have hl : 2 ≤ l := by have := hfacts.2.2.2.2.2.2; dsimp [l]; linarith
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη : 0 ≤ η := le_trans ENNReal.toReal_nonneg hηle
  have hr := c3xH2_radius hΛ hα hα1 hδ0 hF hκ1 hκ2 hδ hX hZ
  have hw := c3xH2_lapse hΛ hα hα1 hδ0 hF hκ1 hκ2 hδ hX hZ
  have hφ := c3xH2_scalar hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hX hZ
  change zTop 3 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).1+
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.1+
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.2 ≤ _
  refine (add_le_add (add_le_add hr hw) hφ).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change d*(72*L^3+90*l^4*(l+3*Z))+d*(72*L^3+54*l^2*(l+3*Z))+
    (cA α*η+d*(4*(72*L^3+54*l^2*(l+3*Z)))) ≤
    cA α*η+d*(400*l^5+1100*l^4*Z)
  have hsum := mul_le_mul_of_nonneg_left (c3xH2_rows_arithmetic hL0 hLl hl hZ0) hd
  nlinarith

/-- Graph node C3X-H2 (320): the actual sublevel set
`Z₂≤Z₂*` is Phi-invariant in the free kappa2/eta2 setting. -/
theorem c3xH2_phiInvariant {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ η : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hηle : etaJ t₀ δ α 2 F ≤ η) (hδ : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hZx : zTwo α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (z2Star Λ α κ (η))) :
    zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (z2Star Λ α κ (η)) := by
  have hZ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZx
  have hs := c3xH2_oneStep hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hX hZ
  have hη : 0 ≤ η := le_trans ENNReal.toReal_nonneg hηle
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hl0 := (smallL2_pos Λ κ).le
  have hstar0 : 0 ≤ z2Star Λ α κ (η) := by dsimp [z2Star]; positivity
  have hstep0 : 0 ≤ cA α*η+δ^(1-(α-1/2))*
      (400*smallL2 Λ κ^5+1100*smallL2 Λ κ^4*(zTwo α (deltaJ t₀ δ) X).toReal) := by positivity
  have hsreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal hstep0] at hsreal
  have hxreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZx
  rw [ENNReal.toReal_ofReal hstar0] at hxreal
  have hp := c3xH2_invariance_arith hα1 hκ1 hη hδ0 hδ ENNReal.toReal_nonneg hxreal hsreal
  have hfinp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  calc zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) =
      ENNReal.ofReal (zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X)).toReal := (ENNReal.ofReal_toReal hfinp).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hp

end CriticalCollapse.C3xH2_198
