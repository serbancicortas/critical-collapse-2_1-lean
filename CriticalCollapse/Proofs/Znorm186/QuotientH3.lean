module

public import CriticalCollapse.Proofs.Znorm186.QuotientBounds
public import CriticalCollapse.Proofs.Znorm186.AverageSecond

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2.Unique Loc4 Loc4b CentreExt DoubleNull
open Abel GtCt14 Flat
open scoped ENNReal

/-- Graph node C3X-H3: the actual second reciprocal
factor has norm `10⁵ L₂⁵(1+Z₂(X))` on the amended admissible ball.
All value and average bounds are derived from the ball. -/
theorem c3xH3_quotientSecond_zNorm {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    ∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i
      (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹))) ≤
      ENNReal.ofReal (10^5*bigL2 Λ (kappa2 t₀ δ F)^5*(1+(zTwo α (deltaJ t₀ δ) X).toReal)) := by
  let κ := kappa2 t₀ δ F
  let M := bigM2 Λ κ
  let L := bigL2 Λ κ
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let Q := fun p => (R p)⁻¹
  let Z := (zTwo α D X).toReal
  have hκ2 : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have h0 := fC2Norm_nonneg t₀ δ F
    have hsq : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [M,bigM2]
    linarith
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδB : δ ≤ min 1 (Real.sqrt (2*M))⁻¹ :=
    le_min hδ1 (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hb := Loc4Ball156.loc4Ball hΛ hF hM hδB hX
  obtain ⟨hL1,hrn,_hwn,_hφn⟩ := hb.2.2.2.2.2.2.2
  have hL : 1 ≤ L := hL1
  have hL0 : 0 ≤ L := by linarith
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hr : ContDiffOn ℝ 3 X.1 D := hX.1.1
  have hR : ContDiffOn ℝ 2 R D := (loc4Prod_R t₀ hδ0 2 hr).1
  have hRp : ∀ p ∈ D, R p ≠ 0 := by
    intro p hp
    have hh := (hb.2.2.2.1 p hp).2.2.1
    dsimp [R]
    linarith
  have hQ0 : ∀ p ∈ D, |Q p| ≤ 2 := fun p hp => (hb.2.2.2.1 p hp).2.2.2
  have hr2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j X.1) p| ≤ L :=
    fun i j p hp => (hrn p hp).2.2.1 i j
  have hr3 : ∀ i j k : Bool, ∀ p ∈ D, |pd D i (pd D j (pd D k X.1)) p| ≤ L :=
    fun i j k p hp => (hrn p hp).2.2.2 i j k
  have hR1 := ctxL1_avgRadius_first hδ0 (hr.of_le (by norm_num)) hr2
  have hR2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j R) p| ≤ L := by
    intro i j p hp
    rw [avgRadius_second_formula hδ0 hr i j hp]
    exact abs_avgI_le (rhoStar_deltaJ t₀ δ) _ (hr3 i j true) hp
  have hQ1 := reciprocal_first_abs hu hR hRp hL0 hQ0 hR1
  have hQ : ContDiffOn ℝ 2 Q D := hR.inv hRp
  have nQ : zNorm α D Q ≤ ENNReal.ofReal (14*L) := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (hQ.of_le (by norm_num)) hQ0
      (fun p hp => ⟨hQ1 true p hp,hQ1 false p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nR (i : Bool) : zNorm α D (pd D i R) ≤ ENNReal.ofReal (4*L) := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (GC3.pd_contDiffOn hu hR i) (hR1 i)
      (fun p hp => ⟨hR2 true i p hp,hR2 false i p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hrZ : zTop 3 α D X.1 ≤ ENNReal.ofReal Z := by
    rw [ENNReal.ofReal_toReal hZ]
    exact le_self_add.trans le_self_add
  have nR2 := avgRadius_second_zNorm hδ0 hα hL0 hZ0 hr hr3 hrZ
  exact reciprocal_second_zNorm hδ0 hL hZ0 hR hRp nQ nR nR2

/-- Graph node C3X-H3: under `Z₂≤Z₂*`, every
actual second reciprocal factor is bounded by the source ℓ₃,
which depends only on the level-two data. -/
theorem c3xH3_quotientSecond_lowerFactor {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) :
    ∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i
      (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹))) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  have hn := c3xH3_quotientSecond_zNorm hΛ hα hα1 hδ0 hF (hδ.trans (min_le_left _ _)) hX hfin
  have hκ : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hl0 := (smallL2_pos Λ (kappa2 t₀ δ F)).le
  have hstar : 0 ≤ z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) := by dsimp [z2Star]; positivity
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
  rw [ENNReal.toReal_ofReal hstar] at hreal
  intro i j
  refine (hn i j).trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp [smallL3]
  have hL0 : 0 ≤ bigL2 Λ (kappa2 t₀ δ F) := by dsimp [bigL2,bigM2]; positivity
  gcongr

end CriticalCollapse.Znorm186
