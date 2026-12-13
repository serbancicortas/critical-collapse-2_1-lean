module

public import CriticalCollapse.Proofs.Znorm186.ScalarProducts
public import CriticalCollapse.Proofs.Znorm186.ScalarAbs
public import CriticalCollapse.Proofs.Znorm186.QuotientBounds
public import CriticalCollapse.Proofs.Znorm186.AverageSecond

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2.Unique Loc4 Loc4b CentreExt DoubleNull
open Abel GtCt14 Flat
open scoped ENNReal

/-- Graph nodes C3X-H2, C3X-H3: each ordered
second derivative is included in the existing exact Z maximum. -/
theorem zSemi_second_le_zTop {D : Set (ℝ × ℝ)} {α : ℝ} {f : ℝ × ℝ → ℝ}
    (i j : Bool) : zSemi α D (pd D i (pd D j f)) ≤ zTop 2 α D f := by
  have hh := zSemi_le_zTop (f := f) (α := α) (Ω := D)
    (fun b : Fin 2 => if b = 0 then j else i)
  have he : List.ofFn (fun b : Fin 2 => if b = 0 then j else i) = [j,i] := by simp [List.ofFn_succ]
  rw [he] at hh
  cases i <;> cases j <;> exact hh

/-- Graph node C3X-H2: the actual scalar source
has `‖N_t‖_Z ≤ 6ℓ₂²(ℓ₂+3Z₂)` and `|∂N| ≤24L₂³`.
The R and Q derivative bounds are proved from the ball, not hypothesized. -/
theorem c3xH2_scalarFactors {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (SmallSet2.scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (6*smallL2 Λ (kappa2 t₀ δ F)^2*
        (smallL2 Λ (kappa2 t₀ δ F)+3*(zTwo α (deltaJ t₀ δ) X).toReal)) ∧
    (∀ j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j (SmallSet2.scalarSource t₀ δ X) p| ≤
        24*bigL2 Λ (kappa2 t₀ δ F)^3) := by
  let κ := kappa2 t₀ δ F
  let M := bigM2 Λ κ
  let L := bigL2 Λ κ
  let l := smallL2 Λ κ
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let Q := fun p => (R p)⁻¹
  let Z := (zTwo α D X).toReal
  have hκ1 : 1 ≤ κ := le_max_left _ _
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
  obtain ⟨hL1,hrn,_hwn,hφn⟩ := hb.2.2.2.2.2.2.2
  have hL : 1 ≤ L := hL1
  have hL0 : 0 ≤ L := by linarith
  have hl : 1 ≤ l := by have := (l_facts (Λ := Λ) hκ1).2.2.2.2.2.2; dsimp [l]; linarith
  have hl0 : 0 ≤ l := by linarith
  have hLle : 4*L ≤ l := by change 4*L ≤ 100*L^2; nlinarith
  have hLle' : L ≤ l := by linarith
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hr : ContDiffOn ℝ 3 X.1 D := hX.1.1
  have hφ : ContDiffOn ℝ 2 X.2.2 D := hX.1.2.2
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
  have hφ1 : ∀ i : Bool, ∀ p ∈ D, |pd D i X.2.2 p| ≤ L := fun i p hp => (hφn p hp).2.1 i
  have hφ2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j X.2.2) p| ≤ L := fun i j p hp => (hφn p hp).2.2 i j
  have hQ1 := reciprocal_first_abs hu hR hRp hL0 hQ0 hR1
  have hQ2 := reciprocal_second_abs hu hR hRp hL hQ0 hR1 hR2
  have hQ : ContDiffOn ℝ 2 Q D := hR.inv hRp
  have nQ : zNorm α D Q ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (hQ.of_le (by norm_num)) hQ0
      (fun p hp => ⟨hQ1 true p hp,hQ1 false p hp⟩)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 2+3*(4*L) ≤ 100*L^2
    nlinarith
  have nQj (j : Bool) : zNorm α D (pd D j Q) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (GC3.pd_contDiffOn hu hQ j) (hQ1 j)
      (fun p hp => ⟨hQ2 true j p hp,hQ2 false j p hp⟩)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 4*L+3*(24*L^2) ≤ 100*L^2
    nlinarith
  have nR (i : Bool) : zNorm α D (pd D i R) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (GC3.pd_contDiffOn hu hR i) (hR1 i)
      (fun p hp => ⟨hR2 true i p hp,hR2 false i p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nφ (i : Bool) : zNorm α D (pd D i X.2.2) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (GC3.pd_contDiffOn hu hφ i) (hφ1 i)
      (fun p hp => ⟨hφ2 true i p hp,hφ2 false i p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hrZ : zTop 3 α D X.1 ≤ ENNReal.ofReal Z := by
    rw [ENNReal.ofReal_toReal hZ]
    exact le_self_add.trans le_self_add
  have hφZ : zTop 2 α D X.2.2 ≤ ENNReal.ofReal Z := by
    rw [ENNReal.ofReal_toReal hZ]
    exact le_add_self
  have nR2 := avgRadius_second_zNorm hδ0 hα hL0 hZ0 hr hr3 hrZ
  have nR2' (j i : Bool) : zNorm α D (pd D j (pd D i R)) ≤ ENNReal.ofReal (l+3*Z) :=
    (nR2 j i).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have nφ2 (j i : Bool) : zNorm α D (pd D j (pd D i X.2.2)) ≤ ENNReal.ofReal (l+3*Z) := by
    have hs := (zSemi_second_le_zTop j i).trans hφZ
    refine (add_le_add (supNorm_le_ofReal (hφ2 j i)) hs).trans ?_
    rw [← ENNReal.ofReal_add hL0 hZ0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnorm := scalarSource_partial_zNorm_of_factors hδ0 hR hφ hRp hl0
    (by positivity : 0 ≤ l+3*Z) false nQ (nQj false) nR nφ (nR2' false) (nφ2 false)
  refine ⟨hnorm.trans (ENNReal.ofReal_le_ofReal ?_), scalarSource_first_abs hδ0 hL hR hφ hRp hQ0 hQ1 hR1 hR2 hφ1 hφ2⟩
  change 2*l^3+4*l^2*(l+3*Z) ≤ 6*l^2*(l+3*Z)
  nlinarith [mul_nonneg (sq_nonneg l) hZ0]

end CriticalCollapse.Znorm186
