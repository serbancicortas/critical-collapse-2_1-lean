module

public import CriticalCollapse.Proofs.C3xH3_200.Factors

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157 CtxSmall3
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H3: the exponential, reciprocal, and averaged-radius lower factors on the actual ball. -/
theorem c3xH3_auxFactors {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) :
    zNorm α (deltaJ t₀ δ) (fun p => Real.exp (X.2.1 p)) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) ∧
    zNorm α (deltaJ t₀ δ) (fun p => (loc4R t₀ δ X.1 p)⁻¹) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) ∧
    (∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (fun p => (loc4R t₀ δ X.1 p)⁻¹)) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) ∧
    (∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹))) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) ∧
    (∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1)) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) ∧
    (∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1))) ≤
      ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) := by
  let κ := kappa2 t₀ δ F
  let L := bigL2 Λ κ
  let Z := z2Star Λ α κ (etaJ t₀ δ α 2 F)
  let l := smallL3 Λ α κ (etaJ t₀ δ α 2 F)
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let Q := fun p => (R p)⁻¹
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 ≤ κ := by linarith
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hden : 0 < 1-α := by linarith
  have hZ0 : 0 ≤ Z := by dsimp [Z,z2Star,cA,smallL2,bigL2,bigM2]; positivity
  have hκ2 : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ κ := by
    have hn := fC2Norm_nonneg t₀ δ F
    have hs : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [bigM2]; linarith
  have hd := hδ.trans (min_le_left _ _)
  have hd1 : δ ≤ 1 := hd.trans (min_le_left _ _)
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ κ))⁻¹ :=
    le_min hd1 (hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hb := Loc4Ball156.loc4Ball hΛ hF hM hdB hX
  obtain ⟨hL1,hrn,hwn,_hpn⟩ := hb.2.2.2.2.2.2.2
  have hL : 1 ≤ L := hL1
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨_,hl100,hlZ⟩ := smallL3_bounds (Λ := Λ) hκ1 hα1 hη
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hr : ContDiffOn ℝ 3 X.1 D := hX.1.1
  have hw : ContDiffOn ℝ 2 X.2.1 D := hX.1.2.1
  have hR : ContDiffOn ℝ 2 R D := (loc4Prod_R t₀ hδ0 2 hr).1
  have hRp : ∀ p ∈ D, R p ≠ 0 := by
    intro p hp
    have hh := (hb.2.2.2.1 p hp).2.2.1
    dsimp [R]; linarith
  have hQ := hR.inv hRp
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
  have hQ2 := reciprocal_second_abs hu hR hRp hL hQ0 hR1 hR2
  have lift100 {a : ℝ} (ha : a ≤ 100*L^2) : a ≤ l := ha.trans hl100
  refine ⟨?_,?_,?_,c3xH3_quotientSecond_lowerFactor hΛ hα hα1 hδ0 hF hδ hX hZ,?_,?_⟩
  · have hE : ∀ p ∈ D, |Real.exp (X.2.1 p)| ≤ 2 := fun p hp => by
      rw [abs_of_pos (Real.exp_pos _)]; exact (hb.2.2.2.2.1 p hp).le
    have hE1 : ∀ i : Bool, ∀ p ∈ D, |pd D i (fun p => Real.exp (X.2.1 p)) p| ≤ 2*L := by
      intro i p hp
      have he := partial_exp (hu p hp) (hw.differentiableOn (by norm_num) p hp)
      have heq : pd D i (fun p => Real.exp (X.2.1 p)) p = Real.exp (X.2.1 p)*pd D i X.2.1 p := by
        cases i
        · exact he.2
        · exact he.1
      rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hb.2.2.2.2.1 p hp).le ((hwn p hp).2.1 i) (abs_nonneg _) (by norm_num)
    exact (zNorm_le_of_bounds_J hδ0 hd1 hα hα1 (hw.of_le (by norm_num)).exp hE
      (fun p hp => ⟨hE1 true p hp,hE1 false p hp⟩)).trans
      (ENNReal.ofReal_le_ofReal (lift100 (by nlinarith [sq_nonneg (L-1)])))
  · exact (zNorm_le_of_bounds_J hδ0 hd1 hα hα1 (hQ.of_le (by norm_num)) hQ0
      (fun p hp => ⟨hQ1 true p hp,hQ1 false p hp⟩)).trans
      (ENNReal.ofReal_le_ofReal (lift100 (by nlinarith [sq_nonneg (L-1)])))
  · intro i
    exact (zNorm_le_of_bounds_J hδ0 hd1 hα hα1 (GC3.pd_contDiffOn hu hQ i) (hQ1 i)
      (fun p hp => ⟨hQ2 true i p hp,hQ2 false i p hp⟩)).trans
      (ENNReal.ofReal_le_ofReal (lift100 (by nlinarith [sq_nonneg (L-1)])))
  · intro i
    exact (zNorm_le_of_bounds_J hδ0 hd1 hα hα1 (GC3.pd_contDiffOn hu hR i) (hR1 i)
      (fun p hp => ⟨hR2 true i p hp,hR2 false i p hp⟩)).trans
      (ENNReal.ofReal_le_ofReal (lift100 (by nlinarith [sq_nonneg (L-1)])))
  · have hz : zTop 3 α D X.1 ≤ ENNReal.ofReal Z := (le_self_add.trans le_self_add).trans hZ
    intro i j
    exact (avgRadius_second_zNorm hδ0 hα hL0 hZ0 hr hr3 hz i j).trans (ENNReal.ofReal_le_ofReal hlZ)

end CriticalCollapse.C3xH3_200
