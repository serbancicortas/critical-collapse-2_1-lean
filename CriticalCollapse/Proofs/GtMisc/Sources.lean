module

public import CriticalCollapse.Proofs.GtMisc.LowerBounds
public import CriticalCollapse.Proofs.GtMisc.SourceAlgebra

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Abel Loc4 Loc4b Loc4D3 SmallSet2 S0R
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-14L ( and L.261): the actual
radius source of a classUJ solution is C¹ within the source triangle. -/
theorem gtCt14L_radiusSource_regular {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 1 (radiusSource Λ X) (deltaJ t₀ δ) :=
  (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp).mul
    (hX.1.of_le (by norm_num))

/-- Graph node GT-CT-14L: all four nonlinear
source estimates are derived for two arbitrary members of the landed class,
with independent centre traces and precisely the source lower-order bounds. -/
theorem gtCt14L_sourceBounds {Λ t₀ δ k : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderBounds Λ t₀ δ k X) (hbY : LowerOrderBounds Λ t₀ δ k Y) :
    let D := deltaJ t₀ δ
    let r := fun p => X.1 p-Y.1 p
    let ω := fun p => X.2.1 p-Y.2.1 p
    let φ := fun p => X.2.2 p-Y.2.2 p
    let L := lambdaLow D r ω φ
    ∀ p ∈ D,
      |scalarSource t₀ δ X p-scalarSource t₀ δ Y p| ≤ 4*k^4*L ∧
      |lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p| ≤ 6*k^2*L ∧
      |radiusSource Λ X p-radiusSource Λ Y p| ≤ 4*k^3*δ*L ∧
      |partialU D (fun q => radiusSource Λ X q-radiusSource Λ Y q) p| ≤ 10*k^4*L ∧
      |partialV D (fun q => radiusSource Λ X q-radiusSource Λ Y q) p| ≤ 10*k^4*L := by
  dsimp only
  let D := deltaJ t₀ δ
  let R := fieldOrderNorm 2 D (fun p => X.1 p-Y.1 p)
  let W := fieldOrderNorm 1 D (fun p => X.2.1 p-Y.2.1 p)
  let P := fieldOrderNorm 1 D (fun p => X.2.2 p-Y.2.2 p)
  have hR : 0 ≤ R := fieldOrderNorm_nonneg _ _ _
  have hW : 0 ≤ W := fieldOrderNorm_nonneg _ _ _
  have hP : 0 ≤ P := fieldOrderNorm_nonneg _ _ _
  have hk0 : 0 ≤ k := by linarith [hbX.one]
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hrX : ContDiffOn ℝ 1 X.1 D := hX.1.of_le (by norm_num)
  have hrY : ContDiffOn ℝ 1 Y.1 D := hY.1.of_le (by norm_num)
  have hwX : ContDiffOn ℝ 1 X.2.1 D := hX.2.1.of_le (by norm_num)
  have hwY : ContDiffOn ℝ 1 Y.2.1 D := hY.2.1.of_le (by norm_num)
  have hpX : ContDiffOn ℝ 1 X.2.2 D := hX.2.2.1.of_le (by norm_num)
  have hpY : ContDiffOn ℝ 1 Y.2.2 D := hY.2.2.1.of_le (by norm_num)
  have hHX := gtCt14L_radiusSource_regular hX
  have hHY := gtCt14L_radiusSource_regular hY
  intro p hp
  have hρ : p.1 ≤ 1 := by linarith [hp.2.1]
  obtain ⟨hrrδ,hrr,hwwδ,hww,hrU,hrV⟩ := gtCt14L_metricDifferenceBounds hδ hδ1 hX hY p hp
  have hrXp : |X.1 p| ≤ k := (gtCt14L_radiusValue hδ hX hbX hp).trans
    (mul_le_of_le_one_left hk0 hρ)
  have hrYp : |Y.1 p| ≤ k := (gtCt14L_radiusValue hδ hY hbY hp).trans
    (mul_le_of_le_one_left hk0 hρ)
  have hrXj := gtCt14L_firstJet hδ hrX hbX.radiusOne p hp
  have hrYj := gtCt14L_firstJet hδ hrY hbY.radiusOne p hp
  have hwXj := gtCt14L_firstJet hδ hwX hbX.lapseOne p hp
  have hwYj := gtCt14L_firstJet hδ hwY hbY.lapseOne p hp
  have hpXj := gtCt14L_firstJet hδ hpX hbX.scalarOne p hp
  have hpYj := gtCt14L_firstJet hδ hpY hbY.scalarOne p hp
  have hwDiff := gtCt14Uniqueness_firstDifference hδ hwX hwY hp
  have hpDiff := gtCt14Uniqueness_firstDifference hδ hpX hpY hp
  have hRX := gtCt14L_factorJet hδ hX hbX p hp
  have hRY := gtCt14L_factorJet hδ hY hbY p hp
  obtain ⟨hRval,hRU,hRV⟩ := gtCt14L_factorDifferenceBounds hδ hX hY p hp
  have hRposX := (ctxRepr_radiusFactor hδ hX).2.2 p hp
  have hRposY := (ctxRepr_radiusFactor hδ hY).2.2 p hp
  have hQX : (loc4R t₀ δ X.1 p)⁻¹ ≤ k := by
    simpa only [abs_of_pos (inv_pos.mpr hRposX)] using hbX.quotientZero p hp
  have hQY : (loc4R t₀ δ Y.1 p)⁻¹ ≤ k := by
    simpa only [abs_of_pos (inv_pos.mpr hRposY)] using hbY.quotientZero p hp
  have hRval' : |loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p| ≤ δ*R :=
    hRval.trans (by nlinarith)
  have hQdiff : |(loc4R t₀ δ X.1 p)⁻¹-(loc4R t₀ δ Y.1 p)⁻¹| ≤ k^2*δ*R := by
    rw [gtCt14Uniqueness_inverseDifference hRposX hRposY]
    calc _ ≤ k*k*(δ*R) := by gcongr
      _ = _ := by ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact gtCt14L_scalarAlgebra hbX.one hδ.le hδ1 hR hW hP
      (hbX.quotientZero p hp) (hbY.quotientZero p hp) hQdiff
      hRX.1 hRX.2 hRY.1 hRY.2 hpYj.1 hpYj.2 hRU hRV hpDiff.1 hpDiff.2
  · exact gtCt14L_lapseAlgebra hbX.one hδ.le hδ1 hR hW hP hbX.cosmological
      (hbX.exponential p hp) (hbY.exponential p hp) hwwδ
      hpXj.2 hpXj.1 hpYj.2 hpYj.1 hpDiff.2 hpDiff.1
  · exact gtCt14L_radiusValueAlgebra hbX.one hδ.le hR hW hP hbX.cosmological
      (hbX.exponential p hp) (hbY.exponential p hp) hrYp hrrδ hwwδ
  · rw [partialU_sub hu (hHX.differentiableOn one_ne_zero) (hHY.differentiableOn one_ne_zero) hp]
    change |dirD D (1,0) (radiusSource Λ X) p-dirD D (1,0) (radiusSource Λ Y) p| ≤ _
    rw [gtCt14Uniqueness_radiusSourceDerivative hδ hX (1,0) hp,
      gtCt14Uniqueness_radiusSourceDerivative hδ hY (1,0) hp]
    exact gtCt14L_radiusDerivativeAlgebra hbX.one hR hW hP hbX.cosmological
      (hbX.exponential p hp) (hbY.exponential p hp) hrXp hrYp hrYj.1 hwXj.1
      hrr hrU hwDiff.1 hww
  · rw [partialV_sub hu (hHX.differentiableOn one_ne_zero) (hHY.differentiableOn one_ne_zero) hp]
    change |dirD D (0,1) (radiusSource Λ X) p-dirD D (0,1) (radiusSource Λ Y) p| ≤ _
    rw [gtCt14Uniqueness_radiusSourceDerivative hδ hX (0,1) hp,
      gtCt14Uniqueness_radiusSourceDerivative hδ hY (0,1) hp]
    exact gtCt14L_radiusDerivativeAlgebra hbX.one hR hW hP hbX.cosmological
      (hbX.exponential p hp) (hbY.exponential p hp) hrXp hrYp hrYj.2 hwXj.2
      hrr hrV hwDiff.2 hww

end CriticalCollapse.GtMisc
