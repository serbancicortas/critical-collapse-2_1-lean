module

public import CriticalCollapse.Proofs.GtMisc.MetricDifferences

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Abel Loc4 Loc4b Loc4D3 SmallSet2 S0R
open _root_.CriticalCollapse.Inv

/--: the assertion k≥k(X,Δ_J), with exact derivative
seminorms and the value/quotient sup bounds expanded pointwise. These are
precisely the source's lower-order quantities, not higher regularity bounds. -/
structure LowerOrderBounds (Λ t₀ δ k : ℝ)
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : Prop where
  one : 1 ≤ k
  cosmological : |Λ| ≤ k
  radiusOne : fieldOrderNorm 1 (deltaJ t₀ δ) X.1 ≤ k
  radiusTwo : fieldOrderNorm 2 (deltaJ t₀ δ) X.1 ≤ k
  lapseZero : ∀ p ∈ deltaJ t₀ δ, |X.2.1 p| ≤ k
  lapseOne : fieldOrderNorm 1 (deltaJ t₀ δ) X.2.1 ≤ k
  scalarOne : fieldOrderNorm 1 (deltaJ t₀ δ) X.2.2 ≤ k
  quotientZero : ∀ p ∈ deltaJ t₀ δ, |(loc4R t₀ δ X.1 p)⁻¹| ≤ k
  quotientOne : ∀ p ∈ deltaJ t₀ δ,
    |partialU (deltaJ t₀ δ) (fun q => (loc4R t₀ δ X.1 q)⁻¹) p| ≤ k ∧
    |partialV (deltaJ t₀ δ) (fun q => (loc4R t₀ δ X.1 q)⁻¹) p| ≤ k
  exponential : ∀ p ∈ deltaJ t₀ δ, Real.exp |X.2.1 p| ≤ k

/-- Graph node GT-CT-14L: an exact-order
seminorm bound controls each frozen first coordinate derivative. -/
theorem gtCt14L_firstJet {t₀ δ k : ℝ} (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (hb : fieldOrderNorm 1 (deltaJ t₀ δ) f ≤ k) :
    ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) f p| ≤ k ∧
      |partialV (deltaJ t₀ δ) f p| ≤ k := by
  intro p hp
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hU := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hf hp (fun _ => 0)
  have hV := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hf hp (fun _ => 1)
  rw [fieldPartial_rho hu 1 hf hp] at hU
  rw [fieldPartial_t hu 1 hf hp] at hV
  simp only [Function.iterate_one] at hU hV
  exact ⟨hU.trans hb,hV.trans hb⟩

/-- Graph node GT-CT-14L: r=0 on the centre and
|r|₁≤k give |r(ρ,t)|≤ρk, for the actual landed solution class. -/
theorem gtCt14L_radiusValue {Λ t₀ δ k : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hb : LowerOrderBounds Λ t₀ δ k X)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : |X.1 p| ≤ p.1*k := by
  have hr1 : ContDiffOn ℝ 1 X.1 (deltaJ t₀ δ) := hX.1.of_le (by norm_num)
  have he := radial_primitive hδ hr1 (fun t ht => (hX.2.2.2.2.2.2.2 (0,t) ⟨ht,rfl⟩).1) hp
  have hU := fun q hq => (gtCt14L_firstJet hδ hr1 hb.radiusOne q hq).1
  rw [he,abs_mul,abs_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_left (abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hU hp) hp.1

/-- Graph node GT-CT-14L ( and L.259):
first radius-factor derivatives are bounded by |r|₂, without new hypotheses. -/
theorem gtCt14L_factorJet {Λ t₀ δ k : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hb : LowerOrderBounds Λ t₀ δ k X) :
    ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p| ≤ k ∧
      |partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p| ≤ k := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hbound : ∀ a b : ℕ, a+b=2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] X.1) p| ≤ k := by
    intro a b hab p hp
    have hreg : ContDiffOn ℝ (a+b : ℕ) X.1 D := hX.1.of_le (by
      rw [hab]; norm_num)
    obtain ⟨w,_hw,he⟩ := mixed_word hu a b hreg
    have he' := he hp
    dsimp only at he'
    rw [← he']
    have hnorm := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hreg hp w
    exact hnorm.trans (by simpa only [hab] using hb.radiusTwo)
  have hR := (loc4Prod_R t₀ hδ 2 hX.1).2 1 (by decide) k hbound
  intro p hp
  have hU := hR 1 0 rfl p hp
  have hV := hR 0 1 rfl p hp
  simpa only [Function.iterate_one,Function.iterate_zero_apply] using And.intro hU hV

/-- Graph node GT-CT-14L: all metric value
and first-jet difference bounds needed for the nonlinear source estimates,
for independent centre traces F and G. -/
theorem gtCt14L_metricDifferenceBounds {Λ t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let D := deltaJ t₀ δ
    let R := fieldOrderNorm 2 D (fun q => X.1 q-Y.1 q)
    let W := fieldOrderNorm 1 D (fun q => X.2.1 q-Y.2.1 q)
    ∀ p ∈ D,
      |X.1 p-Y.1 p| ≤ δ*R ∧ |X.1 p-Y.1 p| ≤ R ∧
      |X.2.1 p-Y.2.1 p| ≤ δ*W ∧ |X.2.1 p-Y.2.1 p| ≤ W ∧
      |partialU D X.1 p-partialU D Y.1 p| ≤ R ∧
      |partialV D X.1 p-partialV D Y.1 p| ≤ R := by
  dsimp only
  let D := deltaJ t₀ δ
  let R := fieldOrderNorm 2 D (fun q => X.1 q-Y.1 q)
  let W := fieldOrderNorm 1 D (fun q => X.2.1 q-Y.2.1 q)
  have hR : 0 ≤ R := fieldOrderNorm_nonneg _ _ _
  have hW : 0 ≤ W := fieldOrderNorm_nonneg _ _ _
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hr1 : ContDiffOn ℝ 1 X.1 D := hX.1.of_le (by norm_num)
  have hs1 : ContDiffOn ℝ 1 Y.1 D := hY.1.of_le (by norm_num)
  intro p hp
  have hρ0 := hp.1
  have hρδ : p.1 ≤ δ := by linarith [hp.2.1]
  have hρ1 : p.1 ≤ 1 := hρδ.trans hδ1
  have hρsq : p.1^2 ≤ δ := (by nlinarith : p.1^2 ≤ p.1).trans hρδ
  have hval := gtCt14L_radiusDifferenceValue hδ hX hY hp
  have hfirst := gtCt14L_radiusDifferenceFirst hδ hX hY p hp
  have hω := gtCt14Uniqueness_zeroCentreDifference hδ
    (hX.2.1.of_le (by norm_num)) (hY.2.1.of_le (by norm_num))
    (fun t ht => (hX.2.2.2.2.2.2.2 (0,t) ⟨ht,rfl⟩).2.2.1.trans
      (hY.2.2.2.2.2.2.2 (0,t) ⟨ht,rfl⟩).2.2.1.symm) hp
  have hvalδ : |X.1 p-Y.1 p| ≤ δ*R := hval.trans (mul_le_mul_of_nonneg_right hρsq hR)
  have hωδ : |X.2.1 p-Y.2.1 p| ≤ δ*W := hω.trans (mul_le_mul_of_nonneg_right hρδ hW)
  have hUeq := partialU_sub hu (hr1.differentiableOn one_ne_zero)
    (hs1.differentiableOn one_ne_zero) hp
  have hVeq := partialV_sub hu (hr1.differentiableOn one_ne_zero)
    (hs1.differentiableOn one_ne_zero) hp
  change partialU D (fun q => X.1 q-Y.1 q) p=partialU D X.1 p-partialU D Y.1 p at hUeq
  change partialV D (fun q => X.1 q-Y.1 q) p=partialV D X.1 p-partialV D Y.1 p at hVeq
  rw [hUeq,hVeq] at hfirst
  exact ⟨hvalδ,hvalδ.trans (mul_le_of_le_one_left hR hδ1),
    hωδ,hωδ.trans (mul_le_of_le_one_left hW hδ1),
    hfirst.1.trans (mul_le_of_le_one_left hR hρ1),
    hfirst.2.trans (mul_le_of_le_one_left hR hρ1)⟩

end CriticalCollapse.GtMisc
