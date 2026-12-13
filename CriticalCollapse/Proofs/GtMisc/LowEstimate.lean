module

public import CriticalCollapse.Proofs.SmallSet2.CtxRepr
public import CriticalCollapse.Proofs.SmallSet2.OperatorComparison

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Abel Loc4 Loc4b Loc4D3 SmallSet2 SideS2
open _root_.CriticalCollapse.Inv

/--: the exact-order low difference seminorm, using
landed within-triangle coordinate derivatives. The scalar value is excluded. -/
noncomputable def lambdaLow (D : Set (ℝ × ℝ))
    (r ω φ : ℝ × ℝ → ℝ) : ℝ :=
  fieldOrderNorm 2 D r + fieldOrderNorm 1 D ω + fieldOrderNorm 1 D φ

/-- Graph node GT-CT-14L: the low seminorm is nonnegative. -/
theorem gtCt14L_nonneg (D : Set (ℝ × ℝ)) (r ω φ : ℝ × ℝ → ℝ) :
    0 ≤ lambdaLow D r ω φ := by
  exact add_nonneg (add_nonneg (fieldOrderNorm_nonneg _ _ _)
    (fieldOrderNorm_nonneg _ _ _)) (fieldOrderNorm_nonneg _ _ _)

/-- Graph node GT-CT-14L, numerical absorption
intermediate: the three operator inequalities imply both displayed conclusions.
These inequalities are proof steps, not additional hypotheses of the node. -/
theorem gtCt14L_absorb {k δ R W P E : ℝ}
    (hk : 1 ≤ k) (hδ : 0 ≤ δ) (hsmall : 40 * k^4 * δ ≤ 1)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hr : R ≤ 14*k^4*δ*(R+W+P))
    (hw : W ≤ 3*k^2*δ*(R+W+P))
    (hp : P ≤ E+(8/3)*k^4*δ*(R+W+P)) :
    R+W+P ≤ 2*E ∧ R ≤ 28*k^4*δ*E := by
  have hk0 : 0 ≤ k := by linarith
  have hk2 : k^2 ≤ k^4 := by
    have h1 : 1 ≤ k^2 := by nlinarith
    nlinarith [sq_nonneg (k^2-1)]
  have hL : 0 ≤ R+W+P := by positivity
  have hw' : W ≤ 3*k^4*δ*(R+W+P) := by
    exact hw.trans (by gcongr)
  have hsum : R+W+P ≤ E+20*k^4*δ*(R+W+P) := by
    have hz : 0 ≤ k^4*δ*(R+W+P) := by positivity
    nlinarith only [hr,hw',hp,hz]
  have hhalf : 20*k^4*δ*(R+W+P) ≤ (R+W+P)/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hL]
  have hmain : R+W+P ≤ 2*E := by linarith
  refine ⟨hmain, hr.trans ?_⟩
  calc 14*k^4*δ*(R+W+P) ≤ 14*k^4*δ*(2*E) := by gcongr
    _ = 28*k^4*δ*E := by ring

/-- Graph node GT-CT-14L, D1 intermediate:
value and first-derivative source bounds imply the exact second-order bound. -/
theorem gtCt14L_radiusOperator {t₀ δ M₀ M₁ : ℝ} (hδ : 0 < δ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ))
    (hb₀ : ∀ p ∈ sideTriangle t₀ δ, |H p| ≤ M₀)
    (hb₁ : ∀ p ∈ sideTriangle t₀ δ,
      |partialU (sideTriangle t₀ δ) H p| ≤ M₁ ∧
      |partialV (sideTriangle t₀ δ) H p| ≤ M₁) :
    fieldOrderNorm 2 (sideTriangle t₀ δ) (sideD H) ≤ M₀+δ*M₁ := by
  apply gtCt14Uniqueness_orderTwoNorm (uniqueDiffOn_sideTriangle hδ)
    (gtCtD1_kge1 t₀ hδ 0 hH).1 (by positivity)
  intro p hp
  have hh := gtCtD1_secondOrderBound t₀ hδ 0 hH hb₀ hb₁ hp
  have hb : M₀+p.1*M₁ ≤ M₀+δ*M₁ := by
    have hρ : p.1 ≤ δ := by linarith [hp.2.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ hM₁)
  exact ⟨hh.1.trans hb,hh.2.1.trans hb,hh.2.2.1.trans hb,hh.2.2.2.trans hb⟩

/-- Graph node GT-CT-14L, analytic closure
intermediate: bounds on the three nonlinear difference sources and the flat
Abel contribution give exactly the two target constants. Identification and
source estimates for arbitrary distinct classUJ traces remain separate goals. -/
theorem gtCt14L_operatorClosure {t₀ δ k E : ℝ}
    (hδ : 0 < δ) (hk : 1 ≤ k) (hsmall : 40*k^4*δ ≤ 1)
    {r ω φ Hr Hω N : ℝ × ℝ → ℝ}
    (hHr : ContDiffOn ℝ 1 Hr (sideTriangle t₀ δ))
    (hHω : ContinuousOn Hω (sideTriangle t₀ δ))
    (hN : ContinuousOn N (sideTriangle t₀ δ))
    (hr : EqOn r (sideD Hr) (sideTriangle t₀ δ))
    (hω : EqOn ω (sideD Hω) (sideTriangle t₀ δ))
    (hφ : fieldOrderNorm 1 (sideTriangle t₀ δ) φ ≤
      E+fieldOrderNorm 1 (sideTriangle t₀ δ) (sideS N))
    (hbHr : ∀ p ∈ sideTriangle t₀ δ,
      |Hr p| ≤ 4*k^3*δ*lambdaLow (sideTriangle t₀ δ) r ω φ)
    (hbHr' : ∀ p ∈ sideTriangle t₀ δ,
      |partialU (sideTriangle t₀ δ) Hr p| ≤ 10*k^4*lambdaLow (sideTriangle t₀ δ) r ω φ ∧
      |partialV (sideTriangle t₀ δ) Hr p| ≤ 10*k^4*lambdaLow (sideTriangle t₀ δ) r ω φ)
    (hbHω : ∀ p ∈ sideTriangle t₀ δ,
      |Hω p| ≤ 6*k^2*lambdaLow (sideTriangle t₀ δ) r ω φ)
    (hbN : ∀ p ∈ sideTriangle t₀ δ,
      |N p| ≤ 4*k^4*lambdaLow (sideTriangle t₀ δ) r ω φ) :
    lambdaLow (sideTriangle t₀ δ) r ω φ ≤ 2*E ∧
    fieldOrderNorm 2 (sideTriangle t₀ δ) r ≤ 28*k^4*δ*E := by
  let L := lambdaLow (sideTriangle t₀ δ) r ω φ
  have hL : 0 ≤ L := gtCt14L_nonneg _ _ _ _
  have hk0 : 0 ≤ k := by linarith
  have hk34 : k^3 ≤ k^4 := by
    calc k^3 = k^3*1 := by ring
      _ ≤ k^3*k := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = k^4 := by ring
  have hrad := gtCt14L_radiusOperator hδ (by positivity : 0 ≤ 4*k^3*δ*L)
    (by positivity : 0 ≤ 10*k^4*L) hHr hbHr hbHr'
  rw [← gtCt14Uniqueness_orderNorm_congr 2 hr] at hrad
  have hr' : fieldOrderNorm 2 (sideTriangle t₀ δ) r ≤ 14*k^4*δ*L := by
    refine hrad.trans ?_
    have hc : 4*k^3*δ*L ≤ 4*k^4*δ*L := by gcongr
    nlinarith only [hc]
  have hw := gtCt14Uniqueness_waveOrderOne hδ
    (by positivity : 0 ≤ 6*k^2*L) hHω hbHω
  rw [← gtCt14Uniqueness_orderNorm_congr 1 hω] at hw
  have hw' : fieldOrderNorm 1 (sideTriangle t₀ δ) ω ≤ 3*k^2*δ*L := by
    nlinarith only [hw]
  have hp := gtCt14Uniqueness_epdOrderOne hδ
    (by positivity : 0 ≤ 4*k^4*L) hN hbN
  have hp' : fieldOrderNorm 1 (sideTriangle t₀ δ) φ ≤ E+(8/3)*k^4*δ*L := by
    linarith
  exact gtCt14L_absorb hk hδ.le hsmall
    (fieldOrderNorm_nonneg _ _ _) (fieldOrderNorm_nonneg _ _ _)
    (fieldOrderNorm_nonneg _ _ _) hr' hw' hp'

end CriticalCollapse.GtMisc
