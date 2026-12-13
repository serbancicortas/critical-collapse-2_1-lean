module

public import CriticalCollapse.Proofs.Near256.TriangleOne
public import CriticalCollapse.Proofs.Near256.InitialOne
public import CriticalCollapse.Proofs.Near256.Thresholds

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 BdBondi ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, actual
uniform level-one base on all initial triangles τ≤3ε. -/
theorem ctxPers_oneBase (K M a L α ε : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1)
    (hw : 2*K*(3*ε) ≤ deltaM1 α (kappaWitness K |geometryBound K a L| L)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal b := by
  obtain ⟨C,hC,htri⟩ := ctxNear_triangle_one K a L α hK ha.le hα
  let H := 2*M+a*K+K
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let b := C*(1+H)
  have hb : 0 ≤ b := mul_nonneg hC.le (by linarith only [hH])
  refine ⟨b,hb,?_⟩
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd τ hτ hτw
  have hsub := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hwt : 2*K*τ ≤ deltaM1 α (kappaWitness K |geometryBound K a L| L) :=
    (mul_le_mul_of_nonneg_left hτw (mul_nonneg (by norm_num) hK0)).trans hw
  have hd1 : deltaM1 α (kappaWitness K |geometryBound K a L| L) ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := by
    nlinarith only [hwt.trans hd1,mul_nonneg (sub_nonneg.mpr hK) hτ.1.le]
  obtain ⟨hY,hR⟩ := ctxNear_initial_one_bound hdev hbnd hd hNorm hM haR hα.2.le hτ.1 hτ1 hτ.2.le hsub
  have hsub' : centreTriangle 0 (0+τ) ⊆ lowerRegion a D := by simpa only [zero_add] using hsub
  have hh := htri Λ R 0 τ H d D Ω r φ hΛ hL hdev hbnd hτ.1 hτ1 hH hsub' hwt hY
    (by simpa only [zero_add,hR] using (show (0:ℝ≥0∞) ≤ ENNReal.ofReal H from bot_le))
  have he : ENNReal.ofReal C*(1+ENNReal.ofReal H) = ENNReal.ofReal b := by
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_add zero_le_one hH,ENNReal.ofReal_one]
  simpa only [zero_add,he,modelTopOne,truncatedTopOne] using hh

/-- Graph node GT-CT-PERS-L: one fixed
positive width simultaneously supplies NEAR's MT1 threshold and the
initial-triangle base threshold, before all developments. -/
theorem ctxPers_one_width {K a c δ : ℝ} (hK : 0 < K) (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ a/3 ∧ 3*ε ≤ c*δ ∧ 2*K*(3*ε) ≤ δ := by
  let ε := min (a/6) (min (c*δ/3) (δ/(6*K)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h1 : ε ≤ a/6 := min_le_left _ _
  have h2 : ε ≤ c*δ/3 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε ≤ δ/(6*K) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,by linarith only [h1,ha],by linarith only [h2],?_⟩
  have hh := (le_div_iff₀ (show 0 < 6*K by positivity)).mp h3
  nlinarith only [hh]

end CriticalCollapse.Near256
