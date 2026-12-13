module

public import CriticalCollapse.Proofs.Gt18U.SourceEnergy
public import CriticalCollapse.Proofs.Gt18U.Geometry
public import CriticalCollapse.Proofs.Gt18U.Flux

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set MeasureTheory DoubleNull Gt18p Gt18Fix.Analysis

/-- GENERAL-THEORY L.1250: explicit source L² coefficient after geometry closure. -/
noncomputable def sourceL2Constant (K c m : ℝ) : ℝ :=
  preSourceConstant K c m * (1 + 4 * geometryConstant K c m ^ 2)

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1250):
source L² estimate with its explicit coefficient and uniform geometry width. -/
theorem source_L2_explicit {Λ d k c m : ℝ}
    (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    (hdw : d ≤ geometryWidth k c m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a ≤
        sourceL2Constant k c m * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a := by
  let H := BC.comparison
  let K := geometryConstant k c m
  let Q := preSourceConstant k c m
  have hK : 0 ≤ K := by
    dsimp [K, geometryConstant]
    have hi := lapseEnergyConstant_nonneg (K := k) (m := m) hc
    positivity
  have hQ : 0 ≤ Q := by
    dsimp [Q, preSourceConstant, forcingConstant]
    have hi := lapseEnergyConstant_nonneg (K := k) (m := m) hc
    positivity
  intro a ha had ha1 s hs
  let D := CentreExt.centreTriangle 0 d
  let B := scalarBulk D r₁ (delta φ₁ φ₂) s a
  let X := radiusDerivativeMax D r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a
  have hcomp := gt18p_components_le_geometry hd H ⟨ha.le, had⟩ hs
  have hg := geometry_explicit ha ha1 hk hc hm (had.trans hdw) (BC.restrict ha had) s hs
  rw [geometryMax_restrict ha had H, scalarBulk_restrict ha had hs H] at hg
  have hXB : X ≤ 2 * K * Real.sqrt B := hcomp.2.trans (by nlinarith only [hg])
  have hB : 0 ≤ B := by
    rw [show B = scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a from
      (scalarBulk_restrict ha had hs H).symm]
    exact scalarBulk_nonneg (H.restrict ha had) hs
  have hX : 0 ≤ X := by
    have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
      (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
    have hω := (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
      (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne')).continuousOn
    exact add_nonneg (componentMax_bounds ⟨ha.le, had⟩ hs
      (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn).1
      (componentMax_bounds ⟨ha.le, had⟩ hs hω).1
  have hsq := mul_self_le_mul_self hX hXB
  have he : (2 * K * Real.sqrt B) ^ 2 = 4 * K ^ 2 * B := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB]; ring
  have hX2 : X ^ 2 ≤ 4 * K ^ 2 * B := by
    have hh : X ^ 2 ≤ (2 * K * Real.sqrt B) ^ 2 := by simpa only [pow_two] using hsq
    rwa [he] at hh
  have hi := source_L2_preGeometry_explicit hd hk hc hm BC a ha had ha1 s hs
  change _ ≤ Q * (1 + 4 * K ^ 2) * B
  exact hi.trans (by change Q * (B + X ^ 2) ≤ _; nlinarith only [mul_le_mul_of_nonneg_left hX2 hQ])

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1253): explicit geometry width for the zero-bulk consequences. -/
theorem geometry_zero_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m) (hdw : d ≤ geometryWidth k c m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a, 0 < a → a ≤ d →
      scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) a a = 0 →
      EqOn (delta r₁ r₂) (fun _ => 0) (CentreExt.centreTriangle 0 a) ∧
      EqOn (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)))
        (fun _ => 0) (CentreExt.centreTriangle 0 a) := by
  let H := BC.comparison
  let N := c⁻¹
  have hN : 0 ≤ N := inv_nonneg.mpr hc.le
  have hNb := normalized_radius_explicit hd hc BC
  have hgeom := fun (a : ℝ) (ha : 0 < a) (had : a ≤ d) => geometry_explicit ha (had.trans hd1) hk hc hm
    (had.trans hdw) (BC.restrict ha had)
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hrdc := (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hωc := (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  intro a ha had hB
  have haD : a ∈ Icc 0 d := ⟨ha.le, had⟩
  have hs : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  let M := radiusDerivativeMax D r₁ r₂ a a
  let W := logLapseMax Ω₁ Ω₂ a a
  let Y := geometryMax D Ω₁ Ω₂ r₁ r₂ a a
  have hM : 0 ≤ M := (componentMax_bounds haD hs hrdc).1
  have hW : 0 ≤ W := (componentMax_bounds haD hs hωc).1
  have hg := hgeom a ha had a hs
  rw [geometryMax_restrict ha had H, scalarBulk_restrict ha had hs H, hB, Real.sqrt_zero, mul_zero] at hg
  have hcomp := (gt18p_components_le_geometry hd H haD hs).2
  have hM0 : M = 0 := by change M + W ≤ 2 * Y at hcomp; change Y ≤ 0 at hg; linarith only [hM, hW, hcomp, hg]
  have hW0 : W = 0 := by
    have hh := (gt18p_components_le_geometry hd H haD hs).2
    change M + W ≤ 2 * Y at hh
    change Y ≤ 0 at hg
    linarith only [hM, hW, hh, hg]
  constructor
  · intro p hp
    have hpP : p ∈ pastTriangle a a := ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, hp.2.2⟩
    by_cases he : p.1 = p.2
    · have ep : p = (p.1, p.1) := by ext <;> simp [he]
      rw [ep]
      simp [delta, H.regular_left.radiusZero p.1 ⟨hp.1, le_rfl, (hp.2.1.trans hp.2.2).trans had⟩,
        H.regular_right.radiusZero p.1 ⟨hp.1, le_rfl, (hp.2.1.trans hp.2.2).trans had⟩]
    · have hpD : p ∈ D := ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
      have hrp := H.radius_left_positive p hpD (lt_of_le_of_ne hp.2.1 he)
      have hh := (div_le_iff₀ hrp).1 (hNb a haD a hs p hpP)
      change |delta r₁ r₂ p| ≤ N * M * r₁ p at hh
      rw [hM0, mul_zero, zero_mul] at hh
      exact abs_eq_zero.1 (hh.antisymm (abs_nonneg _))
  · intro p hp
    have hpP : p ∈ pastTriangle a a := ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, hp.2.2⟩
    have hh := (componentMax_bounds haD hs hωc).2 p hpP
    change |delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p| ≤ W at hh
    rw [hW0] at hh
    exact abs_eq_zero.1 (hh.antisymm (abs_nonneg _))

end CriticalCollapse.Gt18U
