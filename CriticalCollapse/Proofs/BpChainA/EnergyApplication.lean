module

public import CriticalCollapse.Proofs.BpChainA.Energy
public import CriticalCollapse.Proofs.BpChainA.BsAssembly
public import CriticalCollapse.Proofs.BpChainA.Bootstrap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG#bg4-energy-bound,
intrinsic strip application: the source slice is measurable because it is
an interval; the mass equation proves domination, and the missing-endpoint
indicator integral is obtained without assuming integrability. The entire
geometry predecessor, including its logarithmic and first energy clauses,
is retained as the input. -/
theorem bg4_on_strip_of_inputs {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (BP_BG_geometry_improve_A2 :     let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let theta := renormDvPhi D r φ
    let b := stripB (-Λ) u0 D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    let a0 := Ω2 (u0, 0)
    let P := backgroundRegion u0 (bgWidth (-Λ) a0 u0 v1 vGamma) (bgEpsilon (-Λ) a0) s
    ∀ q ∈ P,
      (|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
      (1 / 2 ≤ |partialU D r q| ∧ |partialU D r q| ≤ 1) ∧
      (Real.log (gamma q / gamma (q.1, 0)) ≤ 20000 * (-Λ) * |u0| * a0 * q.2 ∧
        20000 * (-Λ) * |u0| * a0 * q.2 ≤ 1 / 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D r (q.1, v)) ≤
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    let P := backgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
      (bgEpsilon (-Λ) (Ω2 (u0, 0))) s
    ∀ q ∈ P,
      |q.1| * (gamma (q.1, 0))⁻¹ * (partialU D φ q) ^ 2 ≤ -partialU D (hawkingMass Λ D Ω2 r) q ∧
      IntervalIntegrable ({t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D φ (t, q.2)) ^ 2)) volume q.1 0 ∧
      (∫ t in q.1..0, {t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D φ (t, q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2 := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let s := stripS (-Λ) u0 D Ω2 r
  let P := backgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
    (bgEpsilon (-Λ) (Ω2 (u0, 0))) s
  have ha0 := hs.2.2.2.2.2.1 (u0, 0) (show (u0, (0 : ℝ)) ∈ D from ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩)
  have hwidth := bgWidth_bounds (neg_pos.mpr hΛ) ha0 hu0 hv1 hvGamma
  have hPsub : P ⊆ D := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  have hG := bs_strip_geometry hΛ hu0 hv1 hs hreg hin hm0
  have hBS := bs_normalized_strip hΛ hu0 hv1 hs hreg hin hout hm0
  have hsmono : MonotoneOn s (Ico u0 0) := hBS.2.2.2.2.2.2.1
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hz : s u0 = 0 := by simp [s, stripS]
    rw [← hz]
    exact hsmono ⟨le_rfl, hu0⟩ hu hu.1
  have hm1 := mass_regular_solution hs
  have hmuc := (DoubleNull.contDiffOn_partialU (n := 0) hm1 hs.2.1).continuousOn
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hφuc := (DoubleNull.contDiffOn_partialU (n := 0) hφ1 hs.2.1).continuousOn
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrvc := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hgc : ContinuousOn gamma D := hs.2.2.1.continuousOn.div hrvc (fun p hp => (hreg p hp).ne')
  dsimp only
  intro q hq
  have hqp := hPsub hq
  have hpoint := bg4_pointwise_on_strip hΛ hu0 hv1 hs hreg hin hm0 hqp
    (BP_BG_geometry_improve_A2 q hq).2.2.2.1.2
  refine ⟨hpoint, ?_, ?_⟩
  all_goals
    let S : Set ℝ := {t | (t, q.2) ∈ P}
    let energy : ℝ → ℝ := fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D φ (t, q.2)) ^ 2
    let mass : ℝ → ℝ := fun t => hawkingMass Λ D Ω2 r (t, q.2)
    let dmass : ℝ → ℝ := fun t => partialU D (hawkingMass Λ D Ω2 r) (t, q.2)
    have htrace : ∀ t ∈ Ico q.1 0, (t, q.2) ∈ D :=
      fun t ht => ⟨⟨hq.1.1.trans ht.1, ht.2⟩, hqp.2⟩
    have htrace0 : ∀ t ∈ Ico q.1 0, (t, (0 : ℝ)) ∈ D :=
      fun t ht => ⟨⟨hq.1.1.trans ht.1, ht.2⟩, le_rfl, hv1.le⟩
    have hg0 : ∀ t ∈ Ico q.1 0, 0 < gamma (t, 0) := fun t ht =>
      div_pos (hs.2.2.2.2.2.1 _ (htrace0 t ht)) (hreg _ (htrace0 t ht))
    have hSord : OrdConnected S := by
      constructor
      intro x hx z hz t ht
      exact bg_region_past hsmono hs0 hz
        ⟨⟨hx.1.1.trans ht.1, ht.2.trans_lt hz.1.2⟩, hz.2.1⟩ ⟨ht.2, le_rfl⟩
    have hec : ContinuousOn energy (Ico q.1 0) :=
      (continuousOn_id.abs.mul ((hgc.comp (continuous_id.prodMk continuous_const).continuousOn htrace0).inv₀
        (fun t ht => (hg0 t ht).ne'))).mul
        ((hφuc.comp (continuous_id.prodMk continuous_const).continuousOn htrace).pow 2)
    have hmc : ContinuousOn mass (Ico q.1 0) :=
      hm1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn htrace
    have hdmc : ContinuousOn dmass (Ico q.1 0) :=
      hmuc.comp (continuous_id.prodMk continuous_const).continuousOn htrace
    have hmd : ∀ t ∈ Ico q.1 0, HasDerivWithinAt mass (dmass t) (Ico q.1 0) t := fun t ht =>
      BpTsc.traceU_derivative (hm1.differentiableOn (by norm_num) (t, q.2) (htrace t ht)) htrace
    have he0 : ∀ t ∈ Ico q.1 0, 0 ≤ energy t := by
      intro t ht
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hg0 t ht).le)) (sq_nonneg _)
    have hdm0 : ∀ t ∈ Ico q.1 0, dmass t ≤ 0 := by
      intro t ht
      have hp := htrace t ht
      have hh := (Ident.w2_massPropagation (solution_two_of_three hs) hp (strip_mem_closure_interior hu0 hv1 hp)).2
      have hnonneg : 0 ≤ 4 * (Ω2 (t, q.2))⁻¹ * partialV D r (t, q.2) * r (t, q.2) *
          (partialU D φ (t, q.2)) ^ 2 := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (inv_nonneg.mpr (hs.2.2.2.2.2.1 _ hp).le)) (hreg _ hp).le) (hG _ hp).2.1.le) (sq_nonneg _)
      change partialU D (hawkingMass Λ D Ω2 r) (t, q.2) ≤ 0
      rw [hh]
      nlinarith
    have hdom : ∀ t ∈ Ico q.1 0, t ∈ S → energy t ≤ -dmass t := by
      intro t ht htS
      exact bg4_pointwise_on_strip hΛ hu0 hv1 hs hreg hin hm0 (htrace t ht)
        (BP_BG_geometry_improve_A2 (t, q.2) htS).2.2.2.1.2
    have hlow : ∀ t ∈ Ico q.1 0, (1 : ℝ) ≤ mass t := fun t ht => (hG _ (htrace t ht)).2.2.2.1
    have hhigh : mass q.1 ≤ 1 + (-Λ) * q.1 ^ 2 := by
      have hmass := (hBS.1 q hqp).2
      have hrBound := (BP_BG_geometry_improve_A2 q hq).1.2
      have hsquare : r q ^ 2 ≤ q.1 ^ 2 := by
        have hh := (sq_le_sq₀ (hG q hqp).2.1.le (abs_nonneg _)).mpr hrBound
        simpa only [sq_abs] using hh
      have hh := mul_le_mul_of_nonneg_left hsquare (neg_pos.mpr hΛ).le
      linarith
    have hresult := bg4_indicator_integral hq.1.2 hSord.measurableSet hec hmc hdmc hmd he0 hdm0 hdom hlow hhigh
  · exact hresult.1
  · exact hresult.2.trans (by nlinarith [mul_nonneg (neg_pos.mpr hΛ).le (sq_nonneg q.1)])

end CriticalCollapse.BpChainA
