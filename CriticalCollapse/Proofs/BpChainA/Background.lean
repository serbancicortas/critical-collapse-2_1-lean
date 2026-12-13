module

public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Proofs.BpChainA.ImproveA1
public import CriticalCollapse.Proofs.BpChainA.EnergyApplication
public import CriticalCollapse.Proofs.BpChainA.BsAssembly
public import CriticalCollapse.Proofs.BpChainA.BackgroundAlgebra
public import CriticalCollapse.Proofs.BpChainA.Bootstrap

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG, conditional source-clause
assembly on the normalized strip. The three remaining step predecessors
occur with their complete conclusions. This file derives A1 and BG4.
BG3's second integral is proved here from
its first integral and the improved outgoing derivative. Instantiating
these steps still requires the source bootstrap continuity argument and
the model-background extraction; this theorem does not assert that closure. -/
theorem bpBg_of_inputs {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (R : ℝ) (φ₀ : ℝ → ℝ) (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (B0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ R φ₀ D Ω2 r φ →
      D = D₀ ∧ EqOn Ω2 Ω0 D₀ ∧ EqOn r r0 D₀ ∧ EqOn φ φ0Dev D₀)
    (BP_BG_initial_values_delta :       let D := Ico u0 0 ×ˢ Icc 0 v1
      let gamma := renormLapse D Ω2 r
      let b := stripB (-Λ) u0 D Ω2 r
      let s := stripS (-Λ) u0 D Ω2 r
      let v0 := bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma
      let P := backgroundRegion u0 v0 (bgEpsilon (-Λ) (Ω2 (u0, 0))) s
      (∀ u ∈ Ico u0 0, partialV D r (u, 0) ≤ Real.exp (-b (u, 0))) ∧
      (∀ v ∈ Icc 0 v0, partialV D r (u0, v) = 1 / 2 ∧ gamma (u0, v) ≤ 2 * gamma (u0, 0)) ∧
      (∀ q ∈ P, bgDelta r q ≤ 200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ∧
        200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ≤ 200 * q.2 * |q.1| / u0 ^ 2 ∧
        200 * q.2 * |q.1| / u0 ^ 2 ≤ 1 / 10))
    (BP_BG_eta_le_delta :       let D := Ico u0 0 ×ˢ Icc 0 v1
      let gamma := renormLapse D Ω2 r
      let b := stripB (-Λ) u0 D Ω2 r
      let s := stripS (-Λ) u0 D Ω2 r
      let v0 := bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma
      let P := backgroundRegion u0 v0 (bgEpsilon (-Λ) (Ω2 (u0, 0))) s
      ∀ q ∈ P, bgEta (-Λ) (hawkingMass Λ D Ω2 r) r q ≤ bgDelta r q ∧
        bgDelta r q ≤ 200 * q.2 * |q.1| / u0 ^ 2)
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
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0))
 :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let theta := renormDvPhi D r φ
    let b := stripB (-Λ) u0 D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    let P := backgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
      (bgEpsilon (-Λ) (Ω2 (u0, 0))) s
    ∀ q ∈ P,
      ((|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU D r q| ∧ |partialU D r q| ≤ 1) ∧
        |b q - b (q.1, 0)| ≤ Real.log 2 ∧
        Real.exp (-b (q.1, 0)) / 4 ≤ partialV D r q ∧ partialV D r q ≤ Real.exp (-b (q.1, 0))) ∧
      (bgEta (-Λ) (hawkingMass Λ D Ω2 r) r q ≤ bgDelta r q ∧ bgDelta r q ≤ 200 * q.2 * |q.1| / u0 ^ 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (((∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D r (q.1, v)) ≤
          10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) ∧
        (∫ v in 0..q.2, theta (q.1, v) ^ 2) ≤ 40000 * (-Λ) * q.2 * |q.1| * gamma (q.1, 0)) ∧
      (∫ t in q.1..0, {t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D φ (t, q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2 := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let theta := renormDvPhi D r φ
  let b := stripB (-Λ) u0 D Ω2 r
  let s := stripS (-Λ) u0 D Ω2 r
  let P := backgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
    (bgEpsilon (-Λ) (Ω2 (u0, 0))) s
  have BP_BG_improve_A1 := bg_improve_a1_on_strip_of_inputs hΛ hu0 hv1 hs hreg hin hout hm0
    vGamma hvGamma BP_BG_geometry_improve_A2
  have hBG4 := bg4_on_strip_of_inputs hΛ hu0 hv1 hs hreg hin hout hm0
    vGamma hvGamma BP_BG_geometry_improve_A2
  have ha0 := hs.2.2.2.2.2.1 (u0, 0) (show (u0, (0 : ℝ)) ∈ D from ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩)
  have hwidth := bgWidth_bounds (neg_pos.mpr hΛ) ha0 hu0 hv1 hvGamma
  have hPsub : P ⊆ D := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  have hBS := bs_normalized_strip hΛ hu0 hv1 hs hreg hin hout hm0
  have hsmono : MonotoneOn s (Ico u0 0) := hBS.2.2.2.2.2.2.1
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hz : s u0 = 0 := by simp [s, stripS]
    rw [← hz]
    exact hsmono ⟨le_rfl, hu0⟩ hu hu.1
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrvc := (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hφvc := (DoubleNull.contDiffOn_partialV (n := 0) hφ1 hs.2.1).continuousOn
  have hθc : ContinuousOn theta D :=
    (hr1.continuousOn.sqrt.mul hφvc).div hrvc (fun p hp => (hreg p hp).ne')
  dsimp only
  intro q hq
  have hGeo := BP_BG_geometry_improve_A2 q hq
  have hA1 := BP_BG_improve_A1 q hq
  have hEnergyFirst := hGeo.2.2.2.2
  refine ⟨⟨hGeo.1, hGeo.2.1, hA1.1.trans hA1.2.1, hA1.2.2⟩,
    BP_BG_eta_le_delta q hq, hGeo.2.2.2.1, ⟨hEnergyFirst, ?_⟩, (hBG4 q hq).2.2⟩
  have hsegP : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ P := fun v hv =>
    bg_region_past hsmono hs0 hq ⟨hq.1, hv.1, hv.2.trans hq.2.1.2⟩ ⟨le_rfl, hv.2⟩
  have hseg : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ D := fun v hv => hPsub (hsegP v hv)
  have hθ : ContinuousOn (fun v => theta (q.1, v) ^ 2) (Icc 0 q.2) := (hθc.comp (continuous_const.prodMk continuous_id).continuousOn hseg).pow 2
  have hdv : ContinuousOn (fun v => partialV D r (q.1, v)) (Icc 0 q.2) := hrvc.comp (continuous_const.prodMk continuous_id).continuousOn hseg
  have hh := intervalIntegral.integral_mono_on hq.2.1.1
    ((hθ.const_mul (Real.exp (-b (q.1, 0)) / 4)).intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
    ((hθ.mul hdv).intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
    (fun v hv => by
      change (Real.exp (-b (q.1, 0)) / 4) * theta (q.1, v) ^ 2 ≤ theta (q.1, v) ^ 2 * partialV D r (q.1, v)
      calc
        _ ≤ partialV D r (q.1, v) * theta (q.1, v) ^ 2 :=
          mul_le_mul_of_nonneg_right (BP_BG_improve_A1 (q.1, v) (hsegP v hv)).2.2.1 (sq_nonneg _)
        _ = _ := by ring)
  change (∫ v in 0..q.2, (Real.exp (-b (q.1, 0)) / 4) * theta (q.1, v) ^ 2) ≤
    ∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D r (q.1, v) at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have hbound := hh.trans hEnergyFirst
  have heq : 10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0) =
      (Real.exp (-b (q.1, 0)) / 4) * (40000 * (-Λ) * q.2 * |q.1| * gamma (q.1, 0)) := by ring
  rw [heq] at hbound
  exact (mul_le_mul_iff_right₀ (div_pos (Real.exp_pos _) (by norm_num))).mp hbound

end CriticalCollapse.BpChainA
