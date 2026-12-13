module

public import CriticalCollapse.Proofs.Skel.BP_BG_bg4_energy_bound
public import CriticalCollapse.Proofs.Skel.BP_BG_geometry_improve_A2
import CriticalCollapse.Proofs.FrontierBP.ConeLimit
import CriticalCollapse.Proofs.B0ChainC.Main
import CriticalCollapse.Proofs.BpChainA.ModelContext
import CriticalCollapse.Proofs.BpChainA.BsAssembly
import CriticalCollapse.Proofs.BpChainA.Energy
import CriticalCollapse.Proofs.Ident.MassProp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0x287 B0ChainB Bpx292 BpChainA Model2

set_option autoImplicit false

/-- The BG4 energy estimate in the common bar gauge (BRANCH-POSITIVE, §2.6, step 7). -/
theorem BP_BG_bg4_energy_bound_of_skel
    (h_BP_BG_geometry_improve_A2 : Skel.BP_BG_geometry_improve_A2) :
    Skel.BP_BG_bg4_energy_bound := by
  intro n hn Λ hΛ κ C C_I uIn V₀ huIn Ωb rb φb hbg Vflat hVflat
    R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ s a₀ eps₅ vΓ hvΓ hEdge
    v₀ b _θ P hGeo hA1 hEta φ m
  have hGauge := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hbg.1 hbg.2.2.1
  have hMain := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hbg.1 hbg.2.2.1
  have hvStar : vStar ∈ Ioo 0 (2 * R) := ⟨hGauge.2.2.1.1, hGauge.2.2.1.2.1⟩
  have hModel := hMain.2.1.1
  have hNotrap := hMain.2.2.2.1.2.1
  have hConeLine (u : ℝ) (hu : u ∈ Ico 0 vStar) : (u, vStar) ∈ D₀ :=
    ⟨⟨hu.1, hu.2.le, hvStar.2.le⟩, hu.2⟩
  have hCone := Bpx292.bpCone_of_inputs hModel hΛ hvStar.1 hConeLine hNotrap
    ⟨fun u hu => by
      have hOn := hConeLine u hu
      have hΩ := hModel.2.2.2.2.2.1.2.2.2.2.2.1 _ hOn
      have hPos : 0 < partialV D₀ r₀ (u, vStar) := hNotrap _ hOn
      simpa only [abs_of_pos hPos] using mass_error_bound (D := D₀) (r := r₀) hΛ.le hΩ,
      (FrontierBP.bpCone_mLimitOne hn hΛ huIn hbg hVflat).2.2⟩
  obtain ⟨hStrip, _, hSol, hReg, hIn, hOut, hMassIn⟩ :=
    bg_model_context_of_inputs hΛ hvStar hModel rfl hMain.2.2.1 hNotrap hCone
  let D : Set (ℝ × ℝ) := Ico u₀ 0 ×ˢ Icc 0 v₁
  have hE : E = D := hStrip
  have hu₀ : u₀ < 0 := neg_neg_iff_pos.mpr hvStar.1
  have hv₁ : 0 < v₁ := sub_pos.mpr hvStar.2
  have hL : L = -Λ := abs_of_neg hΛ
  have hSolution : IsDoubleNullSolution 3 Λ E Ω r φ := hE.symm ▸ hSol
  have hRegular (q : ℝ × ℝ) (hq : q ∈ E) : 0 < partialV E r q := by
    rw [hE] at hq ⊢
    exact hReg q hq
  have ha₀ : 0 < a₀ := hSol.2.2.2.2.2.1 (u₀, 0) ⟨⟨le_rfl, hu₀⟩, le_rfl, hv₁.le⟩
  have hWidth : v₀ ≤ v₁ := (bgWidth_bounds (by rw [hL]; exact neg_pos.mpr hΛ)
    ha₀ hu₀ hv₁ hvΓ).2.2.1
  have hPD : P ⊆ D := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hWidth⟩
  have hGammaPos {q : ℝ × ℝ} (hq : q ∈ E) : 0 < γ q :=
    div_pos (hSolution.2.2.2.2.2.1 _ hq) (hRegular _ hq)
  have hBase {u : ℝ} (hu : u ∈ Ico u₀ 0) : (u, (0 : ℝ)) ∈ E := by
    rw [hE]
    exact ⟨hu, le_rfl, hv₁.le⟩
  have hExp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  -- The box with corner (0, v₀) contains all of P.
  let box := localBackgroundRegion u₀ v₀ eps₅ s 0 v₀
  have hBoxSub : box ⊆ P := fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hPSub : P ⊆ box := fun _ hq => ⟨hq.1, hq.2.1, hq.2.2, hq.1.2.le, hq.2.1.2⟩
  have hA1Weak : ∀ q ∈ box, partialV E r q ≤ 100 * Real.exp (-b (q.1, 0)) := by
    intro q hq
    exact (hA1 q (hBoxSub hq)).2.2.trans (by linarith [Real.exp_pos (-b (q.1, 0))])
  have hA2Weak : ∀ q ∈ box, γ q ≤ 100 * γ (q.1, 0) := by
    intro q hq
    exact (hGeo q (hBoxSub hq)).2.2.2.1.2.trans
      (mul_le_mul_of_nonneg_right (hExp.trans (by norm_num)) (hGammaPos (hBase hq.1)).le)
  have hImproved := h_BP_BG_geometry_improve_A2 hn hΛ huIn hbg hVflat vΓ hvΓ hEdge 0 v₀
    hA1Weak hA2Weak (fun q hq => hEta q (hBoxSub hq))
    (fun q hq => ⟨(hGeo q (hBoxSub hq)).2.1.1, (hGeo q (hBoxSub hq)).1.2⟩)
  have hOut' : ∀ v ∈ Icc 0 v₁, r (u₀, v) = (v - u₀) / 2 := by
    simpa only [u₀, sub_neg_eq_add] using hOut
  have hMass (q : ℝ × ℝ) (hq : q ∈ D) : 1 ≤ m q ∧ m q ≤ 1 + L * r q ^ 2 := by
    simpa only [m, hE, hL] using (bs_normalized_strip hΛ hu₀ hv₁ hSol hReg hIn hOut' hMassIn).1 q hq
  have hRadius := bs_strip_geometry hΛ hu₀ hv₁ hSol hReg hIn hMassIn
  have hdMass {p : ℝ × ℝ} (hp : p ∈ D) :
      -partialU E m p = 4 * r p / γ p * (partialU E φ p) ^ 2 := by
    have hpE : p ∈ E := hE.symm ▸ hp
    have hpClosure : p ∈ closure (interior E) := by
      rw [hE]
      exact strip_mem_closure_interior hu₀ hv₁ hp
    change -partialU E (hawkingMass Λ E Ω r) p = _
    rw [(Ident.w2_massPropagation (solution_two_of_three hSolution) hpE hpClosure).2]
    change -(-4 * (Ω p)⁻¹ * partialV E r p * r p * (partialU E φ p) ^ 2) =
      4 * r p / (Ω p / partialV E r p) * (partialU E φ p) ^ 2
    rw [div_div_eq_mul_div]
    ring
  have hPoint (p : ℝ × ℝ) (hp : p ∈ P) :
      |p.1| * (γ (p.1, 0))⁻¹ * (partialU E φ p) ^ 2 ≤ -partialU E m p := by
    have hg₀ := hGammaPos (hBase hp.1)
    have hGeometry := hImproved p (hPSub hp)
    exact bg4_pointwise hg₀ (hGammaPos (hE.symm ▸ hPD hp)) hGeometry.1.1
      (hGeometry.2.2.2.1.2.trans (mul_le_mul_of_nonneg_right hExp hg₀.le)) (hdMass (hPD hp))
  intro q hq slice hSlice energy
  have hqD := hPD hq
  have hSquare : L * r q ^ 2 ≤ L * q.1 ^ 2 := by
    have hrSq : r q ^ 2 ≤ q.1 ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (hRadius q hqD).2.1.le (abs_nonneg _)).mpr
        (hImproved q (hPSub hq)).1.2
    exact mul_le_mul_of_nonneg_left hrSq (abs_nonneg Λ)
  have hTrace {t : ℝ} (ht : t ∈ Ico q.1 0) : (t, q.2) ∈ D :=
    ⟨⟨hq.1.1.trans ht.1, ht.2⟩, hqD.2⟩
  have hTraceE : MapsTo (fun t => (t, q.2)) (Ico q.1 0) E :=
    fun _ ht => hE.symm ▸ hTrace ht
  have hTrace₀ : MapsTo (fun t => (t, (0 : ℝ))) (Ico q.1 0) E :=
    fun _ ht => hBase ⟨hq.1.1.trans ht.1, ht.2⟩
  have hMassDiff : ContDiffOn ℝ 1 m E := mass_regular_solution hSolution
  have hMassUCont := (DoubleNull.contDiffOn_partialU (n := 0) hMassDiff hSolution.2.1).continuousOn
  have hPhiDiff : ContDiffOn ℝ 1 φ E := hSolution.2.2.2.2.1.of_le (by norm_num)
  have hPhiUCont := (DoubleNull.contDiffOn_partialU (n := 0) hPhiDiff hSolution.2.1).continuousOn
  have hRadiusDiff : ContDiffOn ℝ 2 r E := hSolution.2.2.2.1.of_le (by norm_num)
  have hRadiusVCont := (DoubleNull.contDiffOn_partialV (n := 1) hRadiusDiff hSolution.2.1).continuousOn
  have hGammaCont : ContinuousOn γ E :=
    hSolution.2.2.1.continuousOn.div hRadiusVCont (fun p hp => (hRegular p hp).ne')
  have hParam : Continuous (fun t : ℝ => (t, q.2)) := continuous_id.prodMk continuous_const
  have hParam₀ : Continuous (fun t : ℝ => (t, (0 : ℝ))) := continuous_id.prodMk continuous_const
  have hEnergyCont : ContinuousOn energy (Ico q.1 0) :=
    (continuousOn_id.abs.mul ((hGammaCont.comp hParam₀.continuousOn hTrace₀).inv₀
      (fun t ht => (hGammaPos (hTrace₀ ht)).ne'))).mul
      ((hPhiUCont.comp hParam.continuousOn hTraceE).pow 2)
  have hEnergyNonneg : ∀ t ∈ Ico q.1 0, 0 ≤ energy t := fun t ht =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hGammaPos (hTrace₀ ht)).le)) (sq_nonneg _)
  have hDerivative : ∀ t ∈ Ico q.1 0,
      HasDerivWithinAt (fun t => m (t, q.2)) (partialU E m (t, q.2)) (Ico q.1 0) t :=
    fun t ht => BpTsc.traceU_derivative
      (hMassDiff.differentiableOn (by norm_num) (t, q.2) (hTraceE ht)) (fun _ ht => hTraceE ht)
  have hMassNonpos : ∀ t ∈ Ico q.1 0, partialU E m (t, q.2) ≤ 0 := by
    intro t ht
    apply neg_nonneg.mp
    rw [hdMass (hTrace ht)]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hRadius _ (hTrace ht)).2.1.le)
      (hGammaPos (hTraceE ht)).le) (sq_nonneg _)
  have hIntegral := bg4_indicator_integral hq.1.2 hSlice.measurableSet hEnergyCont
    (hMassDiff.continuousOn.comp hParam.continuousOn hTraceE)
    (hMassUCont.comp hParam.continuousOn hTraceE) hDerivative hEnergyNonneg hMassNonpos
    (fun t _ ht => hPoint (t, q.2) ht) (fun t ht => (hMass (t, q.2) (hTrace ht)).1) (hMass q hqD).2
  refine ⟨hPoint q hq, ?_, hSquare, hIntegral.1, hIntegral.2.trans (hSquare.trans ?_)⟩
  · intro t _ ht
    have hLower := (hMass (t, q.2) (hPD ht)).1
    linarith [(hMass q hqD).2]
  · have hNonneg : 0 ≤ L * q.1 ^ 2 := mul_nonneg (abs_nonneg Λ) (sq_nonneg q.1)
    nlinarith only [hNonneg]

end CriticalCollapse.Cond
