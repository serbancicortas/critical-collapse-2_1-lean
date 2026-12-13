module

public import CriticalCollapse.Proofs.CovRootB.Background
public import CriticalCollapse.Proofs.CovRootB.Width
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Elem B0

/-- The outgoing coordinate of manuscript L.2685–2687, extended to
[0,V0] as prescribed at L.2779. Here gamma is the background ratio O / partialV r,
so the integrand is written without the intermediate quotient gamma. -/
noncomputable def outgoingCoordinate (uIn V0 c : ℝ) (O r : ℝ × ℝ → ℝ)
    (ep V : ℝ) : ℝ :=
  ∫ W in 0..V,
    (2 * |Elem.uEps ep| ^ (c ^ 2) * partialV (regionExt uIn V0) r (Elem.uEps ep, W) /
      O (Elem.uEps ep, W)) ^ (ep * (2 - ep))

/-- Graph node COV-KAPPA (manuscript L.2686, L.2779): the fundamental
theorem of calculus gives the coordinate's derivative on the closed interval,
including both one-sided endpoint derivatives. -/
theorem covKappa_integralDerivative {f : ℝ → ℝ} {V0 : ℝ}
    (hf : ContinuousOn f (Icc 0 V0)) :
    ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun V => ∫ W in 0..V, f W) (f V) (Icc 0 V0) V := by
  intro V hV
  have : Fact (V ∈ Icc 0 V0) := ⟨hV⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right
  · exact (hf.mono (Icc_subset_Icc le_rfl hV.2)).intervalIntegrable_of_Icc hV.1
  · exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc V
  · exact hf V hV

/-- Graph node COV-KAPPA (manuscript L.2686, L.2779): the source
integrand is continuous on the entire exterior interval using only the
background classical solution and the prescribed epsilon range. -/
theorem covKappa_integrandContinuous {uIn V0 ep c Λ : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hB0IN51 : IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi)
    (hcone : uIn ≤ Elem.uEps ep ∧ Elem.uEps ep < 0)
    (hep : 0 < ep) (hep1 : ep ≤ 1) :
    ContinuousOn (fun W =>
      (2 * |Elem.uEps ep| ^ (c ^ 2) * partialV (regionExt uIn V0) r (Elem.uEps ep, W) /
        O (Elem.uEps ep, W)) ^ (ep * (2 - ep))) (Icc 0 V0) := by
  have hmaps : MapsTo (fun W : ℝ => (Elem.uEps ep, W)) (Icc 0 V0) (regionExt uIn V0) :=
    fun _ hW => ⟨hcone.1, hcone.2, hW⟩
  have hc : ContinuousOn (fun W : ℝ => (Elem.uEps ep, W)) (Icc 0 V0) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hO := hB0IN51.2.2.1.continuousOn.comp hc hmaps
  have hr := hB0IN51.2.2.2.1.continuousOn_fderivWithin hB0IN51.2.1
    (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hrv : ContinuousOn (partialV (regionExt uIn V0) r) (regionExt uIn V0) :=
    hr.clm_apply continuousOn_const
  apply ((continuousOn_const.mul (hrv.comp hc hmaps)).div hO
    (fun W hW => (hB0IN51.2.2.2.2.2.1 _ (hmaps hW)).ne')).rpow_const
  intro W hW
  exact Or.inr (mul_nonneg hep.le (by linarith))

/-- Graph node COV-KAPPA (manuscript L.2686, L.2779): the actual integral
coordinate has the prescribed Jacobian without a separate P2 input. -/
theorem covKappa_outgoingDerivative {uIn V0 ep c Λ : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hB0IN51 : IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi)
    (hV0 : 0 < V0) (hcone : uIn ≤ Elem.uEps ep ∧ Elem.uEps ep < 0)
    (hep : 0 < ep) (hep1 : ep ≤ 1) :
    ∀ V ∈ Icc 0 V0,
      derivWithin (outgoingCoordinate uIn V0 c O r ep) (Icc 0 V0) V =
        (2 * |Elem.uEps ep| ^ (c ^ 2) * partialV (regionExt uIn V0) r (Elem.uEps ep, V) /
          O (Elem.uEps ep, V)) ^ (ep * (2 - ep)) := by
  intro V hV
  exact (covKappa_integralDerivative
    (covKappa_integrandContinuous hB0IN51 hcone hep hep1) V hV).derivWithin
      (uniqueDiffOn_Icc hV0 V hV)

section Background
variable {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE)
    (hsmall : |uIn| ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-KAPPA (COVERING L.254–268, manuscript L.2779):
uniform bounds for the actual source integral coordinate on the full closed
interval. The coordinate equation and endpoint derivatives are proved;
only B0-IN51 and the standing D6 numerical restrictions remain inputs. -/
theorem covKappa_integralCoordinate_of_inputs
    (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0) :
    ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)), ∀ V ∈ Icc 0 V0,
      min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤
        derivWithin (outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ∧
      derivWithin (outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ≤
        max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2)) := by
  apply covKappa_fromBackground_of_inputs hn hkappa hCE hsmall hB0IN51
    (outgoingCoordinate uIn V0 (b0c n) O r) huIn huIn1
  intro ep hep
  exact covKappa_outgoingDerivative hB0IN51.1 hV0
    (covKappa_closedCone huIn huIn1 hep.1 (hep.2.trans (min_le_right _ _)))
      hep.1 (hep.2.trans (min_le_left _ _))

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-KAPPA as consumed by COV-CUTm(i) (COVERING
L.270–275): integrate the actual source Jacobian to bound each exterior
width and construct positive common cutoffs independent of epsilon. -/
theorem covKappa_integralWidths_of_inputs
    (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0)
    {V6 : ℝ} (hV6 : 0 < V6) :
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let k2 := max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V6
    let Vflat := Vsharp / 2
    0 < k1 ∧ 0 < k2 ∧ 0 < Vsharp ∧ Vsharp ≤ V6 ∧
      0 < Vflat ∧ Vflat < Vsharp ∧
      ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)),
        (∀ V ∈ Icc 0 V0, k1 * V ≤ outgoingCoordinate uIn V0 (b0c n) O r ep V ∧
          outgoingCoordinate uIn V0 (b0c n) O r ep V ≤ k2 * V) ∧
        2 * Vsharp ≤ outgoingCoordinate uIn V0 (b0c n) O r ep V0 := by
  dsimp only
  let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
  let k2 := max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2))
  have hk1 : 0 < k1 := by dsimp [k1]; positivity
  have hk2 : 0 < k2 := by dsimp [k2]; positivity
  have hs : 0 < min (k1 * V0 / 2) V6 := lt_min (by positivity) hV6
  refine ⟨hk1, hk2, hs, min_le_right _ _, by positivity, by linarith, ?_⟩
  intro ep hep
  have hcone := covKappa_closedCone huIn huIn1 hep.1 (hep.2.trans (min_le_right _ _))
  have hep1 := hep.2.trans (min_le_left _ _)
  let f : ℝ → ℝ := fun W =>
    (2 * |Elem.uEps ep| ^ (b0c n ^ 2) * partialV (regionExt uIn V0) r (Elem.uEps ep, W) /
      O (Elem.uEps ep, W)) ^ (ep * (2 - ep))
  have hf : ContinuousOn f (Icc 0 V0) :=
    covKappa_integrandContinuous hB0IN51.1 hcone hep.1 hep1
  have hb : ∀ V ∈ Icc 0 V0, k1 ≤ f V ∧ f V ≤ k2 := by
    intro V hV
    have h := covKappa_integralCoordinate_of_inputs hn hkappa hCE hsmall hB0IN51
      huIn huIn1 hV0 ep hep V hV
    rw [covKappa_outgoingDerivative hB0IN51.1 hV0 hcone hep.1 hep1 V hV] at h
    exact h
  have hw : ∀ V ∈ Icc 0 V0,
      k1 * V ≤ outgoingCoordinate uIn V0 (b0c n) O r ep V ∧
      outgoingCoordinate uIn V0 (b0c n) O r ep V ≤ k2 * V := by
    intro V hV
    have hi : IntervalIntegrable f MeasureTheory.volume 0 V :=
      (hf.mono (Icc_subset_Icc le_rfl hV.2)).intervalIntegrable_of_Icc hV.1
    constructor
    · have h := intervalIntegral.integral_mono_on hV.1 intervalIntegrable_const hi
        (fun W hW => (hb W ⟨hW.1, hW.2.trans hV.2⟩).1)
      change k1 * V ≤ ∫ W in 0..V, f W
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h
    · have h := intervalIntegral.integral_mono_on hV.1 hi intervalIntegrable_const
        (fun W hW => (hb W ⟨hW.1, hW.2.trans hV.2⟩).2)
      change (∫ W in 0..V, f W) ≤ k2 * V
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h
  refine ⟨hw, ?_⟩
  have hm := min_le_left (k1 * V0 / 2) V6
  have hl := (hw V0 ⟨hV0.le, le_rfl⟩).1
  linarith

end Background

end CriticalCollapse.CovRootB
