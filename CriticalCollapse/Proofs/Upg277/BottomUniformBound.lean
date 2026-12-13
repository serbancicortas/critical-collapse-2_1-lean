module

public import CriticalCollapse.Proofs.Upg277.BottomSupBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt Loc4b CextO2 ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), time-uniform actual bottom cap
(619–622): the scheduled bottom has length at least
eta/4 and at most a+1. Its three top sup bounds therefore have fixed
coefficients, affine in the old tracked sizes and independent of tau. -/
theorem c3Upg_far_bottom_sup_uniform {Λ R α a τ eta C P W T : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hα : 1/2 < α ∧ α < 1) (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a)
    (hD : centreTriangle 0 a ⊆ D) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hreg : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hTop : truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C)
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P)
    (hw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal W)
    (hr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T) :
    let uB := τ-eta+eta/4
    let vB := τ-eta/2
    let q := (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ))
    (∀ u ∈ Icc 0 uB, |iteratedDerivWithin 3 (fun u => φ (u,vB)) (Icc 0 uB) u| ≤
      24*C/eta+8*q*(a+1)*P) ∧
    (∀ u ∈ Icc 0 uB, |iteratedDerivWithin 3 (fun u => Real.log (Ω (u,vB))) (Icc 0 uB) u| ≤
      24*C/eta+8*(a+1)*W) ∧
    (∀ u ∈ Icc 0 uB, |iteratedDerivWithin 4 (fun u => r (u,vB)) (Icc 0 uB) u| ≤
      24*C/eta+16*(a+1)*T) := by
  dsimp only
  let uB := τ-eta+eta/4
  have hu : eta/4 ≤ uB := by dsimp [uB]; linarith
  have hu0 : 0 < uB := (by positivity : 0 < eta/4).trans_le hu
  have ha : 0 < a := hη.trans_le (hητ.trans hτa.le)
  have hua : uB ≤ a+1 := by dsimp [uB]; linarith
  have hrpow (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : uB^β ≤ a+1 := by
    calc uB^β ≤ (a+1)^β := Real.rpow_le_rpow hu0.le hua hβ
      _ ≤ (a+1)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
      _ = a+1 := Real.rpow_one _
  have hbase : 6*C/uB ≤ 24*C/eta := by
    calc 6*C/uB ≤ 6*C/(eta/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      _ = _ := by ring
  obtain ⟨bp,bw,br⟩ := c3Upg_far_bottom_sup_le hdev hα hη hητ hτa hD hC hP hW hT hreg hTop hp hw hr
  have hpw := hrpow α (by linarith only [hα.1]) hα.2.le
  have hbw := hrpow (α-1/2) (by linarith only [hα.1]) (by linarith only [hα.2])
  have hq : 0 ≤ (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ)) := by positivity
  refine ⟨fun u hu => (bp u hu).trans ?_,fun u hu => (bw u hu).trans ?_,fun u hu => (br u hu).trans ?_⟩
  · have hh := add_le_add hbase (mul_le_mul_of_nonneg_left hpw (show 0 ≤ 8*((eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ)))*P by positivity))
    convert hh using 1
    ring
  · have hh := add_le_add hbase (mul_le_mul_of_nonneg_left hbw (show 0 ≤ 8*W by positivity))
    convert hh using 1
    ring
  · have hh := add_le_add hbase (mul_le_mul_of_nonneg_left hbw (show 0 ≤ 16*T by positivity))
    convert hh using 1
    ring

end CriticalCollapse.Upg277
