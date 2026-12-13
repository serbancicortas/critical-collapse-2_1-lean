module

public import CriticalCollapse.Proofs.RrChainA.ClippedGamma
public import CriticalCollapse.Proofs.RrChainA.ClippedEnergySharpen

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Ria279
open scoped ContDiff

/-- R63B-3(v), RR-63B-STEPS L169–170: the exact Garfinkle lapse
bounds and the preliminary gamma interval give one common coefficient
in the lapse and gamma comparisons. -/
theorem r63b3_gammaLapseComparability {c C Ω γ V : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ D0) (hc : c^2 ≤ 1) (hC : 32*Real.exp 1 ≤ C)
    (hVlo : 1/4 ≤ V) (hVhi : V ≤ 3/4) (hΩ : Ω = γ*V)
    (hγlo : Real.exp (-1)*gamma c p ≤ γ) (hγhi : γ ≤ Real.exp 1*gamma c p) :
    let X := |p.1|/|p.2|
    C⁻¹*X^(c^2) ≤ Ω ∧ Ω ≤ C*X^(c^2) ∧
    C⁻¹*X^(c^2) ≤ γ ∧ γ ≤ C*X^(c^2) := by
  intro X
  let W := X^(c^2)
  have hW : 0 ≤ W := Real.rpow_nonneg (by dsimp [X]; positivity) _
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hOne : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hInv : C⁻¹ ≤ Real.exp (-1)/32 := by
    calc
      _ ≤ (32*Real.exp 1)⁻¹ := (inv_le_inv₀ hC0 (by positivity)).2 hC
      _ = _ := by rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]
  have h4 : (1/16 : ℝ) ≤ (4:ℝ)^(-2*c^2) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show (-2:ℝ) ≤ -2*c^2 by linarith only [hc])
    calc
      _ = (4:ℝ)^(-2:ℝ) := by norm_num [Real.rpow_neg,Real.rpow_two]
      _ ≤ _ := h
  obtain ⟨_,hLo,hHi,_⟩ := GarfEight.garfEight_lapseSize c hp
  have hlo : W/8 ≤ gamma c p := by
    change _ ≤ 2*lapse c p
    have hx := mul_le_mul_of_nonneg_right h4 hW
    change (4:ℝ)^(-2*c^2)*W ≤ lapse c p at hLo
    linarith only [hLo,hx]
  have hhi : gamma c p ≤ 2*W :=
    mul_le_mul_of_nonneg_left (show lapse c p ≤ W from hHi) (by norm_num)
  have e0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hL := (mul_le_mul_of_nonneg_left hlo e0).trans hγlo
  have hU := hγhi.trans (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le)
  have hγ0 : 0 ≤ γ := (mul_nonneg e0 (div_nonneg hW (by norm_num))).trans hL
  have hVL : γ*(1/4) ≤ Ω := hΩ.symm ▸ mul_le_mul_of_nonneg_left hVlo hγ0
  have hVU : Ω ≤ γ*(3/4) := by rw [hΩ]; exact mul_le_mul_of_nonneg_left hVhi hγ0
  have hI := mul_le_mul_of_nonneg_right hInv hW
  have hUp := mul_le_mul_of_nonneg_right hC hW
  exact ⟨by nlinarith only [hI,hL,hVL],by nlinarith only [hU,hVU,hUp,mul_nonneg (Real.exp_pos 1).le hW],
    by nlinarith only [hI,hL,mul_nonneg e0 hW],by nlinarith only [hUp,hU,mul_nonneg (Real.exp_pos 1).le hW]⟩

/-- R63B-3, RR-63B-STEPS L134,L168: the clipped flux on a past
contained in the restricted development has the same value before
and after restriction of the within-domain derivatives. -/
theorem r63b3_clippedEnergy_restrict {D S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {u v seam : ℝ} (hSD : S ⊆ D) (hS : UniqueDiffOn ℝ S)
    (hf : DifferentiableOn ℝ f D) (huv : u ≤ v) (hus : u ≤ seam)
    (hPast : clippedDelta7 u v seam ⊆ S) :
    clippedEnergy7 S f u v seam = clippedEnergy7 D f u v seam := by
  unfold clippedEnergy7
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    have h := hPast (show (u,t) ∈ clippedDelta7 u v seam from ⟨le_rfl,le_min ht.1 hus,ht.2⟩)
    change (partialV S f (u,t))^2 = (partialV D f (u,t))^2
    rw [Model2.partialV_subset hSD hS h (hf _ (hSD h))]
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_min huv hus)] at ht
    have h := hPast (show (t,v) ∈ clippedDelta7 u v seam from ⟨ht.1,ht.2,le_rfl⟩)
    change (partialU S f (t,v))^2 = (partialU D f (t,v))^2
    rw [Model2.partialU_subset hSD hS h (hf _ (hSD h))]

end CriticalCollapse.RrChainA
