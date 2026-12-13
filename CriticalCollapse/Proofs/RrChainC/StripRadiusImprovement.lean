module

public import CriticalCollapse.Proofs.RrChainC.StripRadiusSourceBound

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.8): insert the improved
A3 bound before integrating the A4 source. The leading coefficient
depends on C and C0, while the small remainder retains its own R;
no bootstrap constant is substituted into the leading coefficient. -/
theorem strip2B_improvedA4Integral {T U a rho z C C0 R : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hrho : 0 < rho) (hz : 0 < z)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hR : 0 ≤ R)
    {r gamma gammaA : ℝ → ℝ}
    (hcr : ContinuousOn r (Icc (-U) (-T)))
    (hcg : ContinuousOn gamma (Icc (-U) (-T)))
    (hcga : ContinuousOn gammaA (Icc (-U) (-T)))
    (hsource : ∀ s ∈ Icc (-U) (-T),
      0 < gamma s ∧ 0 < gammaA s ∧
      |Real.log (gamma s/gammaA s)| ≤ 1/2 ∧
      gammaA s ≤ C*|s|^(-2 : ℝ) ∧
      |r s-|s|/2| ≤ C*|s|^(a+2) ∧
      |Real.log (gamma s/gammaA s)| ≤ C0*|s|^rho+R*|s|^z) :
    (∫ s in -U..-T, |gamma s*r s-gammaA s*|s|/2|) ≤
      (2*C^2/(a+1))*U^(a+1)+(C*C0/rho)*U^rho+(C*R/z)*U^z := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hpos : ∀ s ∈ Icc (-U) (-T), 0 < |s| :=
    fun s hs => abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
  have hc (p : ℝ) : ContinuousOn (fun s : ℝ => |s|^p) (Icc (-U) (-T)) :=
    continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl (hpos s hs).ne')
  let F := fun s => |gamma s*r s-gammaA s*|s|/2|
  let B := fun s => 2*C^2*|s|^a+C*C0*|s|^(rho-1)+C*R*|s|^(z-1)
  have hpoint : ∀ s ∈ Icc (-U) (-T), F s ≤ B s := by
    intro s hs
    obtain ⟨hg,hga,hl,hgaC,hr,he⟩ := hsource s hs
    have hh := strip2B_radiusLogSourceBound (hpos s hs) hg hga hC hl hgaC hr
    have hlog := mul_le_mul_of_nonneg_left he (show 0 ≤ C*|s|^(-1 : ℝ) by positivity)
    have hmul (p : ℝ) : |s|^(-1 : ℝ)*|s|^p = |s|^(p-1) := by
      rw [← Real.rpow_add (hpos s hs)]
      congr 1
      ring
    dsimp [F,B]
    calc
      _ ≤ 2*C^2*|s|^a+C*|s|^(-1 : ℝ)*(C0*|s|^rho+R*|s|^z) := by
        exact hh.trans (add_le_add le_rfl hlog)
      _ = 2*C^2*|s|^a+C*C0*(|s|^(-1 : ℝ)*|s|^rho)+
          C*R*(|s|^(-1 : ℝ)*|s|^z) := by ring
      _ = _ := by rw [hmul,hmul]
  have hF : ContinuousOn F (Icc (-U) (-T)) :=
    ((hcg.mul hcr).sub ((hcga.mul continuous_abs.continuousOn).div_const 2)).abs
  have hB : ContinuousOn B (Icc (-U) (-T)) :=
    (((hc a).const_mul (2*C^2)).add ((hc (rho-1)).const_mul (C*C0))).add
      ((hc (z-1)).const_mul (C*R))
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab
    (hF.intervalIntegrable_of_Icc hab) (hB.intervalIntegrable_of_Icc hab) hpoint
  have hIa : (∫ s in -U..-T, |s|^a) ≤ U^(a+1)/(a+1) := by
    have he : a+1-1 = a := by ring
    simpa only [he] using
      (strip2B_incomingPowerIntegral hT hTU (show 0 < a+1 by linarith))
  have hIr := strip2B_incomingPowerIntegral hT hTU hrho
  have hIz := strip2B_incomingPowerIntegral hT hTU hz
  have hBInt : (∫ s in -U..-T, B s) =
      2*C^2*(∫ s in -U..-T, |s|^a)+
      C*C0*(∫ s in -U..-T, |s|^(rho-1))+
      C*R*(∫ s in -U..-T, |s|^(z-1)) := by
    dsimp [B]
    have h0 : IntervalIntegrable (fun s => 2*C^2*|s|^a) volume (-U) (-T) :=
      ((hc a).const_mul (2*C^2)).intervalIntegrable_of_Icc hab
    have h1 : IntervalIntegrable (fun s => C*C0*|s|^(rho-1)) volume (-U) (-T) :=
      ((hc (rho-1)).const_mul (C*C0)).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun s => C*R*|s|^(z-1)) volume (-U) (-T) :=
      ((hc (z-1)).const_mul (C*R)).intervalIntegrable_of_Icc hab
    have h01 : IntervalIntegrable
        (fun s => 2*C^2*|s|^a+C*C0*|s|^(rho-1)) volume (-U) (-T) := h0.add h1
    rw [intervalIntegral.integral_add h01 h2,intervalIntegral.integral_add h0 h1]
    simp only [intervalIntegral.integral_const_mul]
  rw [hBInt] at hh
  refine hh.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hIa (show 0 ≤ 2*C^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hIr (mul_nonneg hC hC0)
  have h3 := mul_le_mul_of_nonneg_left hIz (mul_nonneg hC hR)
  calc
    _ ≤ 2*C^2*(U^(a+1)/(a+1))+C*C0*(U^rho/rho)+C*R*(U^z/z) :=
      add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end CriticalCollapse.RrChainC
