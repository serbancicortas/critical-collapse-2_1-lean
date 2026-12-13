module

public import CriticalCollapse.Proofs.RrChainC.StripRadiusSourceBound

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e)): integrate a
continuous incoming source against its positive power majorant, with
no dependence on the terminal cone scale in the final coefficient. -/
theorem strip2B_incomingMajorantIntegral {T U p C : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hp : 0 < p) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-U) (-T)))
    (hbound : ∀ s ∈ Icc (-U) (-T), |f s| ≤ C*|s|^(p-1)) :
    (∫ s in -U..-T, |f s|) ≤ C/p*U^p := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hpow : ContinuousOn (fun s : ℝ => |s|^(p-1)) (Icc (-U) (-T)) :=
    continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  calc
    _ ≤ ∫ s in -U..-T, C*|s|^(p-1) :=
      intervalIntegral.integral_mono_on hab (hf.abs.intervalIntegrable_of_Icc hab)
        ((hpow.const_mul C).intervalIntegrable_of_Icc hab) hbound
    _ = C*(∫ s in -U..-T, |s|^(p-1)) := intervalIntegral.integral_const_mul _ _
    _ ≤ C*(U^p/p) := mul_le_mul_of_nonneg_left
      (strip2B_incomingPowerIntegral hT hTU hp) hC
    _ = _ := by ring

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(d),(e)): the full
improved incoming datum contributes C C0 U^rho/rho. Its coefficient
is independent of the bootstrap constants. Both actual k values are
kept; their difference needs only the common nonnegative bound. -/
theorem strip2B_A3DatumIntegral {T U rho C C0 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hrho : 0 < rho)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0)
    {k kN eN : ℝ → ℝ}
    (hk : ContinuousOn k (Icc (-U) (-T)))
    (hkN : ContinuousOn kN (Icc (-U) (-T)))
    (heN : ContinuousOn eN (Icc (-U) (-T)))
    (hkp : ∀ s ∈ Icc (-U) (-T), 0 ≤ k s ∧ k s ≤ C/|s|)
    (hkNp : ∀ s ∈ Icc (-U) (-T), 0 ≤ kN s ∧ kN s ≤ C/|s|)
    (hdatum : ∀ s ∈ Icc (-U) (-T), |eN s| ≤ C0*|s|^rho) :
    (∫ s in -U..-T, |(k s-kN s)*eN s|) ≤ C*C0/rho*U^rho := by
  apply strip2B_incomingMajorantIntegral hT hTU hrho (mul_nonneg hC hC0)
    ((hk.sub hkN).mul heN)
  intro s hs
  have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
  have hdiff : |k s-kN s| ≤ C/|s| := by
    apply abs_le.mpr
    constructor <;> linarith [(hkp s hs).1,(hkp s hs).2,(hkNp s hs).1,(hkNp s hs).2]
  calc
    _ = |k s-kN s| *|eN s| := abs_mul _ _
    _ ≤ (C/|s|)*(C0*|s|^rho) := mul_le_mul hdiff (hdatum s hs)
      (abs_nonneg _) (by positivity)
    _ = C*C0*|s|^(rho-1) := by
      rw [Real.rpow_sub hS,Real.rpow_one]
      ring

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e), quadratic row):
the complete difference of exponential remainders has integral at
most C M^2 U^(2z)/z. The common positive power z=rho-eta is
retained, so its margin over the bootstrap target is exactly z. -/
theorem strip2B_A3QuadraticIntegral {T U z C M : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hz : 0 < z) (hC : 0 ≤ C)
    {k kN e eN : ℝ → ℝ}
    (hk : ContinuousOn k (Icc (-U) (-T)))
    (hkN : ContinuousOn kN (Icc (-U) (-T)))
    (he : ContinuousOn e (Icc (-U) (-T)))
    (heN : ContinuousOn eN (Icc (-U) (-T)))
    (hkp : ∀ s ∈ Icc (-U) (-T), 0 ≤ k s ∧ k s ≤ C/|s|)
    (hkNp : ∀ s ∈ Icc (-U) (-T), 0 ≤ kN s ∧ kN s ≤ C/|s|)
    (heb : ∀ s ∈ Icc (-U) (-T), |e s| ≤ 1 ∧ |e s| ≤ M*|s|^z)
    (heNb : ∀ s ∈ Icc (-U) (-T), |eN s| ≤ 1 ∧ |eN s| ≤ M*|s|^z) :
    (∫ s in -U..-T,
      |k s*(Real.exp (e s)-1-e s)-kN s*(Real.exp (eN s)-1-eN s)|) ≤
      C*M^2/z*U^(2*z) := by
  have hcont : ContinuousOn
      (fun s => k s*(Real.exp (e s)-1-e s)-kN s*(Real.exp (eN s)-1-eN s))
      (Icc (-U) (-T)) := (hk.mul (((Real.continuous_exp.comp_continuousOn he).sub
    continuousOn_const).sub he)).sub
      (hkN.mul (((Real.continuous_exp.comp_continuousOn heN).sub continuousOn_const).sub heN))
  have hbound : ∀ s ∈ Icc (-U) (-T),
      |k s*(Real.exp (e s)-1-e s)-kN s*(Real.exp (eN s)-1-eN s)| ≤
        (2*C*M^2)*|s|^(2*z-1) := by
    intro s hs
    have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
    have hone (K E : ℝ) (hK : 0 ≤ K ∧ K ≤ C/|s|)
        (hE : |E| ≤ 1 ∧ |E| ≤ M*|s|^z) :
        |K*(Real.exp E-1-E)| ≤ C*M^2*|s|^(2*z-1) := by
      have he2 : E^2 ≤ M^2*(|s|^z)^2 := by
        have hh := (sq_le_sq₀ (abs_nonneg E) ((abs_nonneg E).trans hE.2)).mpr hE.2
        simpa only [sq_abs,mul_pow] using hh
      calc
        _ = K*|Real.exp E-1-E| := by rw [abs_mul,abs_of_nonneg hK.1]
        _ ≤ K*(M^2*(|s|^z)^2) := mul_le_mul_of_nonneg_left
          ((Real.abs_exp_sub_one_sub_id_le hE.1).trans he2) hK.1
        _ ≤ (C/|s|)*(M^2*(|s|^z)^2) :=
          mul_le_mul_of_nonneg_right hK.2 (by positivity)
        _ = C*M^2*|s|^(2*z-1) := by
          rw [Real.rpow_sub hS,Real.rpow_one,← Real.rpow_mul_natCast hS.le]
          norm_num only [Nat.cast_ofNat]
          rw [show z*(2 : ℝ) = 2*z by ring]
          ring
    have h0 := hone (k s) (e s) (hkp s hs) (heb s hs)
    have h1 := hone (kN s) (eN s) (hkNp s hs) (heNb s hs)
    exact (abs_sub _ _).trans (by linarith [h0,h1])
  have h := strip2B_incomingMajorantIntegral hT hTU (by linarith : 0 < 2*z)
    (show 0 ≤ 2*C*M^2 by positivity) hcont hbound
  convert h using 1
  field_simp

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e), radius row):
the two actual radius errors in the A3 forcing contribute the uniform
power U^(a+1). The pointwise comparison uses gamma <= C U^(-2)
and the Z0 radius error, retaining both the bulk and incoming edge. -/
theorem strip2B_A3RadiusIntegral {T U a C : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (ha : -1 < a) (hC : 0 ≤ C)
    {g gN r rN : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-U) (-T)))
    (hgN : ContinuousOn gN (Icc (-U) (-T)))
    (hr : ContinuousOn r (Icc (-U) (-T)))
    (hrN : ContinuousOn rN (Icc (-U) (-T)))
    (hgp : ∀ s ∈ Icc (-U) (-T), 0 ≤ g s ∧ g s ≤ C*|s|^(-2 : ℝ))
    (hgNp : ∀ s ∈ Icc (-U) (-T), 0 ≤ gN s ∧ gN s ≤ C*|s|^(-2 : ℝ))
    (hR : ∀ s ∈ Icc (-U) (-T), |r s-|s|/2| ≤ C*|s|^(a+2))
    (hRN : ∀ s ∈ Icc (-U) (-T), |rN s-|s|/2| ≤ C*|s|^(a+2)) :
    (∫ s in -U..-T, |g s*(r s-|s|/2)-gN s*(rN s-|s|/2)|) ≤
      2*C^2/(a+1)*U^(a+1) := by
  have hcont : ContinuousOn
      (fun s => g s*(r s-|s|/2)-gN s*(rN s-|s|/2)) (Icc (-U) (-T)) :=
    (hg.mul (hr.sub (continuous_abs.continuousOn.div_const 2))).sub
      (hgN.mul (hrN.sub (continuous_abs.continuousOn.div_const 2)))
  apply strip2B_incomingMajorantIntegral hT hTU (by linarith : 0 < a+1)
    (show 0 ≤ 2*C^2 by positivity) hcont
  intro s hs
  have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
  have hone (G R : ℝ) (hG : 0 ≤ G ∧ G ≤ C*|s|^(-2 : ℝ))
      (hR : |R-|s|/2| ≤ C*|s|^(a+2)) :
      |G*(R-|s|/2)| ≤ C^2*|s|^a := by
    calc
      _ = G*|R-|s|/2| := by rw [abs_mul,abs_of_nonneg hG.1]
      _ ≤ (C*|s|^(-2 : ℝ))*(C*|s|^(a+2)) :=
        mul_le_mul hG.2 hR (abs_nonneg _) (by positivity)
      _ = C^2*(|s|^(-2 : ℝ)*|s|^(a+2)) := by ring
      _ = C^2*|s|^a := by rw [← Real.rpow_add hS,show (-2 : ℝ)+(a+2) = a by ring]
  have h0 := hone (g s) (r s) (hgp s hs) (hR s hs)
  have h1 := hone (gN s) (rN s) (hgNp s hs) (hRN s hs)
  rw [show a+1-1 = a by ring]
  exact (abs_sub _ _).trans (by linarith [h0,h1])

end CriticalCollapse.RrChainC
