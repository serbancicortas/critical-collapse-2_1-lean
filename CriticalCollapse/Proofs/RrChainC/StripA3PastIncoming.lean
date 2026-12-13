module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastMajorants

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e2)): the local
approximate-u/error-V product uses the dissipation only on the
available rectangle; its singular-volume majorant retains the width. -/
theorem strip2B_A3IncomingPastScalarMixed {T U W V rho K M d C : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 ≤ W)
    (hrho : 0 < rho) (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hwidth : W ≤ K*T^rho) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hfb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, |f z| ≤ C*|z.1|^(-1 : ℝ))
    (hD : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M*U^d) :
    (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (C^2*(2*K/rho)*M)*U^(d/2+rho/4) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ 0 := neg_nonpos.mpr hW
  have hU : 0 < U := hT.trans_le hTU
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
  have hc (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) R :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun z hz => Or.inl (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hsub : Icc (-U) (-T) ×ˢ Icc (-W) V ⊆ R :=
    prod_mono Subset.rfl (Icc_subset_Icc_right hV.2)
  have hleft := ((hc 1).mono hsub).mul (hf.pow 2)
  have hright := (hc (-1)).const_mul (C^2)
  have hfirst : (∫ s in -U..-T, ∫ t in -W..V, |s| *f (s,t)^2) ≤
      C^2*(2*K/rho)*U^(rho/2) := by
    have hmono := strip2B_pastRectangleMajorant hab hV hleft hright
      (fun p _ => by positivity) (fun p hp => by
        rcases p with ⟨s,t⟩
        obtain ⟨hs,ht⟩ := hp
        change |s|^(1 : ℝ)*f (s,t)^2 ≤ C^2*|s|^(-1 : ℝ)
        rw [Real.rpow_one]
        have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
        have hb := (sq_le_sq₀ (abs_nonneg (f (s,t))) (by positivity)).mpr (hfb (s,t) ⟨hs,ht⟩)
        simp only [sq_abs,mul_pow] at hb
        have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
        have he : |s| *(C^2*(|s|^(-1 : ℝ))^2) = C^2*|s|^(-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          field_simp
        simpa only [he] using hh)
    have he : (∫ s in -U..-T, ∫ t in -W..0, C^2*|s|^(-1 : ℝ)) =
        C^2*(W*(∫ s in -U..-T, |s|^(-1 : ℝ))) := by
      simp only [intervalIntegral.integral_const,smul_eq_mul,zero_sub,neg_neg]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      ring
    simp only [Real.rpow_one] at hmono
    rw [he] at hmono
    exact hmono.trans (by
      have hh := mul_le_mul_of_nonneg_left
        (strip2B_widthInverseIntegral hT hTU hU1 hrho hK hwidth) (sq_nonneg C)
      nlinarith only [hh])
  have hh := strip2B_weightedMixedIntegral (a := 1) hab (neg_neg_of_pos hT) hV.1 hf hg
  simp only [Real.rpow_one] at hh
  have hb := mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hD)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine hh.trans (hb.trans_eq ?_)
  rw [← Real.sqrt_mul (show 0 ≤ C^2*(2*K/rho)*U^(rho/2) by positivity)]
  have he : (C^2*(2*K/rho)*U^(rho/2))*(M*U^d) =
      (C^2*(2*K/rho)*M)*U^(rho/2+d) := by rw [Real.rpow_add hU]; ring
  have hroot : Real.sqrt (U^(rho/2+d)) = U^(d/2+rho/4) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [he,Real.sqrt_mul (show 0 ≤ C^2*(2*K/rho)*M by positivity),hroot]

end CriticalCollapse.RrChainC
