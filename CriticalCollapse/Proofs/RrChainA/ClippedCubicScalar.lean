module

public import CriticalCollapse.Proofs.Ria279.FifthScalar
public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Ria279 Ri211

/-- The K4b cubic scalar bound follows from the outgoing portion of the
improved clipped energy and the exact zero centre value. -/
theorem r63b4_cubicScalarOfClippedEnergy {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {u v seam R C Z : ℝ} (huv : u ≤ v) (hus : u ≤ seam) (hR : 0 ≤ R) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : f (u,u) = 0)
    (hgap : v-u ≤ 4*R)
    (hE : clippedEnergy7 D f u v seam ≤ 256*C^2*R^5*Z^2) :
    |f (u,v)| ≤ 32*C*R^3*Z := by
  have hc : ContinuousOn (fun t => partialV D f (u,t)) (Icc u v) :=
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn).comp (by fun_prop) hseg
  have hi := Energy2.integral_partialV_segment hD (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hs := interval_schwarz huv (f := fun _ => (1:ℝ))
    (g := fun t => partialV D f (u,t)) continuousOn_const hc
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  rw [hi] at hs
  have hflux : (∫ t in u..v, (partialV D f (u,t))^2) ≤ clippedEnergy7 D f u v seam := by
    have hn : 0 ≤ ∫ t in u..min v seam, (partialU D f (t,v))^2 :=
      intervalIntegral.integral_nonneg (le_min huv hus) (fun _ _ => sq_nonneg _)
    dsimp only [clippedEnergy7]
    linarith only [hn]
  have hh := mul_le_mul_of_nonneg_left (hflux.trans hE) (sub_nonneg.mpr huv)
  have hh' := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 256*C^2*R^5*Z^2 by positivity)
  have hn : 0 ≤ 32*C*R^3*Z := by positivity
  have he : (32*C*R^3*Z)^2 = 4*R*(256*C^2*R^5*Z^2) := by ring
  nlinarith only [hs,hh,hh',hn,he,sq_abs (f (u,v)),abs_nonneg (f (u,v))]

end CriticalCollapse.RrChainA
