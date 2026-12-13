module

public import CriticalCollapse.Proofs.Rij276.C0

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191 Ri211

/-- Graph node C2PHI-E, E2a (C2PHI-I L219–222): the exact fifth-order
energy estimate gives |f|<=32*C0*r^3*Z by the actual outgoing null
segment and Cauchy--Schwarz. This intermediate consumes only E1 and the
geometric comparison; no first-derivative estimate is assumed. -/
theorem c2phiE_cubicScalar_of_energy {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {u v R C Z : ℝ} (huv : u ≤ v) (hR : 0 ≤ R) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : f (u,u) = 0)
    (hgap : v-u ≤ 4*R)
    (hE : energy D f (u,v) ≤ 256*C^2*R^5*Z^2) :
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
  have hflux : (∫ t in u..v, (partialV D f (u,t))^2) ≤ energy D f (u,v) := by
    have hn : 0 ≤ ∫ t in u..v, (partialU D f (t,v))^2 :=
      intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
    dsimp only [energy]
    linarith only [hn]
  have hh := mul_le_mul_of_nonneg_left (hflux.trans hE) (sub_nonneg.mpr huv)
  have hh' := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 256*C^2*R^5*Z^2 by positivity)
  have hn : 0 ≤ 32*C*R^3*Z := by positivity
  have he : (32*C*R^3*Z)^2 = 4*R*(256*C^2*R^5*Z^2) := by ring
  nlinarith only [hs,hh,hh',hn,he,sq_abs (f (u,v)),abs_nonneg (f (u,v))]

end CriticalCollapse.Ria279
