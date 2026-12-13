module

public import CriticalCollapse.Proofs.RrChainB.UniformEnergy

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph node RR-63-DC2-I2, first I3 clause (RR-63D-C2 §2.6):
the improved energy gives the exact cubic radius gain in the scalar
difference, including the degenerate centre interval. -/
theorem rr63Dc2I2_cubicC0 {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {u v uE R Z C eps theta : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hC : 0 ≤ C) (he : 0 ≤ eps) (ht : 0 < theta)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : f (u,u) = 0)
    (hgap : v-u ≤ 4*R)
    (hE : deltaEnergy D f uE (u,v) ≤ C*eps^2*theta⁻¹^2*R^5*Z^2) :
    |f (u,v)| ≤ 2*Real.sqrt C*eps*theta⁻¹*R^3*Z := by
  have hc : ContinuousOn (fun t => partialV D f (u,t)) (Icc u v) :=
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn).comp (by fun_prop) hseg
  have hi := Energy2.integral_partialV_segment hD (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hs := Ri211.interval_schwarz huv (f := fun _ => (1 : ℝ))
    (g := fun t => partialV D f (u,t)) continuousOn_const hc
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  rw [hi] at hs
  have hnon : 0 ≤ ∫ t in u..min v uE, (partialU D f (t,v))^2 :=
    intervalIntegral.integral_nonneg (le_min huv huE) (fun _ _ => sq_nonneg _)
  have hflux : (∫ t in u..v, (partialV D f (u,t))^2) ≤
      C*eps^2*theta⁻¹^2*R^5*Z^2 := by
    dsimp only [deltaEnergy] at hE
    linarith only [hE,hnon]
  have hh := mul_le_mul_of_nonneg_left hflux (sub_nonneg.mpr huv)
  have hg := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ C*eps^2*theta⁻¹^2*R^5*Z^2 by positivity)
  have hsq : (2*Real.sqrt C*eps*theta⁻¹*R^3*Z)^2 =
      4*C*eps^2*theta⁻¹^2*R^6*Z^2 := by
    calc
      _ = 4*(Real.sqrt C)^2*eps^2*theta⁻¹^2*R^6*Z^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hC]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity :
    0 ≤ 2*Real.sqrt C*eps*theta⁻¹*R^3*Z)).1
  rw [sq_abs,hsq]
  nlinarith only [hs,hh,hg]

/-- Graph nodes RR-63-DC2-I2/RR-63-DC2, I4b (RR-63D-C2 §2.6):
the mixed scalar estimate follows from the actual wave equation, the
improved first jets and source radius/derivative comparisons. All factors
in its constant are explicit; no mixed-derivative estimate is a premise. -/
theorem rr63Dc2I2_mixedFromFirstJets {r rE M F A B p q CF CA eps theta Z : ℝ}
    (hr : 0 < r) (hcomp : r/3 ≤ rE)
    (hw : 2*rE*M+q*A+p*B = F)
    (hp : |p| ≤ 3/4) (hq : |q| ≤ 3/4)
    (hF : |F| ≤ CF*eps*theta⁻¹*r^2*Z)
    (hA : |A| ≤ CA*eps*theta⁻¹*r^2*Z)
    (hB : |B| ≤ CA*eps*theta⁻¹*r^2*Z) :
    |M| ≤ (3/2)*(CF+(3/2)*CA)*eps*theta⁻¹*r*Z := by
  have hrE : 0 < rE := (div_pos hr (by norm_num : (0 : ℝ) < 3)).trans_le hcomp
  have hqA := mul_le_mul hq hA (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3/4)
  have hpB := mul_le_mul hp hB (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3/4)
  have hM : 2*rE*|M| ≤ (CF+(3/2)*CA)*eps*theta⁻¹*r^2*Z := by
    calc
      _ = |F-q*A-p*B| := by
        rw [show F-q*A-p*B = 2*rE*M by linarith only [hw],abs_mul,
          abs_of_pos (by positivity : 0 < 2*rE)]
      _ ≤ |F|+|q| * |A|+|p| * |B| := by
        have H : |F-q*A-p*B| ≤ |F|+|q*A|+|p*B| := by
          linarith only [abs_sub (F-q*A) (p*B),abs_sub F (q*A)]
        simpa only [abs_mul] using H
      _ ≤ _ := by nlinarith only [hF,hqA,hpB]
  have hm := mul_le_mul_of_nonneg_right hcomp (show 0 ≤ 2*|M| by positivity)
  have H : |M| * r ≤ ((3/2)*(CF+(3/2)*CA)*eps*theta⁻¹*r*Z)*r := by
    nlinarith only [hM,hm]
  exact (mul_le_mul_iff_left₀ hr).mp H

end CriticalCollapse.RrChainB
