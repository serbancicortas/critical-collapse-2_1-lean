module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe

/-- Graph node RR-F1-H (RR-F1-DOWNSTREAM L7–26): differentiating the actual
background anomaly on the closed cone gives h1, using frozen partialV. -/
theorem rrF1H_firstDerivative {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) {v : ℝ} (hv : v ∈ Icc a b) :
    HasDerivWithinAt
      (fun w => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,w)))
      (eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,v) /
        partialV D.domain D.radius (a,v))) (Icc a b) v := by
  have hdr : ContDiffOn ℝ 1 (partialV D.domain D.radius) D.domain :=
    DoubleNull.contDiffOn_partialV (D.solution.2.2.2.1.of_le (by norm_num)) D.solution.2.1
  have h := trace_hasDerivWithinAt D.cone
    (hdr.differentiableOn (by norm_num) (a,v) (D.cone v hv))
  have hd : partialV D.domain D.radius (a,v) ≠ 0 := (D.dRadius_pos v hv).ne'
  convert ((h.const_mul 2).log (mul_ne_zero (by norm_num) hd)).const_mul (eps*(2-eps)) using 1
  congr 1
  field_simp

/-- Graph node RR-F1-H (RR-F1-DOWNSTREAM L16–18): differentiating the exact
first anomaly gives h2 on the closed cone. No epsilon-lapse estimate is used. -/
theorem rrF1H_secondDerivative {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) {v : ℝ} (hv : v ∈ Icc a b) :
    HasDerivWithinAt
      (fun w => eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,w) /
        partialV D.domain D.radius (a,w)))
      (eps*(2-eps)*(partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v) /
        partialV D.domain D.radius (a,v) -
        (partialV D.domain (partialV D.domain D.radius) (a,v) /
          partialV D.domain D.radius (a,v))^2)) (Icc a b) v := by
  have hr3 : ContDiffOn ℝ 3 D.radius D.domain := D.solution.2.2.2.1.of_le (by norm_num)
  have hd2 : ContDiffOn ℝ 2 (partialV D.domain D.radius) D.domain :=
    DoubleNull.contDiffOn_partialV hr3 D.solution.2.1
  have hd1 : ContDiffOn ℝ 1 (partialV D.domain D.radius) D.domain :=
    hd2.of_le (by norm_num)
  have hdd1 : ContDiffOn ℝ 1 (partialV D.domain (partialV D.domain D.radius)) D.domain :=
    DoubleNull.contDiffOn_partialV hd2 D.solution.2.1
  have h := trace_hasDerivWithinAt D.cone
    (hd1.differentiableOn (by norm_num) (a,v) (D.cone v hv))
  have hh := trace_hasDerivWithinAt D.cone
    (hdd1.differentiableOn (by norm_num) (a,v) (D.cone v hv))
  have hd : partialV D.domain D.radius (a,v) ≠ 0 := (D.dRadius_pos v hv).ne'
  convert (hh.div h hd).const_mul (eps*(2-eps)) using 1
  congr 1
  field_simp

/-- Graph node RR-F1-H, H0 (RR-F1-DOWNSTREAM L14): the background radius
error controls the logarithmic anomaly with the explicit coefficient eight. -/
theorem rrF1H_zeroBound {eps d C weight : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hd0 : (1/4 : ℝ) ≤ d) (hd1 : d ≤ 3/4)
    (herr : |d-1/2| ≤ C*weight) :
    |eps*(2-eps)*Real.log (2*d)| ≤ 8*C*eps*weight := by
  have hlog : |Real.log (2*d)| ≤ 4*|d-1/2| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.log) (f' := fun x : ℝ => x⁻¹) (C := 2)
      (fun x (hx : x ∈ Icc (1/2 : ℝ) (3/2)) =>
        (Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)).hasDerivWithinAt)
      (fun x (hx : x ∈ Icc (1/2 : ℝ) (3/2)) => by
        rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith [hx.1]))]
        exact (inv_le_comm₀ (by linarith [hx.1]) (by norm_num)).2 (by norm_num; linarith [hx.1]))
      (convex_Icc (1/2 : ℝ) (3/2))
      (show (1 : ℝ) ∈ Icc (1/2 : ℝ) (3/2) by norm_num)
      (show 2*d ∈ Icc (1/2 : ℝ) (3/2) by constructor <;> linarith)
    have habs : |2*d-1| = 2*|d-1/2| := by
      rw [show 2*d-1 = 2*(d-1/2) by ring,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [Real.norm_eq_abs,Real.log_one,sub_zero,habs] at h
    linarith only [h]
  have hs0 : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith)
  have hs1 : eps*(2-eps) ≤ 2*eps := by nlinarith [sq_nonneg eps]
  rw [abs_mul,abs_of_nonneg hs0]
  have h := mul_le_mul hs1 (hlog.trans (mul_le_mul_of_nonneg_left herr (by norm_num)))
    (abs_nonneg _) (by positivity : 0 ≤ 2*eps)
  nlinarith only [h]

/-- Graph node RR-F1-H, H1/H-low algebra (RR-F1-DOWNSTREAM L15,L20):
the positive coefficient is at most 2 epsilon and at least epsilon; the
background derivative interval supplies both signed and unsigned bounds. -/
theorem rrF1H_firstBounds {eps d r2 B A : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hd0 : (1/4 : ℝ) ≤ d) (hd1 : d ≤ 3/4)
    (hupper : |r2| ≤ B) (hA : 0 ≤ A) (hlower : A ≤ r2) :
    |eps*(2-eps)*(r2/d)| ≤ 8*eps*B ∧
    (4/3 : ℝ)*eps*A ≤ eps*(2-eps)*(r2/d) := by
  have hd : 0 < d := by linarith
  have hs0 : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith)
  have hs1 : eps*(2-eps) ≤ 2*eps := by nlinarith [sq_nonneg eps]
  have hslo : eps ≤ eps*(2-eps) := by nlinarith
  have hq : |r2/d| ≤ 4*B := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have hB : 0 ≤ B := (abs_nonneg r2).trans hupper
    nlinarith [mul_nonneg hB (show 0 ≤ d-1/4 by linarith)]
  have hqlo : (4/3 : ℝ)*A ≤ r2/d := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hA (show 0 ≤ 3/4-d by linarith)]
  constructor
  · rw [abs_mul,abs_of_nonneg hs0]
    have h := mul_le_mul hs1 hq (abs_nonneg _) (by positivity : 0 ≤ 2*eps)
    nlinarith only [h]
  · have h := mul_le_mul hslo hqlo (by positivity : 0 ≤ (4/3 : ℝ)*A) hs0
    nlinarith only [h]

/-- Graph node RR-F1-H, H2 algebra (RR-F1-DOWNSTREAM L16–18): retaining
both the cubic-radius and square terms gives the exact source majorant. -/
theorem rrF1H_secondBound {eps d r2 r3 : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hd0 : (1/4 : ℝ) ≤ d) :
    |eps*(2-eps)*(r3/d-(r2/d)^2)| ≤ 8*eps*|r3|+32*eps*|r2|^2 := by
  have hd : 0 < d := by linarith
  have hdiv (x : ℝ) : |x/d| ≤ 4*|x| := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    nlinarith [mul_nonneg (abs_nonneg x) (show 0 ≤ d-1/4 by linarith)]
  have hsq : (r2/d)^2 ≤ 16*|r2|^2 := by
    have h := hdiv r2
    have hh := (sq_le_sq₀ (abs_nonneg (r2/d)) (by positivity : 0 ≤ 4*|r2|)).2 h
    simpa only [sq_abs,mul_pow,show (4 : ℝ)^2 = 16 by norm_num] using hh
  have htri := abs_sub_le (r3/d) (0 : ℝ) ((r2/d)^2)
  simp only [sub_zero,zero_sub,abs_neg] at htri
  rw [abs_of_nonneg (sq_nonneg (r2/d))] at htri
  have hinside : |r3/d-(r2/d)^2| ≤ 4*|r3|+16*|r2|^2 := by
    linarith [hdiv r3]
  have hs0 : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith)
  have hs1 : eps*(2-eps) ≤ 2*eps := by nlinarith [sq_nonneg eps]
  rw [abs_mul,abs_of_nonneg hs0]
  have h := mul_le_mul hs1 hinside (abs_nonneg _) (by positivity : 0 ≤ 2*eps)
  nlinarith only [h]

end CriticalCollapse.RrChainA
