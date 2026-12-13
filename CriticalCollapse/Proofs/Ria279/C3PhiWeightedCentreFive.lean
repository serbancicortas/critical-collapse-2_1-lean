module

public import CriticalCollapse.Proofs.Ria279.E6CentreAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt LocRi191 Rij276

/-- Graph node RIB-C3PHI, B23b at Gamma (RI-GAPS-B L309–313):
the second and pure third weighted derivatives vanish at zero radius,
from local cubic scalar bounds on a contained triangle. -/
theorem ribC3phi_weightedThird_centre5 {D : Set (ℝ × ℝ)} {u v A B : ℝ}
    (huv : u < v) {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr0 : ∀ q ∈ centreTriangle u v, 0 ≤ r q)
    (hrB : ∀ q ∈ centreTriangle u v, r q ≤ B)
    (hrv : ∀ q ∈ centreTriangle u v, |partialV D r q| ≤ B)
    (hrvv : ∀ q ∈ centreTriangle u v, |partialV D (partialV D r) q| ≤ B)
    (hfab : ∀ q ∈ centreTriangle u v,
      |f q| ≤ A*(r q)^3 ∧ |partialV D f q| ≤ A*(r q)^2 ∧
        |partialV D (partialV D f) q| ≤ A*r q)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle u v) (hrp : r p = 0) :
    partialV D (partialV D (fun q => Real.sqrt (r q)*f q)) p = 0 ∧
      partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p = 0 := by
  let w := fun q => Real.sqrt (r q)*f q
  have hfzero (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) (hz : r q = 0) : f q = 0 := by
    have hh := (hfab q hq).1
    rw [hz,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at hh
    exact abs_nonpos_iff.mp hh
  have hfirstzero (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) (hz : r q = 0) :
      partialV D w q = 0 := by
    rw [show partialV D w q = _ from sqrtProduct_partialV hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hsub hq) (hfzero q hq),hz,Real.sqrt_zero]
    simp only [zero_mul,mul_zero,div_zero,add_zero]
  have hfirst (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      |partialV D w q| ≤ ((A+B*A/2)*B)*Real.sqrt (r q)*r q := by
    have hqR := hr0 q hq
    rw [show partialV D w q = _ from sqrtProduct_partialV hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hsub hq) (hfzero q hq)]
    have hb := sqrtProduct_expr_bound (b := partialV D f q) (hr0 q hq) (show 0 ≤ A*(r q)^2 by positivity)
      hB (show |f q| ≤ (A*(r q)^2)*r q by nlinarith only [(hfab q hq).1]) (hrv q hq)
    have h1 := mul_le_mul_of_nonneg_left (hfab q hq).2.1 (Real.sqrt_nonneg (r q))
    have h2 := mul_le_mul_of_nonneg_left (hrB q hq)
      (show 0 ≤ (A+B*A/2)*Real.sqrt (r q)*r q by positivity)
    nlinarith only [hb,h1,h2]
  have hsecondzero (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) (hz : r q = 0) :
      partialV D (partialV D w) q = 0 :=
    (weightedHigherCentre_zeroPartials huv hD (hr.of_le (by norm_num)) hsub hr0 hfirst
      hq hz (hfirstzero q hq hz)).2
  have hsecond (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      |partialV D (partialV D w) q| ≤ (A+B*A+B^2*A)*Real.sqrt (r q)*r q := by
    by_cases hz : r q = 0
    · rw [hsecondzero q hq hz,hz,Real.sqrt_zero]
      simp only [abs_zero,mul_zero,le_refl]
    · have hR : 0 < r q := lt_of_le_of_ne (hr0 q hq) (Ne.symm hz)
      rw [show partialV D (partialV D w) q = _ from sqrtProduct_secondV hD hr hf (hsub hq) hR]
      have hsq := Real.sq_sqrt (hr0 q hq)
      have h4 : (Real.sqrt (r q))^4 = (r q)^2 := by
        calc
          _ = ((Real.sqrt (r q))^2)^2 := by ring
          _ = _ := by rw [hsq]
      have h6 : (Real.sqrt (r q))^6 = (r q)^3 := by
        calc
          _ = ((Real.sqrt (r q))^2)^3 := by ring
          _ = _ := by rw [hsq]
      have h3 : (Real.sqrt (r q))^3 = Real.sqrt (r q)*r q := by
        calc
          _ = Real.sqrt (r q)*(Real.sqrt (r q))^2 := by ring
          _ = _ := by rw [hsq]
      have hh := c2phiMain_secondWeighted_bound (Real.sqrt_pos.mpr hR) hA hB
        (by simpa only [hsq] using hrB q hq)
        (by simpa only [h6] using (hfab q hq).1)
        (by simpa only [h4] using (hfab q hq).2.1)
        (by simpa only [hsq] using (hfab q hq).2.2) (hrv q hq) (hrvv q hq)
      simpa only [h3,mul_assoc] using hh
  exact ⟨hsecondzero p hp hrp,
    (weightedHigherCentre_zeroPartials huv hD (hr.of_le (by norm_num)) hsub hr0 hsecond
      hp hrp (hsecondzero p hp hrp)).2⟩

end CriticalCollapse.Ria279
