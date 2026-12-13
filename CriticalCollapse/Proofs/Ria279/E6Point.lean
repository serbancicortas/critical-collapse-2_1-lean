module

public import CriticalCollapse.Proofs.Ria279.E6Algebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node C2PHI-MAIN, E6 (C2PHI-I L335–369):
the weighted product bound in radius coordinates, with both minima
and the actual within-domain third derivative. -/
theorem c2phiMain_weightedThird_pointwise {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {U V X Z A M J H : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hp : p ∈ D) (hR : 0 < r p)
    (hU : 0 ≤ U) (hV : 0 < V) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hH : 0 ≤ H)
    (hZT : Z ≤ X/V) (hs1 : (r p)^2*X ≤ 1) (hs2 : r p*U*Z*V ≤ 1)
    (ht : |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤ H*Real.sqrt (r p)*X/V)
    (hf1 : |f p| ≤ A*(r p)^3*Z) (hf2 : |f p| ≤ A*(r p)^2*Z*V)
    (ha : |partialV D f p| ≤ A*(r p)^2*Z)
    (hb1 : |partialU D f p| ≤ A*(r p)^2*Z) (hb2 : |partialU D f p| ≤ A*r p*Z*V)
    (hab : |partialU D (partialV D f) p| ≤ A*r p*Z)
    (hrv : |partialV D r p| ≤ 1) (hru : |partialU D r p| ≤ 1)
    (hruv : |partialU D (partialV D r) p| ≤ M*r p*X)
    (hrvv : |partialV D (partialV D r) p| ≤ J*r p*X*U/V)
    (hruvv : |partialU D (partialV D (partialV D r)) p| ≤ J*X*U/V) :
    |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      (H+4*A+2*M*A+3*J*A)*Real.sqrt (r p)*X/V := by
  let S := Real.sqrt (r p)
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hsq : S^2 = r p := Real.sq_sqrt hR.le
  have h4 : S^4 = (r p)^2 := by calc
    _ = (S^2)^2 := by ring
    _ = _ := by rw [hsq]
  have h6 : S^6 = (r p)^3 := by calc
    _ = (S^2)^3 := by ring
    _ = _ := by rw [hsq]
  exact c2phiMain_weightedThird_bound (S := S) hS hU hV hX hZ hA hM hJ hH hZT
    (by simpa only [h4] using hs1) (by simpa only [hsq] using hs2) ht
    (by simpa only [h6] using hf1) (by simpa only [h4] using hf2)
    (by simpa only [h4] using ha) (by simpa only [h4] using hb1)
    (by simpa only [hsq] using hb2) (by simpa only [hsq] using hab) hrv hru
    (by simpa only [hsq] using hruv) (by simpa only [hsq] using hrvv) hruvv
    (c2phiMain_weightedThird_formula hD hr hf hp hR)

end CriticalCollapse.Ria279
