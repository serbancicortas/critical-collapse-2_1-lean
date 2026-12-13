module

public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- Graph node GARF-EIGHT (GARF-CLOSE Scope L41-L57): the paper's negative
half-integer weights are inverse natural powers of the positive square roots. -/
theorem garfEight_halfPower (x : ℝ) (hx : x ≤ 0) (n : ℕ) :
    |x|^(-(n:ℝ)/2) = (Real.sqrt (-x)^n)⁻¹ := by
  rw [abs_of_nonpos hx, Real.rpow_div_two_eq_sqrt _ (neg_nonneg.2 hx),
    Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_natCast]

/-- Graph node GARF-EIGHT (GARF-CLOSE Scope L41-L57): the product-coordinate
weights are exactly the product of the corresponding square-root weights. -/
theorem garfEight_productPower {p : ℝ × ℝ} (hp : p ∈ D0) (n : ℕ) :
    |p.1*p.2|^(-(n:ℝ)/2) = ((a p)^n*(b p)^n)⁻¹ := by
  have hu : p.1 ≤ 0 := le_trans hp.1 hp.2.le
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    garfEight_halfPower p.1 hu n, garfEight_halfPower p.2 hp.2.le n]
  simp only [a, b, mul_inv_rev, mul_comm]

/-- GARF-CLOSE Scope L41-L57: the eight source derivative estimates with scalar
coefficient C and lapse coefficient S. The first six retain the sharper factors
1,1,1/2,1/2,1/4,3/4, and all derivatives are frozen within-domain partials. -/
def WeightedBounds (c C S : ℝ) (p : ℝ × ℝ) : Prop :=
    |partialU D0 (phi c) p| ≤ C * |p.1|^(-1:ℝ) ∧
    |partialV D0 (phi c) p| ≤ C * |p.1*p.2|^(-(1:ℝ)/2) ∧
    |partialU D0 (partialV D0 (phi c)) p| ≤
      (C/2) * (|p.1|^(-(3:ℝ)/2) * |p.2|^(-(1:ℝ)/2)) ∧
    |partialV D0 (partialV D0 (phi c)) p| ≤
      (C/2) * (|p.1|^(-(1:ℝ)/2) * |p.2|^(-(3:ℝ)/2)) ∧
    |partialU D0 (partialV D0 (partialV D0 (phi c))) p| ≤
      (C/4) * |p.1*p.2|^(-(3:ℝ)/2) ∧
    |partialV D0 (partialV D0 (partialV D0 (phi c))) p| ≤
      (3*C/4) * (|p.1|^(-(1:ℝ)/2) * |p.2|^(-(5:ℝ)/2)) ∧
    |partialV D0 (fun q => Real.log (lapse c q)) p| ≤ S * |p.2|^(-1:ℝ) ∧
    |partialV D0 (partialV D0 (fun q => Real.log (lapse c q))) p| ≤
      S * |p.2|^(-2:ℝ)

end CriticalCollapse.GarfEight
