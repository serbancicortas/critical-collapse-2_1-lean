module

public import CriticalCollapse.Proofs.RiiEps.ProductMajorants

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (review C4): polynomial row 1. -/
private theorem bondi_polynomial_row0 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |(1*(g*r*p*p))| ≤ ((27*C^4))*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(g*r)| ≤ (3*C^2)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -1) hwg hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(g*r*p)| ≤ (9*C^3)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) hm1 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(g*r*p*p)| ≤ (27*C^4)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3) hm2 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |1*(g*r*p*p)| ≤ (27*C^4)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (7 : ℝ) ≤ 20) hm3
    convert two_weight_scale (1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact ht0

/-- Graph node RIIE2-M (review C4): polynomial row 2. -/
private theorem bondi_polynomial_row1 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |(1*(g*r*r*p*p*p*p)+1*(g*p*p)+2*(g*r*p*q))| ≤ ((729*C^7)+(9*C^3)+(54*C^4))*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(g*r)| ≤ (3*C^2)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -1) hwg hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(g*r*r)| ≤ (9*C^3)*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (-1 : ℝ) ≤ -1) hm1 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(g*r*r*p)| ≤ (27*C^4)*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 3) hm2 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm4 : |(g*r*r*p*p)| ≤ (81*C^5)*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 3) hm3 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm5 : |(g*r*r*p*p*p)| ≤ (243*C^6)*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 6) (by norm_num : (1 : ℝ) ≤ 3) hm4 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm6 : |(g*r*r*p*p*p*p)| ≤ (729*C^7)*(U^(-(4 : ℝ))+d*U^(-(12 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 9) (by norm_num : (1 : ℝ) ≤ 3) hm5 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |1*(g*r*r*p*p*p*p)| ≤ (729*C^7)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (12 : ℝ) ≤ 20) hm6
    convert two_weight_scale (1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm7 : |(g*p)| ≤ (3*C^2)*(U^(-(3 : ℝ))+d*U^(-(5 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3) hwg hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm8 : |(g*p*p)| ≤ (9*C^3)*(U^(-(4 : ℝ))+d*U^(-(8 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 5) (by norm_num : (1 : ℝ) ≤ 3) hm7 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |1*(g*p*p)| ≤ (9*C^3)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (8 : ℝ) ≤ 20) hm8
    convert two_weight_scale (1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm9 : |(g*r*p)| ≤ (9*C^3)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) hm1 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm10 : |(g*r*p*q)| ≤ (27*C^4)*(U^(-(4 : ℝ))+d*U^(-(10 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (2 : ℝ) ≤ 6) hm9 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht2 : |2*(g*r*p*q)| ≤ (54*C^4)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (10 : ℝ) ≤ 20) hm10
    convert two_weight_scale (2 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add (two_weight_add ht0 ht1) ht2)

/-- Graph node RIIE2-M (review C4): polynomial row 3. -/
private theorem bondi_polynomial_row2 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |(1*(g*r*r*r*p*p*p*p*p*p)+3*(g*r*p*p*p*p)+6*(g*r*r*p*p*p*q)+4*(g*p*q)+2*(g*r*q*q)+2*(g*r*p*z))| ≤ ((19683*C^10)+(729*C^6)+(4374*C^7)+(36*C^3)+(54*C^4)+(54*C^4))*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(g*r)| ≤ (3*C^2)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -1) hwg hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(g*r*r)| ≤ (9*C^3)*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (-1 : ℝ) ≤ -1) hm1 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(g*r*r*r)| ≤ (27*C^4)*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (-1 : ℝ) ≤ -1) hm2 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm4 : |(g*r*r*r*p)| ≤ (81*C^5)*(U^(-(0 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (-1 : ℝ) ≤ -1) (by norm_num : (1 : ℝ) ≤ 3) hm3 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm5 : |(g*r*r*r*p*p)| ≤ (243*C^6)*(U^(-(1 : ℝ))+d*U^(-(5 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3) hm4 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm6 : |(g*r*r*r*p*p*p)| ≤ (729*C^7)*(U^(-(2 : ℝ))+d*U^(-(8 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (1 : ℝ) ≤ 3) hm5 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm7 : |(g*r*r*r*p*p*p*p)| ≤ (2187*C^8)*(U^(-(3 : ℝ))+d*U^(-(11 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 8) (by norm_num : (1 : ℝ) ≤ 3) hm6 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm8 : |(g*r*r*r*p*p*p*p*p)| ≤ (6561*C^9)*(U^(-(4 : ℝ))+d*U^(-(14 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 11) (by norm_num : (1 : ℝ) ≤ 3) hm7 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm9 : |(g*r*r*r*p*p*p*p*p*p)| ≤ (19683*C^10)*(U^(-(5 : ℝ))+d*U^(-(17 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (4 : ℝ) ≤ 14) (by norm_num : (1 : ℝ) ≤ 3) hm8 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |1*(g*r*r*r*p*p*p*p*p*p)| ≤ (19683*C^10)*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (17 : ℝ) ≤ 20) hm9
    convert two_weight_scale (1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm10 : |(g*r*p)| ≤ (9*C^3)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) hm1 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm11 : |(g*r*p*p)| ≤ (27*C^4)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3) hm10 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm12 : |(g*r*p*p*p)| ≤ (81*C^5)*(U^(-(4 : ℝ))+d*U^(-(10 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 7) (by norm_num : (1 : ℝ) ≤ 3) hm11 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm13 : |(g*r*p*p*p*p)| ≤ (243*C^6)*(U^(-(5 : ℝ))+d*U^(-(13 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (4 : ℝ) ≤ 10) (by norm_num : (1 : ℝ) ≤ 3) hm12 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |3*(g*r*p*p*p*p)| ≤ (729*C^6)*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (13 : ℝ) ≤ 20) hm13
    convert two_weight_scale (3 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm14 : |(g*r*r*p)| ≤ (27*C^4)*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 3) hm2 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm15 : |(g*r*r*p*p)| ≤ (81*C^5)*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 3) hm14 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm16 : |(g*r*r*p*p*p)| ≤ (243*C^6)*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 6) (by norm_num : (1 : ℝ) ≤ 3) hm15 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm17 : |(g*r*r*p*p*p*q)| ≤ (729*C^7)*(U^(-(5 : ℝ))+d*U^(-(15 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 9) (by norm_num : (2 : ℝ) ≤ 6) hm16 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht2 : |6*(g*r*r*p*p*p*q)| ≤ (4374*C^7)*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (15 : ℝ) ≤ 20) hm17
    convert two_weight_scale (6 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm18 : |(g*p)| ≤ (3*C^2)*(U^(-(3 : ℝ))+d*U^(-(5 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3) hwg hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm19 : |(g*p*q)| ≤ (9*C^3)*(U^(-(5 : ℝ))+d*U^(-(11 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 5) (by norm_num : (2 : ℝ) ≤ 6) hm18 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht3 : |4*(g*p*q)| ≤ (36*C^3)*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (11 : ℝ) ≤ 20) hm19
    convert two_weight_scale (4 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm20 : |(g*r*q)| ≤ (9*C^3)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (2 : ℝ) ≤ 6) hm1 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have hm21 : |(g*r*q*q)| ≤ (27*C^4)*(U^(-(5 : ℝ))+d*U^(-(13 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 7) (by norm_num : (2 : ℝ) ≤ 6) hm20 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht4 : |2*(g*r*q*q)| ≤ (54*C^4)*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (13 : ℝ) ≤ 20) hm21
    convert two_weight_scale (2 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm22 : |(g*r*p*z)| ≤ (27*C^4)*(U^(-(5 : ℝ))+d*U^(-(13 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (3 : ℝ) ≤ 9) hm10 hwz using 1 <;> norm_num <;> ring_nf <;> simp
  have ht5 : |2*(g*r*p*z)| ≤ (54*C^4)*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (13 : ℝ) ≤ 20) hm22
    convert two_weight_scale (2 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add (two_weight_add (two_weight_add (two_weight_add (two_weight_add ht0 ht1) ht2) ht3) ht4) ht5)

/-- Graph node RIIE2-M (review C4): polynomial row 4. -/
private theorem bondi_polynomial_row3 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |(-1*(L*g*r))| ≤ ((9*C^3))*(U^(-(1 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(L*g)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (2 : ℝ) ≤ 2) hwL hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(L*g*r)| ≤ (9*C^3)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -1) hm1 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |-1*(L*g*r)| ≤ (9*C^3)*(U^(-(1 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (1 : ℝ) ≤ 20) hm2
    convert two_weight_scale (-1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact ht0

/-- Graph node RIIE2-M (review C4): polynomial row 5. -/
private theorem bondi_polynomial_row4 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |(-1*(L*g)+-1*(L*r*g*r*p*p))| ≤ ((3*C^2)+(243*C^6))*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(L*g)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (2 : ℝ) ≤ 2) hwL hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |-1*(L*g)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (2 : ℝ) ≤ 20) hm1
    convert two_weight_scale (-1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(L*r)| ≤ (3*C^2)*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (-1 : ℝ) ≤ -1) hwL hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(L*r*g)| ≤ (9*C^3)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (-1 : ℝ) ≤ -1) (by norm_num : (2 : ℝ) ≤ 2) hm2 hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have hm4 : |(L*r*g*r)| ≤ (27*C^4)*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (-1 : ℝ) ≤ -1) hm3 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm5 : |(L*r*g*r*p)| ≤ (81*C^5)*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 3) hm4 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm6 : |(L*r*g*r*p*p)| ≤ (243*C^6)*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 3) hm5 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |-1*(L*r*g*r*p*p)| ≤ (243*C^6)*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (6 : ℝ) ≤ 20) hm6
    convert two_weight_scale (-1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add ht0 ht1)

/-- Graph node RIIE2-M (review C4): polynomial row 6. -/
private theorem bondi_polynomial_row5 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |(-2*(L*g*r*p*p)+-1*(L*r*g*r*r*p*p*p*p)+-1*(L*r*g*p*p)+-2*(L*r*g*r*p*q))| ≤ ((162*C^5)+(6561*C^9)+(81*C^5)+(486*C^6))*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(L*g)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (2 : ℝ) ≤ 2) hwL hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(L*g*r)| ≤ (9*C^3)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -1) hm1 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(L*g*r*p)| ≤ (27*C^4)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) hm2 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm4 : |(L*g*r*p*p)| ≤ (81*C^5)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3) hm3 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |-2*(L*g*r*p*p)| ≤ (162*C^5)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (7 : ℝ) ≤ 20) hm4
    convert two_weight_scale (-2 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm5 : |(L*r)| ≤ (3*C^2)*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (-1 : ℝ) ≤ -1) hwL hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm6 : |(L*r*g)| ≤ (9*C^3)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (-1 : ℝ) ≤ -1) (by norm_num : (2 : ℝ) ≤ 2) hm5 hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have hm7 : |(L*r*g*r)| ≤ (27*C^4)*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (-1 : ℝ) ≤ -1) hm6 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm8 : |(L*r*g*r*r)| ≤ (81*C^5)*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (-1 : ℝ) ≤ -1) hm7 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm9 : |(L*r*g*r*r*p)| ≤ (243*C^6)*(U^(-(0 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (-1 : ℝ) ≤ -1) (by norm_num : (1 : ℝ) ≤ 3) hm8 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm10 : |(L*r*g*r*r*p*p)| ≤ (729*C^7)*(U^(-(1 : ℝ))+d*U^(-(5 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3) hm9 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm11 : |(L*r*g*r*r*p*p*p)| ≤ (2187*C^8)*(U^(-(2 : ℝ))+d*U^(-(8 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (1 : ℝ) ≤ 3) hm10 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm12 : |(L*r*g*r*r*p*p*p*p)| ≤ (6561*C^9)*(U^(-(3 : ℝ))+d*U^(-(11 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 8) (by norm_num : (1 : ℝ) ≤ 3) hm11 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |-1*(L*r*g*r*r*p*p*p*p)| ≤ (6561*C^9)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (11 : ℝ) ≤ 20) hm12
    convert two_weight_scale (-1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm13 : |(L*r*g*p)| ≤ (27*C^4)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) hm6 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm14 : |(L*r*g*p*p)| ≤ (81*C^5)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3) hm13 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht2 : |-1*(L*r*g*p*p)| ≤ (81*C^5)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (7 : ℝ) ≤ 20) hm14
    convert two_weight_scale (-1 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm15 : |(L*r*g*r*p)| ≤ (81*C^5)*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 3) hm7 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm16 : |(L*r*g*r*p*q)| ≤ (243*C^6)*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (2 : ℝ) ≤ 6) hm15 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht3 : |-2*(L*r*g*r*p*q)| ≤ (486*C^6)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (9 : ℝ) ≤ 20) hm16
    convert two_weight_scale (-2 : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add (two_weight_add (two_weight_add ht0 ht1) ht2) ht3)

/-- Graph node RIIE2-M (review C4): polynomial row 7. -/
private theorem bondi_polynomial_row6 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |((1/4 : ℝ)*(b*p*s)+(-1/2 : ℝ)*(N*s))| ≤ (((9/4 : ℝ)*C^3)+((3/2 : ℝ)*C^2))*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(b*p)| ≤ (3*C^2)*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 3) hwb hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(b*p*s)| ≤ (9*C^3)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 1) hm1 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |(1/4 : ℝ)*(b*p*s)| ≤ ((9/4 : ℝ)*C^3)*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (4 : ℝ) ≤ 20) hm2
    convert two_weight_scale ((1/4 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(N*s)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hwN hws using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |(-1/2 : ℝ)*(N*s)| ≤ ((3/2 : ℝ)*C^2)*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (2 : ℝ) ≤ 20) hm3
    convert two_weight_scale ((-1/2 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add ht0 ht1)

/-- Graph node RIIE2-M (review C4): polynomial row 8. -/
private theorem bondi_polynomial_row7 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |((1/4 : ℝ)*(b*q*s)+(-1/4 : ℝ)*(L*g*p)+(-3/8 : ℝ)*(b*s*s*p)+(3/4 : ℝ)*(N*s*s))| ≤ (((9/4 : ℝ)*C^3)+((9/4 : ℝ)*C^3)+((81/8 : ℝ)*C^4)+((27/4 : ℝ)*C^3))*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(b*q)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (2 : ℝ) ≤ 6) hwb hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(b*q*s)| ≤ (9*C^3)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 6) (by norm_num : (1 : ℝ) ≤ 1) hm1 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |(1/4 : ℝ)*(b*q*s)| ≤ ((9/4 : ℝ)*C^3)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (7 : ℝ) ≤ 20) hm2
    convert two_weight_scale ((1/4 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(L*g)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (2 : ℝ) ≤ 2) hwL hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have hm4 : |(L*g*p)| ≤ (9*C^3)*(U^(-(3 : ℝ))+d*U^(-(5 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3) hm3 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |(-1/4 : ℝ)*(L*g*p)| ≤ ((9/4 : ℝ)*C^3)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (5 : ℝ) ≤ 20) hm4
    convert two_weight_scale ((-1/4 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm5 : |(b*s)| ≤ (3*C^2)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 1) hwb hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm6 : |(b*s*s)| ≤ (9*C^3)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hm5 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm7 : |(b*s*s*p)| ≤ (27*C^4)*(U^(-(3 : ℝ))+d*U^(-(5 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3) hm6 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht2 : |(-3/8 : ℝ)*(b*s*s*p)| ≤ ((81/8 : ℝ)*C^4)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (5 : ℝ) ≤ 20) hm7
    convert two_weight_scale ((-3/8 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm8 : |(N*s)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hwN hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm9 : |(N*s*s)| ≤ (9*C^3)*(U^(-(3 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 1) hm8 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have ht3 : |(3/4 : ℝ)*(N*s*s)| ≤ ((27/4 : ℝ)*C^3)*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (3 : ℝ) ≤ 20) hm9
    convert two_weight_scale ((3/4 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add (two_weight_add (two_weight_add ht0 ht1) ht2) ht3)

/-- Graph node RIIE2-M (review C4): polynomial row 9. -/
private theorem bondi_polynomial_row8 {C U d g r p q z L b N s : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hg : |g| ≤ C*U^(-(2 : ℝ))) (hr : |r| ≤ C*U)
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))))
    (hz : |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))))
    (hL : |L| ≤ C) (hb : |b| ≤ C) (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hs : |s| ≤ C*U^(-(1 : ℝ))) :
    |((1/4 : ℝ)*(b*z*s)+(-1/2 : ℝ)*(L*g*q)+(-5/8 : ℝ)*(b*s*s*q)+(-1/4 : ℝ)*(L*g*r*p*p*p)+(3/8 : ℝ)*(L*g*s*p)+(15/16 : ℝ)*(b*s*s*s*p)+(-15/8 : ℝ)*(N*s*s*s))| ≤ (((9/4 : ℝ)*C^3)+((9/2 : ℝ)*C^3)+((135/8 : ℝ)*C^4)+((243/4 : ℝ)*C^6)+((81/8 : ℝ)*C^4)+((1215/16 : ℝ)*C^5)+((405/8 : ℝ)*C^4))*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
  have hC0 : 0 ≤ C := by linarith
  have hwg : |g| ≤ C*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    apply two_weight_single (a := (2 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hg
  have hwr : |r| ≤ C*(U^(-(-1 : ℝ))+d*U^(-(-1 : ℝ))) := by
    apply two_weight_single (a := (-1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hr
  have hwL : |L| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hL
  have hwb : |b| ≤ C*(U^(-(0 : ℝ))+d*U^(-(0 : ℝ))) := by
    apply two_weight_single (a := (0 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hb
  have hwN : |N| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hN
  have hws : |s| ≤ C*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    apply two_weight_single (a := (1 : ℝ)) hU hd hC0
    simpa only [Real.rpow_zero, Real.rpow_one, neg_neg, neg_zero, mul_one] using hs
  have hwp := hp
  have hwq := hq
  have hwz := hz
  have hm1 : |(b*z)| ≤ (3*C^2)*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (3 : ℝ) ≤ 9) hwb hwz using 1 <;> norm_num <;> ring_nf <;> simp
  have hm2 : |(b*z*s)| ≤ (9*C^3)*(U^(-(4 : ℝ))+d*U^(-(10 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 9) (by norm_num : (1 : ℝ) ≤ 1) hm1 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have ht0 : |(1/4 : ℝ)*(b*z*s)| ≤ ((9/4 : ℝ)*C^3)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (10 : ℝ) ≤ 20) hm2
    convert two_weight_scale ((1/4 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm3 : |(L*g)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (2 : ℝ) ≤ 2) hwL hwg using 1 <;> norm_num <;> ring_nf <;> simp
  have hm4 : |(L*g*q)| ≤ (9*C^3)*(U^(-(4 : ℝ))+d*U^(-(8 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 6) hm3 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht1 : |(-1/2 : ℝ)*(L*g*q)| ≤ ((9/2 : ℝ)*C^3)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (8 : ℝ) ≤ 20) hm4
    convert two_weight_scale ((-1/2 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm5 : |(b*s)| ≤ (3*C^2)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 1) hwb hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm6 : |(b*s*s)| ≤ (9*C^3)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hm5 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm7 : |(b*s*s*q)| ≤ (27*C^4)*(U^(-(4 : ℝ))+d*U^(-(8 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 6) hm6 hwq using 1 <;> norm_num <;> ring_nf <;> simp
  have ht2 : |(-5/8 : ℝ)*(b*s*s*q)| ≤ ((135/8 : ℝ)*C^4)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (8 : ℝ) ≤ 20) hm7
    convert two_weight_scale ((-5/8 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm8 : |(L*g*r)| ≤ (9*C^3)*(U^(-(1 : ℝ))+d*U^(-(1 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -1) hm3 hwr using 1 <;> norm_num <;> ring_nf <;> simp
  have hm9 : |(L*g*r*p)| ≤ (27*C^4)*(U^(-(2 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) hm8 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm10 : |(L*g*r*p*p)| ≤ (81*C^5)*(U^(-(3 : ℝ))+d*U^(-(7 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3) hm9 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have hm11 : |(L*g*r*p*p*p)| ≤ (243*C^6)*(U^(-(4 : ℝ))+d*U^(-(10 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 7) (by norm_num : (1 : ℝ) ≤ 3) hm10 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht3 : |(-1/4 : ℝ)*(L*g*r*p*p*p)| ≤ ((243/4 : ℝ)*C^6)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (10 : ℝ) ≤ 20) hm11
    convert two_weight_scale ((-1/4 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm12 : |(L*g*s)| ≤ (9*C^3)*(U^(-(3 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 1) hm3 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm13 : |(L*g*s*p)| ≤ (27*C^4)*(U^(-(4 : ℝ))+d*U^(-(6 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 3) hm12 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht4 : |(3/8 : ℝ)*(L*g*s*p)| ≤ ((81/8 : ℝ)*C^4)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (6 : ℝ) ≤ 20) hm13
    convert two_weight_scale ((3/8 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm14 : |(b*s*s*s)| ≤ (27*C^4)*(U^(-(3 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 1) hm6 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm15 : |(b*s*s*s*p)| ≤ (81*C^5)*(U^(-(4 : ℝ))+d*U^(-(6 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 3) hm14 hwp using 1 <;> norm_num <;> ring_nf <;> simp
  have ht5 : |(15/16 : ℝ)*(b*s*s*s*p)| ≤ ((1215/16 : ℝ)*C^5)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (6 : ℝ) ≤ 20) hm15
    convert two_weight_scale ((15/16 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  have hm16 : |(N*s)| ≤ (3*C^2)*(U^(-(2 : ℝ))+d*U^(-(2 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hwN hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm17 : |(N*s*s)| ≤ (9*C^3)*(U^(-(3 : ℝ))+d*U^(-(3 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 1) hm16 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have hm18 : |(N*s*s*s)| ≤ (27*C^4)*(U^(-(4 : ℝ))+d*U^(-(4 : ℝ))) := by
    convert two_weight_product hU hU1 hd hd1 (by positivity) (by positivity)
      (by norm_num : (3 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 1) hm17 hws using 1 <;> norm_num <;> ring_nf <;> simp
  have ht6 : |(-15/8 : ℝ)*(N*s*s*s)| ≤ ((405/8 : ℝ)*C^4)*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
    have hh := two_weight_weaken hU hU1 hd (by positivity) (by norm_num : (4 : ℝ) ≤ 20) hm18
    convert two_weight_scale ((-15/8 : ℝ) : ℝ) hh using 1 <;> norm_num <;> ring_nf <;> simp
  exact (two_weight_add (two_weight_add (two_weight_add (two_weight_add (two_weight_add (two_weight_add ht0 ht1) ht2) ht3) ht4) ht5) ht6)

/-- Graph node RIIE2-M (source L.2723–2728; review C4): all nine
corrected Bondi derivative polynomials have one uniform coefficient, chosen
before U and the outgoing coordinate. -/
theorem bondi_polynomial_majorants {C : ℝ} (hC : 1 ≤ C) :
    ∃ K > 0, ∀ (U d g r p q z L b N s : ℝ),
      0 < U → U ≤ 1 → 0 ≤ d → d ≤ 1 →
      |g| ≤ C*U^(-(2 : ℝ)) → |r| ≤ C*U →
      |p| ≤ C*(U^(-(1 : ℝ))+d*U^(-(3 : ℝ))) →
      |q| ≤ C*(U^(-(2 : ℝ))+d*U^(-(6 : ℝ))) →
      |z| ≤ C*(U^(-(3 : ℝ))+d*U^(-(9 : ℝ))) →
      |L| ≤ C → |b| ≤ C → |N| ≤ C*U^(-(1 : ℝ)) →
      |s| ≤ C*U^(-(1 : ℝ)) →
      |(1*(g*r*p*p))| ≤ K*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |(1*(g*r*r*p*p*p*p)+1*(g*p*p)+2*(g*r*p*q))| ≤ K*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |(1*(g*r*r*r*p*p*p*p*p*p)+3*(g*r*p*p*p*p)+6*(g*r*r*p*p*p*q)+4*(g*p*q)+2*(g*r*q*q)+2*(g*r*p*z))| ≤ K*(U^(-(5 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |(-1*(L*g*r))| ≤ K*(U^(-(1 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |(-1*(L*g)+-1*(L*r*g*r*p*p))| ≤ K*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |(-2*(L*g*r*p*p)+-1*(L*r*g*r*r*p*p*p*p)+-1*(L*r*g*p*p)+-2*(L*r*g*r*p*q))| ≤ K*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |((1/4 : ℝ)*(b*p*s)+(-1/2 : ℝ)*(N*s))| ≤ K*(U^(-(2 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |((1/4 : ℝ)*(b*q*s)+(-1/4 : ℝ)*(L*g*p)+(-3/8 : ℝ)*(b*s*s*p)+(3/4 : ℝ)*(N*s*s))| ≤ K*(U^(-(3 : ℝ))+d*U^(-(20 : ℝ))) ∧
      |((1/4 : ℝ)*(b*z*s)+(-1/2 : ℝ)*(L*g*q)+(-5/8 : ℝ)*(b*s*s*q)+(-1/4 : ℝ)*(L*g*r*p*p*p)+(3/8 : ℝ)*(L*g*s*p)+(15/16 : ℝ)*(b*s*s*s*p)+(-15/8 : ℝ)*(N*s*s*s))| ≤ K*(U^(-(4 : ℝ))+d*U^(-(20 : ℝ))) := by
  let K : ℝ := (1+((27*C^4))+((729*C^7)+(9*C^3)+(54*C^4))+((19683*C^10)+(729*C^6)+(4374*C^7)+(36*C^3)+(54*C^4)+(54*C^4))+((9*C^3))+((3*C^2)+(243*C^6))+((162*C^5)+(6561*C^9)+(81*C^5)+(486*C^6))+(((9/4 : ℝ)*C^3)+((3/2 : ℝ)*C^2))+(((9/4 : ℝ)*C^3)+((9/4 : ℝ)*C^3)+((81/8 : ℝ)*C^4)+((27/4 : ℝ)*C^3))+(((9/4 : ℝ)*C^3)+((9/2 : ℝ)*C^3)+((135/8 : ℝ)*C^4)+((243/4 : ℝ)*C^6)+((81/8 : ℝ)*C^4)+((1215/16 : ℝ)*C^5)+((405/8 : ℝ)*C^4)))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro U d g r p q z L b N s hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hpoly0 := bondi_polynomial_row0 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef0 : ((27*C^4)) ≤ K := by
    have hh : 0 ≤ K-((27*C^4)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal0 := hpoly0.trans (mul_le_mul_of_nonneg_right hcoef0 (by positivity))
  have hpoly1 := bondi_polynomial_row1 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef1 : ((729*C^7)+(9*C^3)+(54*C^4)) ≤ K := by
    have hh : 0 ≤ K-((729*C^7)+(9*C^3)+(54*C^4)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal1 := hpoly1.trans (mul_le_mul_of_nonneg_right hcoef1 (by positivity))
  have hpoly2 := bondi_polynomial_row2 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef2 : ((19683*C^10)+(729*C^6)+(4374*C^7)+(36*C^3)+(54*C^4)+(54*C^4)) ≤ K := by
    have hh : 0 ≤ K-((19683*C^10)+(729*C^6)+(4374*C^7)+(36*C^3)+(54*C^4)+(54*C^4)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal2 := hpoly2.trans (mul_le_mul_of_nonneg_right hcoef2 (by positivity))
  have hpoly3 := bondi_polynomial_row3 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef3 : ((9*C^3)) ≤ K := by
    have hh : 0 ≤ K-((9*C^3)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal3 := hpoly3.trans (mul_le_mul_of_nonneg_right hcoef3 (by positivity))
  have hpoly4 := bondi_polynomial_row4 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef4 : ((3*C^2)+(243*C^6)) ≤ K := by
    have hh : 0 ≤ K-((3*C^2)+(243*C^6)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal4 := hpoly4.trans (mul_le_mul_of_nonneg_right hcoef4 (by positivity))
  have hpoly5 := bondi_polynomial_row5 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef5 : ((162*C^5)+(6561*C^9)+(81*C^5)+(486*C^6)) ≤ K := by
    have hh : 0 ≤ K-((162*C^5)+(6561*C^9)+(81*C^5)+(486*C^6)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal5 := hpoly5.trans (mul_le_mul_of_nonneg_right hcoef5 (by positivity))
  have hpoly6 := bondi_polynomial_row6 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef6 : (((9/4 : ℝ)*C^3)+((3/2 : ℝ)*C^2)) ≤ K := by
    have hh : 0 ≤ K-(((9/4 : ℝ)*C^3)+((3/2 : ℝ)*C^2)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal6 := hpoly6.trans (mul_le_mul_of_nonneg_right hcoef6 (by positivity))
  have hpoly7 := bondi_polynomial_row7 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef7 : (((9/4 : ℝ)*C^3)+((9/4 : ℝ)*C^3)+((81/8 : ℝ)*C^4)+((27/4 : ℝ)*C^3)) ≤ K := by
    have hh : 0 ≤ K-(((9/4 : ℝ)*C^3)+((9/4 : ℝ)*C^3)+((81/8 : ℝ)*C^4)+((27/4 : ℝ)*C^3)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal7 := hpoly7.trans (mul_le_mul_of_nonneg_right hcoef7 (by positivity))
  have hpoly8 := bondi_polynomial_row8 hC hU hU1 hd hd1 hg hr hp hq hz hL hb hN hs
  have hcoef8 : (((9/4 : ℝ)*C^3)+((9/2 : ℝ)*C^3)+((135/8 : ℝ)*C^4)+((243/4 : ℝ)*C^6)+((81/8 : ℝ)*C^4)+((1215/16 : ℝ)*C^5)+((405/8 : ℝ)*C^4)) ≤ K := by
    have hh : 0 ≤ K-(((9/4 : ℝ)*C^3)+((9/2 : ℝ)*C^3)+((135/8 : ℝ)*C^4)+((243/4 : ℝ)*C^6)+((81/8 : ℝ)*C^4)+((1215/16 : ℝ)*C^5)+((405/8 : ℝ)*C^4)) := by dsimp [K]; ring_nf; positivity
    linarith only [hh]
  have hfinal8 := hpoly8.trans (mul_le_mul_of_nonneg_right hcoef8 (by positivity))
  exact ⟨hfinal0,hfinal1,hfinal2,hfinal3,hfinal4,hfinal5,hfinal6,hfinal7,hfinal8⟩

end CriticalCollapse.RiiEps
