module

public import CriticalCollapse.Proofs.RiiEps.RetainedTable

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (review C-AQ/C-EXP): the exact spare margin
in the background-Theta product, and the largest quartic first-derivative
cost. Both are uniform for every real n>=4. -/
theorem first_strip_product_margins {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let beta := (a+2)/(2*n)
    (13/64 : ℝ) ≤ (n-1)*beta-a ∧ (n-1)*beta-a ≤ (1/2 : ℝ) ∧
    4+4*(a+3/2)-(4*(n-1)-1)*beta ≤ (611/64 : ℝ) ∧
    ∀ k : ℝ, 1 ≤ k → k ≤ 4 →
      4+k*(a+3/2)-(k*(n-1)-1)*beta ≤ (611/64 : ℝ) := by
  let a := 1-1/(2*n)
  let beta := (a+2)/(2*n)
  have hn0 : 0 < n := by linarith
  have hn4 : 0 ≤ n-4 := by linarith
  have h19 : 0 ≤ 19*n-4 := by linarith
  have h5 : 0 ≤ 5*n-1 := by linarith
  have h99 : 0 ≤ 99*n-20 := by linarith
  have hpos : 0 < 64*n^2 := by positivity
  have hi1 : (n-1)*beta-a-13/64 = (n-4)*(19*n-4)/(64*n^2) := by
    dsimp [a,beta]
    field_simp
    ring
  have hi2 : 1/2-((n-1)*beta-a) = (5*n-1)/(4*n^2) := by
    dsimp [a,beta]
    field_simp
    ring
  have hi3 : 611/64-(4+4*(a+3/2)-(4*(n-1)-1)*beta) =
      (n-4)*(99*n-20)/(64*n^2) := by
    dsimp [a,beta]
    field_simp
    ring
  have h1 : (13/64 : ℝ) ≤ (n-1)*beta-a := by
    have hh : 0 ≤ (n-4)*(19*n-4)/(64*n^2) := by positivity
    linarith only [hi1,hh]
  have h2 : (n-1)*beta-a ≤ (1/2 : ℝ) := by
    have hh : 0 ≤ (5*n-1)/(4*n^2) := by positivity
    linarith only [hi2,hh]
  have h3 : 4+4*(a+3/2)-(4*(n-1)-1)*beta ≤ (611/64 : ℝ) := by
    have hh : 0 ≤ (n-4)*(99*n-20)/(64*n^2) := by positivity
    linarith only [hi3,hh]
  refine ⟨h1,h2,h3,?_⟩
  intro k hk hk4
  have hco : 0 ≤ a+3/2-(n-1)*beta := by linarith only [h2]
  have hh := mul_le_mul_of_nonneg_right hk4 hco
  nlinarith only [hh,h3]

/-- Graph node RIIE1-BD (review C-AQ): the actual two-term first
radial scalar bound gives the coarse U^(-5/2) bound used only for the
V-containing sharp Delta_2 product. It is not used on its V-free part. -/
theorem first_strip_scalar_size {n U W C F : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hC : 0 ≤ C)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n)))
    (hF : |F| ≤ C*(U^(-(1 : ℝ))+W^(n-1)*U^(-(1-1/(2*n))-5/2))) :
    |F| ≤ 2*C*U^(-(5/2 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hm := (first_strip_product_margins hn).1
  have hpow : W^(n-1)*U^(-(1-1/(2*n))-5/2) ≤ U^(-(5/2 : ℝ)) := by
    calc
      _ ≤ (U^((3-1/(2*n))/(2*n)))^(n-1)*U^(-(1-1/(2*n))-5/2) := by
        gcongr
        linarith
      _ = U^(((3-1/(2*n))/(2*n))*(n-1)-(1-1/(2*n))-5/2) := by
        rw [← Real.rpow_mul hU.le,← Real.rpow_add hU]
        congr 1
        ring
      _ ≤ U^(-(5/2 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by
        have he : 1-1/(2*n)+2 = 3-1/(2*n) := by ring
        rw [he] at hm
        linarith)
  have hfree : U^(-(1 : ℝ)) ≤ U^(-(5/2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
  exact hF.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow hC,
    mul_le_mul_of_nonneg_left hfree hC])

/-- Graph node RIIE1-BD (review C-EXP): every mixed quartic monomial
still fits the printed exponent -10 after a small U loss and W loss. -/
theorem first_strip_quartic_monomial {n U W k loss : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n)))
    (hk : 1 ≤ k) (hk4 : k ≤ 4) (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) :
    W^(k*(n-1)-loss)*U^(-4-k*((1-1/(2*n))+3/2)-loss) ≤
      W*U^(-(10 : ℝ)) := by
  let beta := (3-1/(2*n))/(2*n)
  have hbeta : 0 ≤ beta ∧ beta ≤ 1 := by
    have hn0 : 0 < n := by linarith
    have hi : 0 < 1/(2*n) := by positivity
    have hi1 : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by nlinarith)
    constructor
    · dsimp [beta]
      exact div_nonneg (by linarith) (by positivity)
    · dsimp [beta]
      apply (div_le_iff₀ (by positivity : 0 < 2*n)).mpr
      linarith
  have hp : 0 ≤ k*(n-1)-loss-1 := by
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ n-1)]
  have hcost : 4+k*((1-1/(2*n))+3/2)+loss-(k*(n-1)-loss-1)*beta ≤ 10 := by
    have hh := (first_strip_product_margins hn).2.2.2 k hk hk4
    have he : (1-1/(2*n)+2)/(2*n) = beta := by dsimp [beta]; congr 1; ring
    rw [he] at hh
    have hprod : loss*beta ≤ loss := by nlinarith [mul_le_mul_of_nonneg_left hbeta.2 hloss]
    nlinarith only [hh,hprod,hloss1]
  have hid : W^(k*(n-1)-loss) = W*W^(k*(n-1)-loss-1) := by
    calc
      W^(k*(n-1)-loss) = W^((1 : ℝ)+(k*(n-1)-loss-1)) := by congr 1; ring
      _ = W^((1 : ℝ))*W^(k*(n-1)-loss-1) := Real.rpow_add hW _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = W*(W^(k*(n-1)-loss-1)*U^(-4-k*((1-1/(2*n))+3/2)-loss)) := by rw [hid]; ring
    _ ≤ W*((U^beta)^(k*(n-1)-loss-1)*U^(-4-k*((1-1/(2*n))+3/2)-loss)) := by
      gcongr
    _ = W*U^(beta*(k*(n-1)-loss-1)-4-k*((1-1/(2*n))+3/2)-loss) := by
      rw [← Real.rpow_mul hU.le,← Real.rpow_add hU]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hcost])) hW.le

end CriticalCollapse.RiiEps
