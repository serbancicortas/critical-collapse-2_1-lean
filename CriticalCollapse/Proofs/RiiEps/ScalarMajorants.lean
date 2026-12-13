module

public import CriticalCollapse.Proofs.RiiEps.Weights
public import CriticalCollapse.Proofs.BondiConv2.Radial

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M (review C4): a single positive-outgoing-coordinate
monomial, including the denominator cap and its exact scalar cost. -/
theorem scalar_monomial_bound {n U t p q k j : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : (1/2 : ℝ) ≤ p)
    (hcap : p-1/2 ≤ k*(2*n-1))
    (hcost : (3-1/(2*n))*(k-(p-1/2)/(2*n-1))-q ≤ radialCost n j) :
    t^p*U^q / (U^(3-1/(2*n))+t^(2*n-1))^k ≤
      t^((1 : ℝ)/2)*U^(-radialCost n j) := by
  have hd : 0 < 2*n-1 := by linarith
  have hs : 0 ≤ (p-1/2)/(2*n-1) := div_nonneg (by linarith) hd.le
  have hsk : (p-1/2)/(2*n-1) ≤ k := (div_le_iff₀ hd).mpr hcap
  have hsp : (2*n-1)*((p-1/2)/(2*n-1)) ≤ p-1/2 := by
    rw [mul_div_cancel₀ _ hd.ne']
  exact (weighted_quotient_split_closed hU ht ht1 hp hs hsk hsp).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity))

/-- Source L.2699, L.2713, L.2718: scalar outgoing derivative majorants
in the strip. The third-order mixed term is retained. -/
noncomputable def stripScalarWeight (n U t : ℝ) (j : ℕ) : ℝ :=
  let a := 1-1/(2*n)
  U^(j*(a+1)) + t^(n-j)*U^(-(1 : ℝ)/2) +
    if j = 3 then t^(n-2-n/(a+2))*U^(a+1) else 0

/-- Source L.2702, L.2717: radius outgoing derivative majorants at
orders two and three. The mixed term carries U^(a+2). -/
noncomputable def stripRadiusWeight (n U t : ℝ) (j : ℕ) : ℝ :=
  let a := 1-1/(2*n)
  U^(j*(a+1)+1) + U^(a+2)*t^(n+1-j-n/(a+2)) + t^(2*n-j)

/-- Graph node RIIE2-M (review C4), first mixed monomial certificate. -/
theorem scalar_mixed_certificate {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := a+2
    let p := n-1-n/h
    let q := 2*a+3
    (1/2 : ℝ) ≤ p ∧ p-1/2 ≤ 3*(2*n-1) ∧
      h*(3-(p-1/2)/(2*n-1))-q ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hHid : 1-1/(2*n)+2 = (6*n-1)/(2*n) := by field_simp; ring
  have hH : 0 < 1-1/(2*n)+2 := by rw [hHid]; positivity
  have hz : 0 ≤ n-4 := by linarith
  have hi : n-1-n/(1-1/(2*n)+2)-1/2 =
      (8*(n-4)^2+44*(n-4)+51)/(2*(6*n-1)) := by
    simp only [hHid]
    field_simp (disch := nlinarith)
    ring
  have hh : 0 ≤ (8*(n-4)^2+44*(n-4)+51)/(2*(6*n-1)) := by positivity
  have hcap : 3*(2*n-1)-(n-1-n/(1-1/(2*n)+2)-1/2) =
      (64*(n-4)^2+484*(n-4)+915)/(2*(6*n-1)) := by
    simp only [hHid]
    field_simp (disch := nlinarith)
    ring
  have hc : 0 ≤ (64*(n-4)^2+484*(n-4)+915)/(2*(6*n-1)) := by positivity
  have hcost : radialCost n 2-
      ((1-1/(2*n)+2)*(3-(n-1-n/(1-1/(2*n)+2)-1/2)/(2*n-1))-
        (2*(1-1/(2*n))+3)) = (8*n-1)/(2*(2*n-1)) := by
    unfold radialCost
    simp only [hHid]
    field_simp (disch := nlinarith)
    ring
  have hco : 0 ≤ (8*n-1)/(2*(2*n-1)) := div_nonneg (by linarith) (by positivity)
  exact ⟨by linarith, by linarith, by linarith⟩

end CriticalCollapse.RiiEps
