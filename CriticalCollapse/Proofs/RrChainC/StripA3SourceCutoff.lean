module

public import CriticalCollapse.Proofs.RrChainC.StripBootstrapCutoff

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7–2.9): every power
in the assembled A3 bound is strictly above the target rho-eta,
for all source integer indices n>=4. The inverse-index expressions
are exactly a=1-1/(2n), rho=(6n-1)/(4n^2), and the two printed
energy exponents. No finite-index scan is used. -/
theorem strip2B_A3SourcePowers {n : ℕ} (hn : 4 ≤ n) {eta : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    let z := rho-eta
    0 < rho ∧ 0 < z ∧ z < rho ∧ z < a+1 ∧ z < 2*z ∧ z < rho+a+1 ∧
      z < (d1+d2+rho+1-a)/2 ∧ z < d2/2+1 ∧ z < d1/2+rho/4 ∧ z < (a+1)/2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hx1 : (n : ℝ)⁻¹ ≤ 1/4 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hnR
  have hx2 : ((n : ℝ)⁻¹)^2 ≤ (n : ℝ)⁻¹/4 := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  have he : eta ≤ (n : ℝ)⁻¹/4 := by
    simpa only [div_eq_mul_inv,mul_inv_rev,one_mul] using heta1
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg ((n : ℝ)⁻¹)]

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.8, noncircular
constant order): finitely many fixed source powers above the target
have a single cutoff after all coefficients, including bootstrap
constants, are fixed. The entire sum is bounded at every positive scale up to the
cutoff; no terminal scale enters any coefficient. -/
theorem strip2B_sumPowerCutoff {ι : Type*} [Fintype ι]
    (K p : ι → ℝ) {z delta : ℝ} (hdelta : 0 < delta) (hp : ∀ i, z < p i) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ U ∈ Icc (0 : ℝ) U0, 0 < U →
      (∑ i, K i*U^(p i)) ≤ delta*U^z := by
  classical
  let d := delta/((Fintype.card ι : ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨U0,hU0,hU01,HU⟩ := strip2B_uniformRemainders K (fun i => p i-z)
    (fun i => sub_pos.mpr (hp i)) hd
  refine ⟨U0,hU0,hU01,?_⟩
  intro U hU hUp
  have hi (i : ι) : K i*U^(p i) ≤ d*U^z := by
    have heq : K i*U^(p i) = (K i*U^(p i-z))*U^z := by
      rw [mul_assoc,← Real.rpow_add hUp,sub_add_cancel]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (HU U hU i) (Real.rpow_nonneg hU.1 z)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hnd : (Fintype.card ι : ℝ)*d ≤ delta := by
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < (Fintype.card ι : ℝ)+1 by positivity)).mpr
    nlinarith
  calc
    _ ≤ ∑ _i : ι, d*U^z := hsum
    _ = ((Fintype.card ι : ℝ)*d)*U^z := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
    _ ≤ delta*U^z := mul_le_mul_of_nonneg_right hnd (Real.rpow_nonneg hU.1 z)

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7–2.9): the complete
assembled eight-power A3 sum is smaller than any prescribed positive
multiple of the source target power on one uniform cone interval.
All coefficients, including every bootstrap constant, precede the
cutoff; the conclusion covers all integer n>=4 without an upper bound. -/
theorem strip2B_A3SourceCutoff {n : ℕ} (hn : 4 ≤ n) {eta delta : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (K : Fin 8 → ℝ) (hdelta : 0 < delta) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    let z := rho-eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ U ∈ Icc (0 : ℝ) U0, 0 < U →
      K 0*U^rho + K 1*U^(a+1) + K 2*U^(2*z) + K 3*U^(rho+a+1) +
      K 4*U^((d1+d2+rho+1-a)/2) + K 5*U^(d2/2+1) +
      K 6*U^(d1/2+rho/4) + K 7*U^((a+1)/2) ≤ delta*U^z := by
  intro x a rho d1 d2 z
  have HP := strip2B_A3SourcePowers hn heta heta1
  change 0 < rho ∧ 0 < z ∧ z < rho ∧ z < a+1 ∧ z < 2*z ∧ z < rho+a+1 ∧
    z < (d1+d2+rho+1-a)/2 ∧ z < d2/2+1 ∧ z < d1/2+rho/4 ∧ z < (a+1)/2 at HP
  obtain ⟨_,_,h0,h1,h2,h3,h4,h5,h6,h7⟩ := HP
  let p : Fin 8 → ℝ := ![rho,a+1,2*z,rho+a+1,(d1+d2+rho+1-a)/2,
    d2/2+1,d1/2+rho/4,(a+1)/2]
  have hp : ∀ i, z < p i := by
    intro i
    fin_cases i
    · simpa [p] using h0
    · simpa [p] using h1
    · simpa [p] using h2
    · simpa [p] using h3
    · simpa [p] using h4
    · simpa [p] using h5
    · simpa [p] using h6
    · simpa [p] using h7
  obtain ⟨U0,hU0,hU01,HU⟩ := strip2B_sumPowerCutoff K p hdelta hp
  refine ⟨U0,hU0,hU01,?_⟩
  intro U hU hUp
  simpa [p,Fin.sum_univ_succ,add_assoc] using HU U hU hUp

end CriticalCollapse.RrChainC
