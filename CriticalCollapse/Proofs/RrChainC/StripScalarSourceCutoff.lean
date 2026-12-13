module

public import CriticalCollapse.Proofs.RrChainC.StripA3SourceCutoff

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): at every
source index the four A1 forcing powers and the common A2 product
power lie above their targets. The identity on q gives the width
balance for both the outgoing scalar and the radius derivative. -/
theorem strip2B_scalarSourcePowers {n : ℕ} (hn : 4 ≤ n) {eta : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ q ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
      0 ≤ rho+a-1 ∧ rho*(q+1) = (a+2)/2 ∧
      d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
      d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hx1 : (n : ℝ)⁻¹ ≤ 1/4 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hnR
  have hx2 : ((n : ℝ)⁻¹)^2 ≤ (n : ℝ)⁻¹/4 := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  have he : eta ≤ (n : ℝ)⁻¹/4 := by
    simpa only [div_eq_mul_inv,mul_inv_rev,one_mul] using heta1
  have hb : ((6*(n : ℝ)⁻¹-((n : ℝ)⁻¹)^2)/4)*((n : ℝ)-1+1) =
      (1-(n : ℝ)⁻¹/2+2)/2 := by
    field_simp [hn0.ne']
    ring
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hb,?_,?_,?_,?_,?_⟩ <;>
    nlinarith [sq_nonneg ((n : ℝ)⁻¹)]

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.8): after all
forcing and bootstrap coefficients are fixed, one uniform cutoff
makes the A1 forcing and the A2 product as small as prescribed.
The intermediate forcing allowance is a quarter of the A1 target
because the exact A1 inequality has coefficient four. -/
theorem strip2B_scalarSourceCutoff {n : ℕ} (hn : 4 ≤ n) {eta m1 m2 : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (K : Fin 4 → ℝ) (L : ℝ) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ U ∈ Icc (0 : ℝ) U0, 0 < U →
      (K 0*U^(2*a+2-rho) + K 1*U^(3*a+3-rho) +
        K 2*U^(d2+a+3-rho) + K 3*U^(d1+2*a+2) ≤ (m1/4)*U^d1) ∧
      (L*U^((d1+d2+rho+a-1)/2) ≤ m2*U^d2) := by
  intro x a rho d1 d2
  have H := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ (n : ℝ)-1 ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
    0 ≤ rho+a-1 ∧ rho*((n : ℝ)-1+1) = (a+2)/2 ∧
    d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
    d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 at H
  rcases H with ⟨_,_,_,_,_,_,_,_,h0,h1,h2,h3,hm⟩
  let p : Fin 4 → ℝ := ![2*a+2-rho,3*a+3-rho,d2+a+3-rho,d1+2*a+2]
  have hp : ∀ i, d1 < p i := by
    intro i
    fin_cases i
    · simpa [p] using h0
    · simpa [p] using h1
    · simpa [p] using h2
    · simpa [p] using h3
  obtain ⟨U1,hU1,hU11,HU1⟩ := strip2B_sumPowerCutoff K p
    (show 0 < m1/4 by positivity) hp
  obtain ⟨U2,hU2,hU21,HU2⟩ := strip2B_sumPowerCutoff
    (fun _ : Unit => L) (fun _ => (d1+d2+rho+a-1)/2) hm2 (fun _ => hm)
  refine ⟨min U1 U2,lt_min hU1 hU2,(min_le_left _ _).trans hU11,?_⟩
  intro U hU hUp
  constructor
  · have h := HU1 U ⟨hU.1,hU.2.trans (min_le_left _ _)⟩ hUp
    simpa [p,Fin.sum_univ_succ,add_assoc] using h
  · have h := HU2 U ⟨hU.1,hU.2.trans (min_le_right _ _)⟩ hUp
    simpa using h

end CriticalCollapse.RrChainC
