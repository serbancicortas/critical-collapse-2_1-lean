module

public import CriticalCollapse.Proofs.AxcLip.Carriers

@[expose] public section

namespace CriticalCollapse.AxcLip

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 5, L.325):
each of the three weighted distances is at most N. -/
theorem weightedMax_components (μ dP dr dω : ℝ) :
    dP ≤ weightedMax μ dP dr dω ∧
      μ * dr ≤ weightedMax μ dP dr dω ∧
      μ * dω ≤ weightedMax μ dP dr dω := by
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 5, L.325-L.329):
N is nonnegative for nonnegative scalar-distance component. -/
theorem weightedMax_nonneg {μ dP dr dω : ℝ} (hP : 0 ≤ dP) :
    0 ≤ weightedMax μ dP dr dω :=
  hP.trans (weightedMax_components μ dP dr dω).1

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 5, L.325-L.329):
the matrix of the three step-4 estimates contracts the weighted max norm.
This is a scalar arithmetic lemma; its estimates are not asserted as
additional hypotheses of the graph node. -/
theorem gtAxcLipschitz_weighted_arithmetic
    {μ dP dr dω eP er eω c A B C D : ℝ}
    (hμ : 0 < μ) (hdP : 0 ≤ dP)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hP : eP ≤ (2 / 3) * dP + c * dr)
    (hr : er ≤ D * (dω + dr))
    (hω : eω ≤ A * dP + B * dr + C * dω)
    (hsmallP : c ≤ μ / 12) (hsmallA : μ * A ≤ 1 / 12)
    (hsmallB : B ≤ 1 / 12) (hsmallC : C ≤ 1 / 12)
    (hsmallD : D ≤ 1 / 4) :
    weightedMax μ eP er eω ≤ (3 / 4) * weightedMax μ dP dr dω := by
  let N := weightedMax μ dP dr dω
  obtain ⟨hPN, hrN, hωN⟩ := weightedMax_components μ dP dr dω
  have hN : 0 ≤ N := weightedMax_nonneg hdP
  have hpr : dr ≤ N / μ := (le_div_iff₀ hμ).2 (by simpa [N, mul_comm] using hrN)
  have hpω : dω ≤ N / μ := (le_div_iff₀ hμ).2 (by simpa [N, mul_comm] using hωN)
  have hp : eP ≤ (3 / 4) * N := by
    have h1 := mul_le_mul_of_nonneg_left hPN (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h2 := mul_le_mul_of_nonneg_left hpr hc
    have h3 := mul_le_mul_of_nonneg_right hsmallP (div_nonneg hN hμ.le)
    have he : μ / 12 * (N / μ) = N / 12 := by field_simp
    nlinarith
  have hr' : μ * er ≤ (1 / 2) * N := by
    have hsum : dω + dr ≤ 2 * N / μ := by
      rw [mul_div_assoc]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsum hD
    have harg : 0 ≤ 2 * N / μ := by positivity
    have h2 := mul_le_mul_of_nonneg_right hsmallD harg
    have h3 := mul_le_mul_of_nonneg_left hr hμ.le
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hμ.le
    have he : μ * (1 / 4 * (2 * N / μ)) = N / 2 := by field_simp; ring
    nlinarith
  have hω' : μ * eω ≤ (1 / 4) * N := by
    have h1 := mul_le_mul_of_nonneg_left hPN (mul_nonneg hμ.le hA)
    have h2 := mul_le_mul_of_nonneg_right hsmallA hN
    have h3 := mul_le_mul_of_nonneg_left hrN hB
    have h4 := mul_le_mul_of_nonneg_right hsmallB hN
    have h5 := mul_le_mul_of_nonneg_left hωN hC
    have h6 := mul_le_mul_of_nonneg_right hsmallC hN
    have h7 := mul_le_mul_of_nonneg_left hω hμ.le
    nlinarith
  exact max_le hp (max_le (by nlinarith) (by nlinarith))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.288): the prescribed
weight makes the P-contribution to the omega estimate exactly 1/12. -/
theorem gtAxcLipschitz_weight_choice {PiBound PiQ γ : ℝ}
    (hs : 0 < PiQ + 2 * γ * PiBound) :
    (12 * (PiQ + 2 * γ * PiBound))⁻¹ * (PiQ + 2 * γ * PiBound) = 1 / 12 := by
  field_simp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.305): both
coefficient-ratio bounds at kappa=1/50 are at most twice gamma. -/
theorem gtAxcLipschitz_ratio_bound {a b γ : ℝ}
    (_hb : 0 < b) (hγ : 0 ≤ γ) (hab : a / b ≤ γ) :
    AxcK.axcRho (1 / 50) * a / b ≤ 2 * γ := by
  have hρ : AxcK.axcRho (1 / 50) ≤ 2 := by norm_num [AxcK.axcRho]
  have hρ0 : 0 ≤ AxcK.axcRho (1 / 50) := by norm_num [AxcK.axcRho]
  calc
    AxcK.axcRho (1 / 50) * a / b = AxcK.axcRho (1 / 50) * (a / b) := by ring
    _ ≤ AxcK.axcRho (1 / 50) * γ := mul_le_mul_of_nonneg_left hab hρ0
    _ ≤ 2 * γ := mul_le_mul_of_nonneg_right hρ hγ

end CriticalCollapse.AxcLip
