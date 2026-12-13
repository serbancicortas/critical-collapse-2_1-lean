module

public import CriticalCollapse.Proofs.Ria279.F2PointwiseFive
public import CriticalCollapse.Proofs.Ria279.F2ForcingIdentityFive
public import CriticalCollapse.Proofs.Ria279.F2BackgroundFive

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact Ri211 Ria279 Rij276

/-- R63B-4 K6a (RR-63B-STEPS §5.2). The second outgoing
forcing derivative on the clipped domain uses the crude first physical
lapse jet and the third radius jet, including when the latter was obtained
using the seam anomaly. -/
theorem r63b4_scalarForcingSecondOutgoingDerivative {D : Set (ℝ × ℝ)}
    {Λ c C J L B : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hD : D ⊆ D0)
    (hp : p ∈ D) (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    (hOff : p.1 < p.2) (hc : 1/2 ≤ c^2) (hc₁ : c^2 ≤ 1)
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hr : 0 < r p) (hG : 2*r p/3 ≤ radius p) (hRU : r p ≤ |p.1|) :
    let U := |p.1|
    let V := |p.2|
    let X := (U/V)^(c^2)
    |r p-radius p| ≤ C*min ((r p)^3*X) ((r p)^2*U) →
    |partialV D r p-1/2| ≤ C*(r p)^2*X →
    |partialU D r p+1/2| ≤ C*min ((r p)^2*X) (r p*U) →
    Ω p ≤ C*X → |partialV D Ω p| ≤ L*X/V → |partialV D r p| ≤ 3/4 →
    |partialV D (partialV D r) p| ≤ J*r p*(U/V)^(c^2+1) →
    |partialV D (partialV D (partialV D r)) p| ≤ B*(U/V)^(c^2+2) →
    let CP := 2*C+(|Λ|/2)*C
    let CQ := 2*C+J
    let CS := J+2*C
    let CW := (|Λ|/2)*(L+3*C/4)
    |partialV D (partialV D (scalarForcing D r c)) p| ≤
      (CS+CW+2*CP+4*C+CS+B+2*CQ)*U^(c^2+1)*V^(-c^2-2) := by
  intro U V X hErr hRv hRu hΩ hΩv hR₁ hR₂ hR₃ CP CQ CS CW
  have hU : 0 < U := abs_pos.mpr (hOff.trans (hD hp).2).ne
  have hV : 0 < V := abs_pos.mpr (hD hp).2.ne
  have hVU : V ≤ U := by
    dsimp only [V,U]
    rw [abs_of_neg (hD hp).2,abs_of_neg (hOff.trans (hD hp).2)]
    exact neg_le_neg hOff.le
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let W := (U*V)^(-(1:ℝ)/2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hRG := (garfExact_radius_sign (hD hp)).2.1.mpr hOff
  have hPow₁ : (U/V)^(c^2+1) = X*U/V := by
    dsimp only [X]
    rw [Real.rpow_add_one (div_pos hU hV).ne']
    ring
  have hPow₂ : (U/V)^(c^2+2) = X*(U/V)^2 := by
    dsimp only [X]
    rw [Real.rpow_add (div_pos hU hV),Real.rpow_two]
  have hR₂' : |partialV D (partialV D r) p| ≤ J*r p*X*U/V :=
    hR₂.trans_eq (by rw [hPow₁]; ring)
  have hR₃' : |partialV D (partialV D (partialV D r)) p| ≤ B*X*(U/V)^2 :=
    hR₃.trans_eq (by rw [hPow₂]; ring)
  have hΩ' : |Ω p| ≤ C*X := by rw [abs_of_pos (hs.2.2.2.2.2.1 p hp)]; exact hΩ
  have hCoeff := c2phiMain_coefficientDerivatives hs.2.1 hs.2.2.2.1 hp hRG.ne' (hcl p hp)
  have hWave : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
    linear_combination (hs.2.2.2.2.2.2 p hp).2.1/2
  rw [hWave] at hCoeff
  have hCoeff₂ := ribF2_coefficient_second hs hcl hp hRG.ne'
  have hcAbs : |c| ≤ 1 := by rwa [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
  have bg := ribF2_backgroundJets hs.2.1 hD hcl hcAbs hp
  have bw := c2phiMain_backgroundWeights (d := c^2) hV hVU hc
  have h := ribF2_pointwise_of_inputs5 hr hRG hG hU hV hVU hRU hX hW hC hJ hL hB
    bw.1 bw.2.1 hErr hRv hRu hΩ' hΩv hR₁ hR₂' hR₃' rfl rfl hCoeff.1 hCoeff.2
    hCoeff₂.1 hCoeff₂.2 bg.1 bg.2.1 bg.2.2.1 bg.2.2.2.1 bg.2.2.2.2.1 bg.2.2.2.2.2
    (ribF2_forcing_second hs hD hp hRG.ne')
  have hWeight : X*U/V^2 = U^(c^2+1)*V^(-c^2-2) := by
    dsimp only [X]
    rw [Real.div_rpow hU.le hV.le,Real.rpow_add_one hU.ne',Real.rpow_sub hV,Real.rpow_two,
      Real.rpow_neg hV.le]
    ring
  exact h.trans_eq (by rw [mul_assoc,mul_div_assoc,hWeight]; dsimp [CP,CQ,CS,CW]; ring)

end CriticalCollapse.Prio7
