module

public import CriticalCollapse.Proofs.Ria279.F2OffSourceFive
public import CriticalCollapse.Proofs.Ria279.C3PhiPointwiseSix
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ria279 Rij276

/-- R63B-4 K6a (RR-63B-STEPS L226), the off-centre twice-commuted
forcing and weighted wave on the same fields. The latter uses the crude
physical second lapse bound and the third radius estimate. -/
theorem r63b4_thirdScalarForcingPointwise {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c C : ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hD : D ⊆ D0)
    (hClose : ∀ q ∈ D, q ∈ closure (interior D))
    (hc : 1/2 ≤ c^2) (hc₁ : |c| ≤ 1) (hC : 1 ≤ C)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpOff : p.1 < p.2)
    (hr : 0 < r p) (hrU : r p ≤ |p.1|) (hRefR : 2*r p/3 ≤ radius p) :
    let U := |p.1|
    let V := |p.2|
    let X := (U/V)^(c^2)
    let Z := U^(c^2-1/2)*V^(-c^2-1/2)
    let F := scalarForcing D r c
    let f := fun q => φ q-phi c q
    let K := 21*C+(|Λ|/2)*(15/4)*C
    let M := (|Λ|/2)*C
    let Q := (K+2*C+C^2)+(|Λ|/4)*(8*C^2+2*C^2*(C+1))+
      (C+4*C*(M+C+2)+2*C*(7*C+2*M*C+3*M+4))
    U^2*X ≤ 1 →
    |r p-radius p| ≤ C*min (r p^3*X) (r p^2*U) →
    |partialV D r p-1/2| ≤ C*r p^2*X →
    |partialU D r p+1/2| ≤ C*min (r p^2*X) (r p*U) →
    |partialU D r p| ≤ 1 →
    |partialV D r p| ≤ 3/4 →
    |partialV D (partialV D r) p| ≤ C*r p*X*U/V →
    |partialU D (partialV D (partialV D r)) p| ≤ C*X*U/V →
    |partialV D (partialV D (partialV D r)) p| ≤ C*X*(U/V)^2 →
    Ω p ≤ C*X →
    |partialV D Ω p| ≤ C*X/V →
    |partialV D (partialV D Ω) p| ≤ C*X/V^2 →
    |F p| ≤ C*r p^2*Z →
    |partialV D F p| ≤ C*r p*X/V →
    |f p| ≤ C*min (r p^3*Z) (r p^2*Z*V) →
    |partialV D f p| ≤ C*r p^2*Z →
    |partialV D (partialV D f) p| ≤ C*r p*X/V →
    |partialV D (partialV D F) p| ≤ K*X*U/V^2 ∧
    |partialV D (partialV D (partialU D (partialV D
      (fun q => Real.sqrt (r q)*f q)))) p| ≤ Q*X*U/(Real.sqrt (r p)*V^2) := by
  intro U V X Z F f K M Q hsmall hRerr hRv hRu hRu₀ hRv₀ hRvv hRuvv hRvvv
    hΩ hΩv hΩvv hF hFv hf hfV hfVV
  have hp₀ := hD hp
  have hU : 0 < U := abs_pos.mpr (hp₀.1.trans_lt hp₀.2).ne
  have hV : 0 < V := abs_pos.mpr hp₀.2.ne
  have hVU : V ≤ U := by
    dsimp only [U,V]
    rw [abs_of_neg hp₀.2,abs_of_neg (hp₀.1.trans_lt hp₀.2)]
    exact neg_le_neg hp₀.1
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let G := (U*V)^(-(1:ℝ)/2)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hRG := (garfExact_radius_sign hp₀).2.1.mpr hpOff
  have hΩ' : |Ω p| ≤ C*X := by rw [abs_of_pos (hs.2.2.2.2.2.1 p hp)]; exact hΩ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMix : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
    linear_combination (hs.2.2.2.2.2.2 p hp).2.1/2
  have hMix' : |partialU D (partialV D r) p| ≤ M*r p*X := by
    rw [hMix,abs_mul,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_pos hr]
    calc
      _ ≤ (|Λ|/2)*(C*X)*r p := by gcongr
      _ = _ := by dsimp only [M]; ring
  have hCoeff := c2phiMain_coefficientDerivatives hs.2.1 hs.2.2.2.1 hp hRG.ne' (hClose p hp)
  rw [hMix] at hCoeff
  have hCoeff₂ := ribF2_coefficient_second hs hClose hp hRG.ne'
  have hBg := ribF2_backgroundJets hs.2.1 hD hClose hc₁ hp
  have hWeights := c2phiMain_backgroundWeights (d := c^2) hV hVU hc
  have hForce := ribF2_pointwise_of_inputs5 hr hRG hRefR hU hV hVU hrU hX hG
    hC₀ hC₀ hC₀ hC₀ hWeights.1 hWeights.2.1 hRerr hRv hRu hΩ' hΩv hRv₀
    hRvv hRvvv rfl rfl hCoeff.1 hCoeff.2 hCoeff₂.1 hCoeff₂.2
    hBg.1 hBg.2.1 hBg.2.2.1 hBg.2.2.2.1 hBg.2.2.2.2.1 hBg.2.2.2.2.2
    (ribF2_forcing_second hs hD hp hRG.ne')
  have hForce' : |partialV D (partialV D F) p| ≤ K*X*U/V^2 := by
    convert hForce using 1
    dsimp only [K]
    ring
  have hZT := (ribB15_weights (d := c^2) hV hVU).2.2.1
  have hZT' : Z ≤ X/V := (le_div_iff₀ hV).2 hZT
  have hsmall₁ : r p^2*X ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrU 2) hX).trans hsmall
  have hsmall₂ : r p*U*Z*V ≤ 1 := by
    calc
      _ = (r p*U)*(Z*V) := by ring
      _ ≤ (U*U)*X := by gcongr
      _ ≤ 1 := by simpa only [pow_two] using hsmall
  refine ⟨hForce',?_⟩
  have hPG2 := ribC3phi_PG2_pointwise6 hs hD hClose hp hpOff hr
    hU hV hVU hrU hX hZ hZT' hsmall₁ hsmall₂
    hC₀ hC₀ (show 0 ≤ K by dsimp [K]; positivity) hC₀ hC₀ hC₀ hC₀ hC₀
    hM hC₀ hC₀ hF hFv hForce'
    (by simpa only [mul_assoc] using hf.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₀))
    (by simpa only [mul_assoc] using hf.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀))
    hfV hfVV hΩ' hΩv hΩvv hRu₀ (hRv₀.trans (by norm_num))
    hMix' hRvv hRuvv hRvvv
  convert hPG2 using 1
  dsimp only [Q]
  ring

end CriticalCollapse.RrChainA
