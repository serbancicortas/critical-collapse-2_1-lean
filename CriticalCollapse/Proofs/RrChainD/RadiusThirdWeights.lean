module

public import CriticalCollapse.Proofs.RrChainD.RadiusWeights
public import CriticalCollapse.Proofs.RrChainC.DTUniform

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5, G4r-alg): both
lapse products in the actual third-radius identity fit the complete R3
weight, for every real m>=4 and including the zero outgoing edge. -/
theorem strip2G_thirdRadiusLapseProducts {U W a m : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) :
    (U^(2*a+3)+U^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) *
        (U^(a+1)+W^(m-1-m/(a+2))) ≤
      3*(U^(3*a+4)+U^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)) ∧
    (U^(a+2)+W^(2*m-1))*(U^(2*a+2)+W^(m-2-m/(a+2))) ≤
      2*(U^(3*a+4)+U^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)) := by
  let q := m/(a+2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have he1 : 0 ≤ m-1-q := by linarith
  have he2 : 0 ≤ m-2-q := by linarith
  have he3 : 0 ≤ 2*m-3 := by linarith
  have U1 : U^(2*a+3)*U^(a+1) = U^(3*a+4) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have U2 : U^(a+2)*U^(2*a+2) = U^(3*a+4) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hUa : U^(a+1) ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith)
  have hUaa : U^(2*a+2) ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith)
  have hUcross : U^(2*a+3) ≤ U^(a+2) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hWcross : W^(m-1-q) ≤ W^(m-2-q) :=
    Real.rpow_le_rpow_of_exponent_ge' hW hW1 he2 (by linarith)
  have H2 : U^(2*a+3)*W^(m-1-q) ≤ U^(a+2)*W^(m-2-q) := by gcongr
  have H3 : U^(a+2)*W^(m-1-q)*U^(a+1) ≤ U^(a+2)*W^(m-2-q) := by
    calc
      _ = U^(2*a+3)*W^(m-1-q) := by
        have H : U^(a+2)*U^(a+1) = U^(2*a+3) := by rw [← Real.rpow_add hU]; congr 1; ring
        rw [← H]
        ring
      _ ≤ _ := H2
  have HW4 : W^(m-1-q)*W^(m-1-q) ≤ W^(m-2-q) := by
    rw [← Real.rpow_add_of_nonneg hW he1 he1]
    exact Real.rpow_le_rpow_of_exponent_ge' hW hW1 he2 (by linarith)
  have H4 : U^(a+2)*W^(m-1-q)*W^(m-1-q) ≤ U^(a+2)*W^(m-2-q) := by
    have H := mul_le_mul_of_nonneg_left HW4 (Real.rpow_nonneg hU.le (a+2))
    nlinarith only [H]
  have HW5 : W^(2*m-2) ≤ W^(2*m-3) :=
    Real.rpow_le_rpow_of_exponent_ge' hW hW1 he3 (by linarith)
  have H5 : W^(2*m-2)*U^(a+1) ≤ W^(2*m-3) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hW _) hUa).trans HW5
  have H6 : W^(2*m-2)*W^(m-1-q) ≤ W^(2*m-3) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) he1]
    exact Real.rpow_le_rpow_of_exponent_ge' hW hW1 he3 (by linarith)
  have H7 : W^(2*m-1)*U^(2*a+2) ≤ W^(2*m-3) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hW _) hUaa).trans
      (Real.rpow_le_rpow_of_exponent_ge' hW hW1 he3 (by linarith))
  have H8 : W^(2*m-1)*W^(m-2-q) ≤ W^(2*m-3) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) he2]
    exact Real.rpow_le_rpow_of_exponent_ge' hW hW1 he3 (by linarith)
  have N1 : 0 ≤ U^(3*a+4) := by positivity
  have N2 : 0 ≤ U^(a+2)*W^(m-2-q) := by positivity
  have N3 : 0 ≤ W^(2*m-3) := by positivity
  change _ ≤ 3*(U^(3*a+4)+U^(a+2)*W^(m-2-q)+W^(2*m-3)) ∧
    _ ≤ 2*(U^(3*a+4)+U^(a+2)*W^(m-2-q)+W^(2*m-3))
  constructor
  · nlinarith only [U1,H2,H3,H4,H5,H6,N1,N3]
  · nlinarith only [U2,H7,H8,N1,N2]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5, G4-r): the full
weighted third-radius row from the actual Raychaudhuri identity and the
preceding G/lapse rows. Its coefficient is explicit and independent of
the cone and epsilon. -/
theorem strip2G_radiusThirdBound {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) {a m K C : ℝ}
    (hU : 0 < |p.1|) (hU1 : |p.1| ≤ 1) (hW1 : |p.2| ≤ 1)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hwidth : |p.2|^(m/(a+2)) ≤ K*|p.1|^((1 : ℝ)/2))
    (hrV : |partialV D r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hrVV : |partialV D (partialV D r) p| ≤ C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)))
    (hl : |partialV D (fun q => Real.log (Ω q)) p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))))
    (hll : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2-m/(a+2))))
    (hr : |r p| ≤ C*|p.1|)
    (hf : |partialV D φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hff : |partialV D (partialV D φ) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2))) :
    |partialV D (partialV D (partialV D r)) p| ≤
      (5*C^2+72*C^3*K^6)*
        (|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(m-2-m/(a+2))+|p.2|^(2*m-3)) := by
  let U := |p.1|
  let W := |p.2|
  let R3 := U^(3*a+4)+U^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
  have H := strip2G_thirdRadiusLapseProducts hU hU1 (abs_nonneg p.2) hW1 ha hm
  have Hdata := RrChainC.strip2Dt_powerProducts_closed hK hU hU1 (abs_nonneg p.2) hW1 ha hm hwidth
  have hK24 : 6*K^4 ≤ 24*K^6 := by
    have H := pow_le_pow_right₀ hK (by norm_num : 4 ≤ (6 : ℕ))
    have H0 : 0 ≤ K^6 := by positivity
    linarith only [H,H0]
  have hK2 : 2*K^4 ≤ 24*K^6 := by
    have H := pow_le_pow_right₀ hK (by norm_num : 4 ≤ (6 : ℕ))
    have H0 : 0 ≤ K^6 := by positivity
    linarith only [H,H0]
  have E1 : |partialV D (partialV D r) p * partialV D (fun q => Real.log (Ω q)) p| ≤ 3*C^2*R3 := by
    rw [abs_mul]
    have E := mul_le_mul hrVV hl (abs_nonneg _) (by positivity)
    have F := mul_le_mul_of_nonneg_left H.1 (sq_nonneg C)
    dsimp only [R3,U,W]
    nlinarith only [E,F]
  have E2 : |partialV D r p * partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ 2*C^2*R3 := by
    rw [abs_mul]
    have E := mul_le_mul hrV hll (abs_nonneg _) (by positivity)
    have F := mul_le_mul_of_nonneg_left H.2 (sq_nonneg C)
    dsimp only [R3,U,W]
    nlinarith only [E,F]
  have hfsq : (partialV D φ p)^2 ≤ C^2*(U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2))^2 := by
    have E := mul_self_le_mul_self (abs_nonneg (partialV D φ p)) hf
    simpa only [mul_pow,sq_abs,← pow_two] using E
  have E3 : |partialV D r p*(partialV D φ p)^2| ≤ 24*C^3*K^6*R3 := by
    simp only [abs_mul,abs_pow,sq_abs]
    have E := mul_le_mul hrV hfsq (sq_nonneg _) (by positivity)
    have F := mul_le_mul_of_nonneg_left Hdata.2.2.1 (pow_nonneg hC 3)
    have F' := mul_le_mul_of_nonneg_left hK24 (by positivity : 0 ≤ C^3*R3)
    dsimp only [R3,U,W] at *
    nlinarith only [E,F,F']
  have E4 : |2*r p*partialV D φ p*partialV D (partialV D φ) p| ≤ 48*C^3*K^6*R3 := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have E := mul_le_mul (mul_le_mul hr hf (abs_nonneg _) (by positivity)) hff
      (abs_nonneg _) (by positivity)
    have F := mul_le_mul_of_nonneg_left Hdata.2.2.2.1 (pow_nonneg hC 3)
    have F' := mul_le_mul_of_nonneg_left hK2 (by positivity : 0 ≤ C^3*R3)
    dsimp only [R3,U,W] at *
    nlinarith only [E,F,F']
  rw [strip2G_radiusThird hsol hp]
  have ET := abs_sub (partialV D (partialV D r) p*partialV D (fun q => Real.log (Ω q)) p+
    partialV D r p*partialV D (partialV D (fun q => Real.log (Ω q))) p-
    partialV D r p*(partialV D φ p)^2) (2*r p*partialV D φ p*partialV D (partialV D φ) p)
  have ET2 := abs_sub (partialV D (partialV D r) p*partialV D (fun q => Real.log (Ω q)) p+
    partialV D r p*partialV D (partialV D (fun q => Real.log (Ω q))) p) (partialV D r p*(partialV D φ p)^2)
  have ET3 := abs_add_le (partialV D (partialV D r) p*partialV D (fun q => Real.log (Ω q)) p)
    (partialV D r p*partialV D (partialV D (fun q => Real.log (Ω q))) p)
  change _ ≤ (5*C^2+72*C^3*K^6)*R3
  nlinarith only [E1,E2,E3,E4,ET,ET2,ET3]

end CriticalCollapse.RrChainD
