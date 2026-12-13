module

public import CriticalCollapse.Proofs.RrChainC.C23
public import CriticalCollapse.Proofs.RiiOwnerB.Interpolation
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseIntegral

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set DoubleNull MeasureTheory

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.3, C2-Omega-u):
the frozen logarithmic lapse equation and the first-order scalar rows
give the mixed lapse estimate with the same constant on both sides. -/
theorem rr64b2Sides_secondMixedLapseEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U W a m C : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hW : 0 ≤ W) (hC : 0 ≤ C) (hΩ : |Ω p| ≤ C*U^a)
    (hφu : |partialU D φ p| ≤ C*U⁻¹)
    (hφV : |partialV D φ p| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1))) :
    |partialU D (partialV D (fun q => Real.log (Ω q))) p| ≤
      (|Λ|/2*C+C^2)*(U^a+W^(m-1)*U^(-(3/2):ℝ)) := by
  have hScale : U⁻¹*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) =
      U^a+W^(m-1)*U^(-(3/2):ℝ) := by
    rw [mul_add, show U⁻¹*(W^(m-1)*U^(-(1/2):ℝ)) =
      W^(m-1)*(U⁻¹*U^(-(1/2):ℝ)) by ring, ← Real.rpow_neg_one U,
      ← Real.rpow_add hU, ← Real.rpow_add hU,
      show (-1:ℝ)+ -(1/2) = -(3/2) by norm_num, show -1+(a+1)=a by ring]
    ring
  calc
    _ ≤ |Λ|/2*(C*U^a)+(C*U⁻¹)*(C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1))) :=
      rr64b2Sides_mixedLapseBound hSol hp hΩ hφu hφV
    _ ≤ (|Λ|/2*C)*(U^a+W^(m-1)*U^(-(3/2):ℝ)) +
        C^2*(U⁻¹*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1))) := by
      have H : 0 ≤ (|Λ|/2*C)*(W^(m-1)*U^(-(3/2):ℝ)) := by positivity
      linarith only [H]
    _ = _ := by rw [hScale]; ring

/-- RR-64-B2-SIDES (RR-64-B-C23 (4.2)): the differentiated lapse
wave equation on either side, in terms of within-domain derivatives. -/
theorem rr64b2Sides_differentiatedLapse {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D)) :
    partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p =
      Λ/2 * partialV D Ω p -
        partialU D (partialV D φ) p * partialV D φ p -
        partialU D φ p * partialV D (partialV D φ) p := by
  let L := fun q => Real.log (Ω q)
  have hL : ContDiffOn ℝ 3 L D :=
    hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hLV : ContDiffOn ℝ 2 (partialV D L) D :=
    contDiffOn_partialV hL hSol.2.1
  have hφ : ContDiffOn ℝ 3 φ D := hSol.2.2.2.2.1
  have hφU := (contDiffOn_partialU (n := 2) hφ hSol.2.1).differentiableOn (by norm_num) p hp
  have hφV := (contDiffOn_partialV (n := 2) hφ hSol.2.1).differentiableOn (by norm_num) p hp
  have hΩ := hSol.2.2.1.differentiableOn (by norm_num) p hp
  have heq : EqOn (partialU D (partialV D L))
      (fun q => Λ/2 * Ω q - partialU D φ q * partialV D φ q) D :=
    fun q hq => rr64b2Sides_mixedLapse hSol hq
  change partialU D (partialV D (partialV D L)) p = _
  have hprod : DifferentiableWithinAt ℝ
      (fun q => partialU D φ q * partialV D φ q) D p := hφU.mul hφV
  rw [partialU_partialV_comm hLV hSol.2.1 hp hi, partialV_congr heq hp,
    partialV_sub (hSol.2.1 p hp) (hΩ.const_mul (Λ/2)) hprod,
    GT03.partialV_const_mul _ (hSol.2.1 p hp) hΩ,
    partialV_mul (hSol.2.1 p hp) hφU hφV,
    ← partialU_partialV_comm (hφ.of_le (by norm_num)) hSol.2.1 hp hi]
  ring

/-- RR-64-B2-SIDES (RR-64-B-C23 §§4.4 and 5.2, C3-Omega-u):
the differentiated wave source has the two integrable weights. The
bound uses the lower-order scalar estimates and is uniform at the seam. -/
theorem rr64b2Sides_thirdMixedLapseEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U W T a m C K : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hWT : W^m ≤ K*T)
    (hΩ : |Ω p| ≤ C*U^a)
    (hL : |partialV D (fun q => Real.log (Ω q)) p| ≤
      C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)))
    (hφu : |partialU D φ p| ≤ C*U⁻¹)
    (hφV : |partialV D φ p| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)))
    (hφuV : |partialU D (partialV D φ) p| ≤ C*(W^(m-1)*U^(-(3/2):ℝ)+U^a))
    (hφVV : |partialV D (partialV D φ) p| ≤
      C*(W^(m-2)*U^(-(1/2):ℝ)+U^(2*a+2))) :
    |partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤
      C^2*(|Λ|/2*(2+K)+(K+4)+1) *
        (U^(2*a+1)+W^(m-2)*U^(-(3/2):ℝ)) := by
  let X := U^(2*a+1)
  let Y := W^(m-2)*U^(-(3/2):ℝ)
  let P := W^(m-1)*U^(-(1/2):ℝ)
  let Q := U^(a+1)
  let R := W^(m-1)*U^(-(3/2):ℝ)
  let S := U^a
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hPower : U^(a+1)*W ≤ 1 := calc
    _ ≤ 1*W := mul_le_mul_of_nonneg_right (Real.rpow_le_one hU.le hU₁ (by linarith)) hW.le
    _ ≤ 1 := by simpa using hW₁
  have hUp : U*U^(-(1/2):ℝ) ≤ 1 := by
    conv_lhs => lhs; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU, show (1:ℝ) + -(1/2) = 1/2 by norm_num]
    exact Real.rpow_le_one hU.le hU₁ (by norm_num)
  have hWP : W^m*U^(-(1/2):ℝ) ≤ K := calc
    _ ≤ (K*U)*U^(-(1/2):ℝ) :=
      mul_le_mul_of_nonneg_right (hWT.trans (mul_le_mul_of_nonneg_left hTU hK)) (by positivity)
    _ = K*(U*U^(-(1/2):ℝ)) := by ring
    _ ≤ K := mul_le_of_le_one_right hK hUp
  have hSQ : S*Q = X := by
    dsimp [S,Q,X]
    rw [← Real.rpow_add hU, show a+(a+1) = 2*a+1 by ring]
  have hSP : S*P = Y*(U^(a+1)*W) := by
    dsimp only [S,P,Y]
    calc
      _ = (U^a*U^(-(1/2):ℝ))*W^(m-1) := by ring
      _ = (U^(-(3/2):ℝ)*U^(a+1))*(W^(m-2)*W^(1:ℝ)) := by
        rw [← Real.rpow_add hU, ← Real.rpow_add hU, ← Real.rpow_add hW]
        rw [show a+ -(1/2) = -(3/2)+(a+1) by ring, show m-2+1=m-1 by ring]
      _ = _ := by rw [Real.rpow_one]; ring
  have hRQ : R*Q = S*P := by
    dsimp only [R,Q,S,P]
    calc
      _ = W^(m-1)*(U^(-(3/2):ℝ)*U^(a+1)) := by ring
      _ = W^(m-1)*(U^a*U^(-(1/2):ℝ)) := by
        rw [← Real.rpow_add hU, ← Real.rpow_add hU]
        congr 2
        ring
      _ = _ := by ring
  have hRP : R*P = Y*(W^m*U^(-(1/2):ℝ)) := by
    dsimp [R,P,Y]
    calc
      _ = (W^(m-1)*W^(m-1))*(U^(-(3/2):ℝ)*U^(-(1/2):ℝ)) := by ring
      _ = (W^(m-2)*W^m)*(U^(-(3/2):ℝ)*U^(-(1/2):ℝ)) := by
        rw [← Real.rpow_add hW, ← Real.rpow_add hW, show m-1+(m-1) = m-2+m by ring]
      _ = _ := by ring
  have hφprod : (R+S)*(P+Q) ≤ (K+4)*(X+Y) := by
    have h₁ := mul_le_mul_of_nonneg_left hWP hY
    have h₂ := mul_le_of_le_one_right hY hPower
    rw [add_mul, mul_add, mul_add, hSP, hSQ, hRP, hRQ, hSP]
    nlinarith only [h₁,h₂,hX,hY,mul_nonneg hK hX]
  have hκ : W^(m/2)*T^(-(1/2):ℝ) ≤ 1+K := by
    have hSquare : (W^(m/2)*T^(-(1/2):ℝ))^2 ≤ K := by
      rw [mul_pow,pow_two (W^(m/2)),pow_two (T^(-(1/2):ℝ)),
        ← Real.rpow_add hW, ← Real.rpow_add hT,
        show m/2+m/2=m by ring, show -(1/2:ℝ)+ -(1/2) = -1 by norm_num,
        Real.rpow_neg_one, ← div_eq_mul_inv]
      exact (div_le_iff₀ hT).mpr hWT
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hSquare,hK,sq_nonneg K]
  have hM : W^(m-1)*T^(-(1/2):ℝ) ≤ (1+K)*W^((m-2)*(1/2)) := calc
    _ = (W^(m/2)*T^(-(1/2):ℝ))*W^((m-2)*(1/2)) := by
      rw [mul_right_comm, ← Real.rpow_add hW,show m/2+(m-2)*(1/2) = m-1 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκ (by positivity)
  have hωprod : S*(Q+W^(m-1)*T^(-(1/2):ℝ)) ≤ (2+K)*(X+Y) := by
    rw [mul_add,hSQ]
    have h := RiiOwnerB.mixedMonomial_interpolate (q := a) hU hU₁ hW
      (by positivity : 0 ≤ 1+K) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by ring_nf; linarith) hM
    have hh : S*(W^(m-1)*T^(-(1/2):ℝ)) ≤ (1+K)*(X+Y) := by
      simpa only [S,X,Y,mul_comm (U^(-(3/2):ℝ)),add_comm] using h
    nlinarith only [hh,hY]
  have hφprod₂ : U⁻¹*(W^(m-2)*U^(-(1/2):ℝ)+U^(2*a+2)) = X+Y := by
    dsimp [X,Y]
    rw [mul_add, show U⁻¹*(W^(m-2)*U^(-(1/2):ℝ)) =
      W^(m-2)*(U⁻¹*U^(-(1/2):ℝ)) by ring, ← Real.rpow_neg_one U,
      ← Real.rpow_add hU, ← Real.rpow_add hU,
      show (-1:ℝ)+ -(1/2) = -(3/2) by norm_num, show -1+(2*a+2) = 2*a+1 by ring]
    ring
  have hΩV : partialV D Ω p = Ω p * partialV D (fun q => Real.log (Ω q)) p := by
    rw [GT03.partialV_log (hSol.2.1 p hp)
      (hSol.2.2.1.differentiableOn (by norm_num) p hp)
      (hSol.2.2.2.2.2.1 p hp).ne', ← mul_assoc,
      mul_inv_cancel₀ (hSol.2.2.2.2.2.1 p hp).ne', one_mul]
  have htop₁ : |Λ/2*partialV D Ω p| ≤ (|Λ|/2*C^2)*((2+K)*(X+Y)) := by
    rw [hΩV,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul]
    calc
      _ ≤ |Λ|/2*((C*S)*(C*(Q+W^(m-1)*T^(-(1/2):ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hΩ hL (abs_nonneg _) (by positivity)) (by positivity)
      _ = (|Λ|/2*C^2)*(S*(Q+W^(m-1)*T^(-(1/2):ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hωprod (by positivity)
  have htop₂ : |partialU D (partialV D φ) p * partialV D φ p| ≤ C^2*((K+4)*(X+Y)) := by
    rw [abs_mul]
    calc
      _ ≤ (C*(R+S))*(C*(P+Q)) := mul_le_mul hφuV hφV (abs_nonneg _) (by positivity)
      _ = C^2*((R+S)*(P+Q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hφprod (by positivity)
  have htop₃ : |partialU D φ p * partialV D (partialV D φ) p| ≤ C^2*(X+Y) := by
    rw [abs_mul]
    calc
      _ ≤ (C*U⁻¹)*(C*(W^(m-2)*U^(-(1/2):ℝ)+U^(2*a+2))) :=
        mul_le_mul hφu hφVV (abs_nonneg _) (by positivity)
      _ = _ := by rw [← hφprod₂]; ring
  rw [rr64b2Sides_differentiatedLapse hSol hp hi]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add htop₁ htop₂)) htop₃).trans ?_
  change _ ≤ C^2*(|Λ|/2*(2+K)+(K+4)+1)*(X+Y)
  ring_nf
  exact le_rfl

/-- RR-64-B2-SIDES (RR-64-B-C23 (4.2)): integrate the differentiated
wave equation at fixed outgoing coordinate, keeping the endpoints on
the actual side domain and the matching-curve value as a partial jet. -/
theorem rr64b2Sides_secondLapseTransport {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u s W : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hus : u ≤ s)
    (hseg : ∀ t ∈ Icc u s, (t,W) ∈ D ∩ closure (interior D)) :
    let L₂ := partialV D (partialV D (fun q => Real.log (Ω q)))
    L₂ (u,W) = L₂ (s,W) + ∫ t in s..u,
      (Λ/2*partialV D Ω (t,W) -
        partialU D (partialV D φ) (t,W)*partialV D φ (t,W) -
        partialU D φ (t,W)*partialV D (partialV D φ) (t,W)) := by
  intro L₂
  have hL : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hL₂ : ContDiffOn ℝ 1 L₂ D :=
    contDiffOn_partialV (contDiffOn_partialV hL hSol.2.1) hSol.2.1
  rw [RiiOwnerB.partialU_integral hSol.2.1 hL₂ hus (fun t ht => (hseg t ht).1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_comm, uIcc_of_le hus] at ht
  exact rr64b2Sides_differentiatedLapse hSol (hseg t ht).1 (hseg t ht).2

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.4, C2-Omega-V): the two
integrable source powers and the matching-curve jet give the second
outgoing lapse bound on either closed side with one explicit constant. -/
theorem rr64b2Sides_secondLapseEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u s V W a m B G : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hus : u ≤ s) (hs : s < 0)
    (hseg : ∀ t ∈ Icc u s, (t,V) ∈ D)
    (ha : 0 ≤ a) (hW : 0 ≤ W) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (htrace : |partialV D (partialV D (fun q => Real.log (Ω q))) (s,V)| ≤
      B*W^(m-2)*|s|^(-(1/2):ℝ))
    (hsource : ∀ t ∈ Icc u s,
      |partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) (t,V)| ≤
        G*((-t)^(2*a+1)+W^(m-2)*(-t)^(-(3/2):ℝ))) :
    |partialV D (partialV D (fun q => Real.log (Ω q))) (u,V)| ≤
      (2*B+2*G)*(|u|^(2*a+2)+W^(m-2)*|s|^(-(1/2):ℝ)) := by
  let F := partialV D (partialV D (fun q => Real.log (Ω q)))
  have hL : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hF : ContDiffOn ℝ 1 F D :=
    contDiffOn_partialV (contDiffOn_partialV hL hSol.2.1) hSol.2.1
  have hTransport := RiiOwnerB.partialU_integral hSol.2.1 hF hus hseg
  have hPow : (m-1)-1 = m-2 := by ring
  have hStep := RiiOwnerB.outgoing_lapse_integral_bound
    (N := m-1) (q := 2*a+1) (Y := W) hus hs (by linarith) hW hB hG hTransport
    (by simpa only [hPow,mul_assoc] using htrace)
    (by simpa only [hPow] using hsource)
  have hExp : 2*a+1+1 = 2*a+2 := by ring
  exact (le_add_of_nonneg_right (abs_nonneg (F (s,V)))).trans
    (by simpa only [hPow,hExp] using hStep)

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.4, C2-Omega-V): application
on a fixed corrected-chart slice with the first-order and second-scalar
rows and the matching-curve lapse jet. The constant is the same on both
sides because it depends only on the input coefficients. -/
theorem rr64b2Sides_secondLapseFromScalarRows {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u s V a m C K B : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hus : u ≤ s) (hs : s < 0) (hu : |u| ≤ 1) (hV : V < 0) (hV₁ : |V| ≤ 1)
    (hseg : ∀ t ∈ Icc u s, (t,V) ∈ D ∩ closure (interior D))
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hCurve : |V|^m ≤ K*|s|)
    (htrace : |partialV D (partialV D (fun q => Real.log (Ω q))) (s,V)| ≤
      B*|V|^(m-2)*|s|^(-(1/2):ℝ))
    (hRows : ∀ t ∈ Icc u s,
      |Ω (t,V)| ≤ C*|t|^a ∧
      |partialV D (fun q => Real.log (Ω q)) (t,V)| ≤
        C*(|t|^(a+1)+|V|^(m-1)*|s|^(-(1/2):ℝ)) ∧
      |partialU D φ (t,V)| ≤ C*|t|⁻¹ ∧
      |partialV D φ (t,V)| ≤ C*(|V|^(m-1)*|t|^(-(1/2):ℝ)+|t|^(a+1)) ∧
      |partialU D (partialV D φ) (t,V)| ≤
        C*(|V|^(m-1)*|t|^(-(3/2):ℝ)+|t|^a) ∧
      |partialV D (partialV D φ) (t,V)| ≤
        C*(|V|^(m-2)*|t|^(-(1/2):ℝ)+|t|^(2*a+2))) :
    let G := C^2*(|Λ|/2*(2+K)+(K+4)+1)
    |partialV D (partialV D (fun q => Real.log (Ω q))) (u,V)| ≤
      (2*B+2*G)*(|u|^(2*a+2)+|V|^(m-2)*|s|^(-(1/2):ℝ)) := by
  intro G
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  apply rr64b2Sides_secondLapseEstimate (W := |V|) hSol hus hs (fun t ht => (hseg t ht).1) ha (abs_nonneg V) hB hG htrace
  intro t ht
  have ht0 : t < 0 := ht.2.trans_lt hs
  have ht₁ : |t| ≤ 1 := by
    have htu := ht.1
    rw [abs_of_neg ht0]
    rw [abs_of_neg (hus.trans_lt hs)] at hu
    linarith only [htu,hu]
  have hst : |s| ≤ |t| := by
    rw [abs_of_neg hs,abs_of_neg ht0]
    linarith only [ht.2]
  obtain ⟨HΩ,HL,Hφu,HφV,HφuV,HφVV⟩ := hRows t ht
  simpa only [abs_of_neg ht0] using
    rr64b2Sides_thirdMixedLapseEstimate hSol (hseg t ht).1 (hseg t ht).2
      (abs_pos.mpr ht0.ne) ht₁ (abs_pos.mpr hV.ne) hV₁ (abs_pos.mpr hs.ne)
      hst ha hC hK hCurve HΩ HL Hφu HφV HφuV HφVV

end CriticalCollapse.RrChainC
