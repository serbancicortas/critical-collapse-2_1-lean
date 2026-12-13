module

public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds
public import CriticalCollapse.Proofs.RiiEps.SecondLapseKernel

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

private theorem third_radius_kernel {U t a n K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 1/2 ≤ a) (hn : 4 ≤ n) (hK : 1 ≤ K)
    (hw : t^n ≤ K*U^((a+2)/2)) :
    let d := n/(a+2)
    let D := U^(a+2)+t^(2*n-1)
    let L1 := U^(a+1)+t^(n-1-d)
    let L2 := U^(2*a+2)+t^(n-2-d)
    let R2 := U^(2*a+3)+U^(a+2)*t^(n-1-d)+t^(2*n-2)
    let P1 := U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ)
    let P2 := U^(2*a+2)+t^(n-2)*U^(-(1/2) : ℝ)
    L2*D+L1*R2+D*P1^2+2*U*P1*P2 ≤
      (8+2*K+2*K^2)*(U^(3*a+4)+U^(a+2)*t^(n-2-d)+t^(2*n-3)) := by
  intro d D L1 L2 R2 P1 P2
  have ha0 : 0 ≤ a := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hd : d < n-2 := by
    dsimp [d]
    apply (div_lt_iff₀ (by linarith : 0 < a+2)).mpr
    nlinarith [mul_pos (show 0 < a by linarith) (show 0 < n-2 by linarith)]
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hsmall : t^d*U^(-(1/2) : ℝ) ≤ K := strip_width_root_le hU ht ha0 hK hw
  have htcomp {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) : t^p ≤ t^q := by
    rcases eq_or_lt_of_le ht with hz | hz
    · subst t
      rw [Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow hq.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hqp
  have hUcomp {p q : ℝ} (hqp : q ≤ p) : U^p ≤ U^q :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 hqp
  have hUprod (p q e : ℝ) (he : p+q=e) : U^p*U^q = U^e := by
    rw [← Real.rpow_add hU,he]
  have htail {p : ℝ} (hp : 0 < p) :
      t^p*U^(-(1/2) : ℝ) ≤ K*t^(p-d) := by
    rw [show t^p = t^(p-d)*t^d by
      rw [← Real.rpow_add' ht (by linarith : p-d+d ≠ 0)]
      congr 1; ring, mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  let Y := U^(3*a+4)
  let X := U^(a+2)
  let E := t^(n-2-d)
  let F := t^(n-1-d)
  let Z := t^(2*n-3)
  let A := U^(a+1)
  let B := U^(2*a+2)
  let R := U^(2*a+3)
  let H := t^(2*n-1)
  let I := t^(2*n-2)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hE1 : E ≤ 1 := by dsimp [E]; exact Real.rpow_le_one ht ht1 (by linarith)
  have hFE : F ≤ E := htcomp (by linarith) (by linarith)
  have hF1 := hFE.trans hE1
  have hA1 : A ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith)
  have hB1 : B ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith)
  have hRX : R ≤ X := hUcomp (by linarith)
  have hHZ : H ≤ Z := htcomp (by linarith) (by linarith)
  have hIZ : I ≤ Z := htcomp (by linarith) (by linarith)
  have hXB : X*B = Y := hUprod (a+2) (2*a+2) (3*a+4) (by ring)
  have hRA : R*A = Y := hUprod (2*a+3) (a+1) (3*a+4) (by ring)
  have hAA : A^2 = B := by rw [pow_two]; exact hUprod (a+1) (a+1) (2*a+2) (by ring)
  have hL2 : L2*D ≤ Y+X*E+2*Z := by
    change (B+E)*(X+H) ≤ _
    have h1 := (mul_le_of_le_one_left hH hB1).trans hHZ
    have h2 := (mul_le_of_le_one_left hH hE1).trans hHZ
    linarith only [h1,h2,hXB]
  have hL1 : L1*R2 ≤ Y+3*(X*E)+2*Z := by
    change (A+F)*(R+X*F+I) ≤ _
    have h1 := mul_le_mul hFE hRX hR hE
    have h2 := (mul_le_of_le_one_left (mul_nonneg hX hF) hA1).trans
      (mul_le_mul_of_nonneg_left hFE hX)
    have h3 := (mul_le_of_le_one_left (mul_nonneg hX hF) hF1).trans
      (mul_le_mul_of_nonneg_left hFE hX)
    have h4 := (mul_le_of_le_one_left hI hA1).trans hIZ
    have h5 := (mul_le_of_le_one_left hI hF1).trans hIZ
    linarith only [h1,h2,h3,h4,h5,hRA]
  have hDP : D*P1^2 ≤ 2*Y+2*K^2*(X*E)+2*(1+K^2)*Z := by
    change (X+H)*(A+t^(n-1)*U^(-(1/2) : ℝ))^2 ≤ _
    have hQ : t^(n-1)*U^(-(1/2) : ℝ) ≤ K*F := htail (by linarith)
    have hQ0 : 0 ≤ t^(n-1)*U^(-(1/2) : ℝ) := by positivity
    have hp : (A+t^(n-1)*U^(-(1/2) : ℝ))^2 ≤ 2*B+2*K^2*(F^2) := by
      have he := pow_le_pow_left₀ (add_nonneg hA hQ0) (add_le_add le_rfl hQ) 2
      nlinarith only [he,sq_nonneg (A-K*F),hAA]
    have hF2E : F^2 ≤ E :=
      (pow_two F ▸ mul_le_of_le_one_left hF hF1 : F^2 ≤ F).trans hFE
    have hF21 := hF2E.trans hE1
    have h1 := mul_le_mul_of_nonneg_left hp (add_nonneg hX hH)
    have h2 := (mul_le_of_le_one_right hH hB1).trans hHZ
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF2E hX) (show 0 ≤ 2*K^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right hH hF21).trans hHZ) (show 0 ≤ 2*K^2 by positivity)
    linarith only [h1,h2,h3,h4,hXB]
  have hPP : U*P1*P2 ≤ Y+(K+1)*(X*E)+Z := by
    change U*(A+t^(n-1)*U^(-(1/2) : ℝ))*(B+t^(n-2)*U^(-(1/2) : ℝ)) ≤ _
    have h1 : U*A = X := by nth_rw 1 [← Real.rpow_one U]; exact hUprod 1 (a+1) (a+2) (by ring)
    have h2 : U*U^(-(1/2) : ℝ)*B = U^(2*a+5/2) := by
      nth_rw 1 [← Real.rpow_one U]
      dsimp only [B]
      rw [hUprod 1 _ (1/2) (by ring), hUprod _ _ (2*a+5/2) (by ring)]
    have h3 : U*(U^(-(1/2) : ℝ)*U^(-(1/2) : ℝ)) = 1 := by
      rw [hUprod _ _ (-1) (by norm_num),Real.rpow_neg_one,mul_inv_cancel₀ hU.ne']
    have h4 : t^(n-1)*t^(n-2) = Z := by
      dsimp [Z]
      rw [← Real.rpow_add' ht (by linarith : n-1+(n-2) ≠ 0)]
      congr 1; ring
    have hmix := mul_le_mul_of_nonneg_left (htail (show 0 < n-2 by linarith)) hX
    have hother : t^(n-1)*U^(2*a+5/2) ≤ X*E := by
      rw [mul_comm X E]
      exact mul_le_mul (htcomp (by linarith) (by linarith)) (hUcomp (by linarith))
        (by positivity) hE
    calc
      _ = (U*A)*B+(U*A)*(t^(n-2)*U^(-(1/2) : ℝ))+
          t^(n-1)*(U*U^(-(1/2) : ℝ)*B)+
          (t^(n-1)*t^(n-2))*(U*(U^(-(1/2) : ℝ)*U^(-(1/2) : ℝ))) := by ring
      _ ≤ _ := by
        rw [h1,hXB,h2,h3,h4,mul_one]
        change _ ≤ _
        linarith only [hmix,hother]
  change _ ≤ (8+2*K+2*K^2)*(Y+X*E+Z)
  have hrest : 0 ≤ (2+2*K+2*K^2)*Y+2*(X*E)+2*K*Z := by positivity
  linarith only [hL2,hL1,hDP,hPP,hrest]

/-- Graph node STRIP2-G, G4 for the radius (STRIP2-CLOSE §4.5):
the differentiated Raychaudhuri identity on the closed strip gives
the uniform third radial-null derivative estimate, including the seam. -/
theorem third_radius_from_solution {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {L U t a n K C : ℝ}
    (hsol : IsDoubleNullSolution 3 L D Omega2 r phi)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 1/2 ≤ a) (hn : 4 ≤ n) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hw : t^n ≤ K*U^((a+2)/2))
    (hr : |r p| ≤ C*U)
    (hrv : |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)))
    (hrvv : |partialV D (partialV D r) p| ≤
      C*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)))
    (hpv : |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ)))
    (hpvv : |partialV D (partialV D phi) p| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2) : ℝ)))
    (hlv : |partialV D (fun q => Real.log (Omega2 q)) p| ≤ C*(U^(a+1)+t^(n-1-n/(a+2))))
    (hlvv : |partialV D (partialV D (fun q => Real.log (Omega2 q))) p| ≤
      C*(U^(2*a+2)+t^(n-2-n/(a+2)))) :
    |partialV D (partialV D (partialV D r)) p| ≤
      (C^3*(8+2*K+2*K^2))*(U^(3*a+4)+U^(a+2)*t^(n-2-n/(a+2))+t^(2*n-3)) := by
  rw [RiiOwnerC.radius_vvv hsol hp]
  have hb := RiiOwnerC.radiusThird_polynomial_bound hC hU.le
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hr hrv hrvv hpv hpvv hlv hlvv
  exact hb.trans ((mul_le_mul_of_nonneg_left
    (third_radius_kernel hU hU1 ht ht1 ha hn hK hw) (by positivity)).trans_eq (by ring))

end CriticalCollapse.RiiEps
