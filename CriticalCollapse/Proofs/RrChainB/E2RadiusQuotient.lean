module

public import CriticalCollapse.Proofs.RrChainB.SourceLogGamma

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- RR-63-DC2-E2 §4.4: compare the two radius quotients and their
outgoing derivatives with constants controlled by the lower bound of
the outgoing radius derivatives. This algebra includes zero radius. -/
theorem rr63Dc2E2_radiusQuotientMajorants
    {r R p P b B : ℝ} (hr : 0 ≤ r) (hp : 1/4 ≤ p) (hP : 1/4 ≤ P) :
    |R/P-r/p| ≤ 4*|R-r|+16*r*|P-p| ∧
    |R*B/P^2-r*b/p^2| ≤ 16*|R-r| *|B|+16*r*|B-b|+128*r*|b| *|P-p| := by
  have hp0 : 0 < p := by linarith only [hp]
  have hP0 : 0 < P := by linarith only [hP]
  have hp4 : p⁻¹ ≤ 4 := by rw [← one_div,div_le_iff₀ hp0]; linarith only [hp]
  have hP4 : P⁻¹ ≤ 4 := by rw [← one_div,div_le_iff₀ hP0]; linarith only [hP]
  have hpi := inv_nonneg.mpr hp0.le
  have hPi := inv_nonneg.mpr hP0.le
  have hinv : |P⁻¹-p⁻¹| ≤ 16*|P-p| := by
    rw [show P⁻¹-p⁻¹ = -(P-p)*(P⁻¹*p⁻¹) by field_simp; ring,abs_mul,abs_neg,
      abs_of_nonneg (mul_nonneg hPi hpi)]
    have H : P⁻¹*p⁻¹ ≤ 16 := by nlinarith only [mul_le_mul hP4 hp4 hpi (by norm_num : (0:ℝ) ≤ 4)]
    exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (by ring)
  have hP16 : (P⁻¹)^2 ≤ 16 := by nlinarith only [pow_le_pow_left₀ hPi hP4 2]
  have hInv2 : |(P⁻¹)^2-(p⁻¹)^2| ≤ 128*|P-p| := by
    rw [show (P⁻¹)^2-(p⁻¹)^2 = (P⁻¹-p⁻¹)*(P⁻¹+p⁻¹) by ring,
      abs_mul,abs_of_nonneg (add_nonneg hPi hpi)]
    have H : P⁻¹+p⁻¹ ≤ 8 := by linarith only [hP4,hp4]
    exact (mul_le_mul hinv H (add_nonneg hPi hpi)
      (by positivity : 0 ≤ 16*|P-p|)).trans_eq (by ring)
  constructor
  · rw [show R/P-r/p = (R-r)*P⁻¹+r*(P⁻¹-p⁻¹) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hPi]
    have h := mul_le_mul_of_nonneg_right hP4 (abs_nonneg (R-r))
    have h' := mul_le_mul_of_nonneg_left hinv hr
    nlinarith only [h,h']
  · rw [show R*B/P^2-r*b/p^2 =
      (R-r)*B*(P⁻¹)^2+r*(B-b)*(P⁻¹)^2+r*b*((P⁻¹)^2-(p⁻¹)^2) by
        simp only [div_eq_mul_inv,inv_pow]; ring]
    let A1 := (R-r)*B*(P⁻¹)^2
    let A2 := r*(B-b)*(P⁻¹)^2
    let A3 := r*b*((P⁻¹)^2-(p⁻¹)^2)
    refine ((abs_add_le (A1+A2) A3).trans (add_le_add (abs_add_le A1 A2) (le_refl |A3|))).trans ?_
    dsimp only [A1,A2,A3]
    simp only [abs_mul,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg (P⁻¹))]
    have h1 := mul_le_mul_of_nonneg_left hP16
      (show 0 ≤ |R-r| *|B| by positivity)
    have h2 := mul_le_mul_of_nonneg_left hP16 (show 0 ≤ r*|B-b| by positivity)
    have h3 := mul_le_mul_of_nonneg_left hInv2 (show 0 ≤ r*|b| by positivity)
    nlinarith only [h1,h2,h3]

/-- The derivative of the radius quotient difference in the frozen
within-domain convention. The constant terms in the two quotients cancel. -/
theorem rr63Dc2E2_radiusQuotientDerivative
    {D : Set (ℝ × ℝ)} {r R : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hz : z ∈ D)
    (hR : ContDiffOn ℝ 2 R D) (hr : ContDiffOn ℝ 2 r D)
    (hp : partialV D r z ≠ 0) (hP : partialV D R z ≠ 0) :
    partialV D (fun q => R q/partialV D R q-r q/partialV D r q) z =
      -(R z*partialV D (partialV D R) z/(partialV D R z)^2 -
        r z*partialV D (partialV D r) z/(partialV D r z)^2) := by
  have dr := hr.differentiableOn (by norm_num) z hz
  have dR := hR.differentiableOn (by norm_num) z hz
  have drv := differentiableWithinAt_partialV hr hD hz
  have dRv := differentiableWithinAt_partialV hR hD hz
  rw [partialV_sub (hD z hz) (Cont180.dwa_div dR dRv hP)
    (Cont180.dwa_div dr drv hp),Cont180.partialV_div' (hD z hz) hP dR dRv,
    Cont180.partialV_div' (hD z hz) hp dr drv]
  field_simp
  ring

/-- RR-63-DC2-E2 §4.4: the quotient and its within-domain outgoing
jet are controlled by the source radius differences. -/
theorem rr63Dc2E2_radiusQuotientOnDomain
    {D : Set (ℝ × ℝ)} {r R : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hz : z ∈ D) (hr : 0 ≤ r z)
    (hR3 : ContDiffOn ℝ 3 R D) (hr3 : ContDiffOn ℝ 3 r D)
    (hrv : 1/4 ≤ partialV D r z) (hRv : 1/4 ≤ partialV D R z) :
    let Qr := fun q => R q/partialV D R q-r q/partialV D r q
    let dr := radiusDifference r R
    |Qr z| ≤ 4*|dr z|+16*r z*|partialV D dr z| ∧
    |partialV D Qr z| ≤ 16*|dr z| *|partialV D (partialV D R) z|+
      16*r z*|partialV D (partialV D dr) z|+
      128*r z*|partialV D (partialV D r) z| *|partialV D dr z| := by
  intro Qr dr
  have dr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have dR2 : ContDiffOn ℝ 2 R D := hR3.of_le (by norm_num)
  have hdV := differentiableWithinAt_partialV dr2 hD hz
  have hDV := differentiableWithinAt_partialV dR2 hD hz
  have hp0 : 0 < partialV D r z := by linarith only [hrv]
  have hP0 : 0 < partialV D R z := by linarith only [hRv]
  have hrvEq : EqOn (partialV D dr) (fun q => partialV D R q-partialV D r q) D :=
    fun q hq => partialV_sub (hD q hq) (dR2.differentiableOn (by norm_num) q hq)
      (dr2.differentiableOn (by norm_num) q hq)
  have hrvvEq : partialV D (partialV D dr) z =
    partialV D (partialV D R) z-partialV D (partialV D r) z := by
    rw [partialV_congr hrvEq hz, partialV_sub (hD z hz) hDV hdV]
  have hgen := rr63Dc2E2_radiusQuotientMajorants
    (R := R z) (B := partialV D (partialV D R) z) (b := partialV D (partialV D r) z) hr hrv hRv
  have hId := rr63Dc2E2_radiusQuotientDerivative hD hz dR2 dr2 hp0.ne' hP0.ne'
  change partialV D Qr z = _ at hId
  rw [hrvEq hz,hrvvEq,hId,abs_neg]
  exact hgen

/-- RR-63-DC2-E2 §4.4: the C/DB radius weights and the normalized
epsilon radius bound give both radius quotient suppliers of the five-term
log-gamma estimate. -/
theorem rr63Dc2E2_weightedRadiusQuotient
    {r R p P b B U V X S Q K E W F : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (hU : U ≤ 1) (hV : 0 < V) (hX : 0 ≤ X)
    (hXS : X*V = U) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hK : 1 ≤ K)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hp : 1/4 ≤ p) (hP : 1/4 ≤ P)
    (hsmall : r*U*S ≤ W) (hsmall' : r^2*S ≤ W)
    (hdr : |R-r| ≤ F*E*r^2*U)
    (hdv : |P-p| ≤ F*E*r^2*S*Q)
    (hdvv : |B-b| ≤ F*E*K*r*X*S*Q)
    (hb : |b| ≤ F*r*X*S) (hB : |B| ≤ F*K*r*X*S*Q) :
    |R/P-r/p| ≤ 20*F*E*(r^2*U+r^3*S*Q) ∧
    |R*B/P^2-r*b/p^2| ≤ ((16*F^2+16*F+128*F^2*W)*W)*E*K*r/V*Q := by
  have hU0 := hr.trans hrU
  have hr1 := hrU.trans hU
  have hK0 := zero_le_one.trans hK
  have hRU : r*U ≤ 1 := by simpa only [one_mul] using mul_le_mul hr1 hU hU0 zero_le_one
  obtain ⟨H0,H1⟩ := rr63Dc2E2_radiusQuotientMajorants hr hp hP (R := R) (b := b) (B := B)
  have hC1 : 16*|R-r| *|B| ≤ 16*F^2*(E*K*r^2*X*S*Q) := by
    calc
      _ ≤ 16*(F*E*r^2*U)*(F*K*r*X*S*Q) := by gcongr
      _ = (16*F^2*(E*K*r^2*X*S*Q))*(r*U) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hRU
  have hC2 : 16*r*|B-b| ≤ 16*F*(E*K*r^2*X*S*Q) := by
    exact (mul_le_mul_of_nonneg_left hdvv (by positivity : 0 ≤ 16*r)).trans_eq (by ring)
  have hC3 : 128*r*|b| *|P-p| ≤ (128*F^2*W)*(E*K*r^2*X*S*Q) := by
    calc
      _ ≤ 128*r*(F*r*X*S)*(F*E*r^2*S*Q) := by gcongr
      _ = (128*F^2*(E*r^2*X*S*Q))*(r^2*S) := by ring
      _ ≤ (128*F^2*(E*r^2*X*S*Q))*W := by gcongr
      _ ≤ ((128*F^2*(E*r^2*X*S*Q))*W)*K :=
        le_mul_of_one_le_right (by positivity) hK
      _ = _ := by ring
  have hw : r^2*X*S ≤ W*r/V := by
    apply (le_div_iff₀ hV).2
    calc
      _ = (r*U*S)*r := by rw [← hXS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hr
  refine ⟨H0.trans ?_,H1.trans ?_⟩
  · calc
      _ ≤ 4*(F*E*r^2*U)+16*r*(F*E*r^2*S*Q) := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ F*E*r^2*U by positivity,
          show 0 ≤ F*E*r^3*S*Q by positivity]
  · calc
      _ ≤ (16*F^2+16*F+128*F^2*W)*(E*K*r^2*X*S*Q) := by nlinarith only [hC1,hC2,hC3]
      _ = ((16*F^2+16*F+128*F^2*W)*E*K)*(r^2*X*S)*Q := by ring
      _ ≤ ((16*F^2+16*F+128*F^2*W)*E*K)*(W*r/V)*Q := by gcongr
      _ = _ := by ring

end CriticalCollapse.RrChainB
