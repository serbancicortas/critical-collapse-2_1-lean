module

public import CriticalCollapse.Proofs.Ria279.C3PhiBackConversionSix
public import CriticalCollapse.Proofs.Ria279.C3PhiWeightedThirdFive
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive
public import CriticalCollapse.Proofs.Ria279.C2TransportSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull Ria279

/-- R63B-4 K6b, physical back-conversion (RR-63B-STEPS L227).
The weighted third jet and the two lower scalar minima control
the third physical scalar derivative at every positive-radius point. -/
theorem r63b4_scalarThirdBackConversion {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : 0 < r p) (hU : 0 < |p.1|) (hV : 0 < |p.2|)
    (hVU : |p.2| ≤ |p.1|) (hrU : r p ≤ |p.1|)
    {d C A B J P : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJ : 0 ≤ J) (hP : 0 ≤ P) :
    let U := |p.1|
    let V := |p.2|
    let X := (U/V)^d
    let Z := U^(d-1/2)*V^(-d-1/2)
    let T := U^(d+1)*V^(-d-2)
    U^2*X ≤ 1 →
    |f p| ≤ C*min (r p^3*Z) (r p^2*Z*V) →
    |partialV D f p| ≤ A*r p^2*Z →
    |partialV D (partialV D f) p| ≤ A*r p*(U^d*V^(-d-1)) →
    |partialV D r p| ≤ 1 →
    |partialV D (partialV D r) p| ≤ J*r p*(U/V)^(d+1) →
    |partialV D (partialV D (partialV D r)) p| ≤ P*(U^(d+2)*V^(-d-2)) →
    |partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      B*Real.sqrt (r p)*T →
    |partialV D (partialV D (partialV D f)) p| ≤ (B+3*A+2*J*A+C*P+C*J+C)*T := by
  intro U V X Z T hSmall hMin hf₁ hf₂ hrv hrvv hrvvv hw
  let S := Real.sqrt (r p)
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hS₂ : S^2 = r p := Real.sq_sqrt hR.le
  have hS₄ : S^4 = r p^2 := by rw [show S^4 = (S^2)^2 by ring,hS₂]
  have hS₆ : S^6 = r p^3 := by rw [show S^6 = (S^2)^3 by ring,hS₂]
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hZV := (ribB15_weights (d := d) hV hVU).2.2.1
  have hZT : Z ≤ X/V := (le_div_iff₀ hV).2 hZV
  have hSmall₁ : S^4*X ≤ 1 := by
    rw [hS₄]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hrU 2) hX).trans hSmall
  have hSmall₂ : S^2*U*Z*V ≤ 1 := by
    calc
      _ = (r p*U)*(Z*V) := by rw [hS₂]; ring
      _ ≤ (U*U)*X := by gcongr
      _ ≤ _ := by simpa only [pow_two] using hSmall
  have hT : X*U/V^2 = T := ribF2_finalWeight (d := d) hU hV
  have hF₀ := hMin.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have hF₀' := hMin.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  rw [c2phiMain_T_weight hU hV,← mul_div_assoc,← hS₂] at hf₂
  have hPow₁ : (U/V)^(d+1) = X*U/V := by
    rw [Real.rpow_add_one (div_pos hU hV).ne']
    dsimp only [X]; ring
  have hPow₂ : U^(d+2)*V^(-d-2) = X*(U/V)^2 := by
    rw [show -d-2 = -(d+2) by ring,Real.rpow_neg hV.le,← div_eq_mul_inv,
      ← Real.div_rpow hU.le hV.le,Real.rpow_add (div_pos hU hV),Real.rpow_two]
  rw [hPow₁,← mul_div_assoc,← mul_assoc,← hS₂] at hrvv
  rw [hPow₂,← mul_assoc] at hrvvv
  have hBound := ribC3phi_backConversion6 hS hU hV hVU (hS₂.trans_le hrU) hX hZ
    hZT hSmall₁ hSmall₂ hC hA hB hJ hP
    (by simpa only [hS₆,mul_assoc] using hF₀) (by simpa only [hS₄,mul_assoc] using hF₀')
    (by simpa only [hS₄] using hf₁) hf₂ hrv hrvv hrvvv
    (hw.trans_eq (by change B*S*T = _; rw [← hT]; ring))
    (sqrtProduct_thirdV5 hD hr hf hp hR)
  exact hBound.trans_eq (by rw [← hT]; ring)

end CriticalCollapse.RrChainA
