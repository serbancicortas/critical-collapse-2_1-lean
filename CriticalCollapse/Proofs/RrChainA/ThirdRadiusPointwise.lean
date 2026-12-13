module

public import CriticalCollapse.Proofs.RrChainA.ThirdRadiusLapseGroups
public import CriticalCollapse.Proofs.Ria279.C3ScalarSource
public import CriticalCollapse.Proofs.Ria279.C3CombineFive
public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ria279 Rij276

/-- R63B-4 K5g (RR-63B-STEPS L225). The differentiated Raychaudhuri
identity combines the improved scalar bounds and the shifted lapse
bound, with the second seam anomaly at the third-radius weight. -/
theorem r63b4_thirdRadiusPointwise {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c C T B CR CL CC E M anomaly : ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hD : D ⊆ D0)
    (hd : 1/2 ≤ c^2) (hc : |c| ≤ 1)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hB : 0 ≤ B) (hCR : 0 ≤ CR)
    (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hE : 0 ≤ E) (_hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 ≤ r p) (hrU : r p ≤ |p.1|) :
    let U := |p.1|
    let V := |p.2|
    let d := c^2
    let X := (U/V)^d
    let f := fun q => φ q-phi c q
    let L := logLapseError Ω c
    let O := fun q => Real.log (Ω q)
    U^2*X ≤ 1 →
    |radius p| ≤ 2*r p →
    |r p-radius p| ≤ C*r p^3*X →
    |partialV D r p-1/2| ≤ C*r p^2*X →
    |partialV D f p| ≤ T*r p^2*(U^(d-1/2)*V^(-d-1/2)) →
    |partialV D (partialV D f) p| ≤ B*r p*U^d*V^(-d-1) →
    |partialV D (partialV D r) p| ≤ CR*r p*(U/V)^(d+1) →
    |partialV D O p| ≤ CL/V →
    |partialV D (partialV D O) p| ≤ CC/V^2 →
    |partialV D (partialV D L) p+Λ/2-anomaly| ≤ E*(U/V)^(d+1) →
    |anomaly| ≤ M*(U/V)^(d+2) →
    |partialV D (partialV D (partialV D r)) p| ≤
      (C*(1+T)^2+T+T^2/2+
        2*(C*(1+T)*(1+B)+2*T*(1+B)+2*B)+
        (CR*CL+C*CC+(|Λ|/2+E+M)/2))*U^(d+2)*V^(-d-2) := by
  intro U V d X f L O hsmall hRefR hRerr hRv hF₁ hF₂ hRvv hO₁ hO₂ hL₂ hH
  have hp0 := hD hp
  have hU : 0 < U := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hV : 0 < V := abs_pos.mpr hp0.2.ne
  have hVU : V ≤ U := by
    dsimp [U,V]
    rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hRatio : 0 < U/V := div_pos hU hV
  have hX : 1 ≤ X := Real.one_le_rpow ((one_le_div hV).2 hVU) (sq_nonneg c)
  have hPow₁ : (U/V)^(d+1) = X*(U/V) := Real.rpow_add_one hRatio.ne' _
  have hPow₂ : (U/V)^(d+2) = X*(U/V)^2 := by
    rw [Real.rpow_add hRatio,Real.rpow_two]
  let S := (U*V)^(-(1:ℝ)/2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSS : U*V*S^2 = 1 := by
    dsimp only [S]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  obtain ⟨hSV,hUS,_,hS₂⟩ := c2phiMain_backgroundWeights hV hVU hd
  obtain ⟨hw₁,hw₂,hw₃⟩ := ribC3r_weightComparisons hr hU hV hrU hS hSV hSS
  have hBg₁ : |partialV D (phi c) p| ≤ S := by
    rw [Model2.partialV_subset hD hs.2.1 hp
      ((garfExact_smooth c).2.differentiableOn (by norm_num) p hp0)]
    simpa only [S,U,V,abs_mul] using (GarfEight.garfEight_sourceBounds c hc hp0).2.1
  have hBg₂ : |partialV D (partialV D (phi c)) p| ≤ S/V := by
    have heq : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hq =>
      Model2.partialV_subset hD hs.2.1 hq
        ((garfExact_smooth c).2.differentiableOn (by norm_num) q (hD hq))
    have hSmooth : ContDiffOn ℝ 1 (partialV D0 (phi c)) D0 :=
      contDiffOn_partialV ((garfExact_smooth c).2.of_le (by norm_num))
        (garfExact_solution c 2 le_rfl).2.1
    rw [partialV_congr heq hp,Model2.partialV_subset hD hs.2.1 hp
      (hSmooth.differentiableOn (by norm_num) p hp0),← hS₂]
    exact (GarfEight.garfEight_sourceBounds c hc hp0).2.2.2.1
  rw [c2phiL_scalar_weight hU hV,← mul_assoc] at hF₁
  change |partialV D f p| ≤ T*r p^2*X*S at hF₁
  have hF₂' : |partialV D (partialV D f) p| ≤ B*r p*X/V := by
    rw [show B*r p*U^d*V^(-d-1) = B*r p*(U^d*V^(-d-1)) by ring,
      c2phiMain_T_weight hU hV] at hF₂
    exact hF₂.trans_eq (by ring)
  have hRef := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD hs.2.1
  have hScalarDiff : EqOn (partialV D f)
      (fun q => partialV D φ q-partialV D (phi c) q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hRef.2.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hScalarDiff₂ : partialV D (partialV D f) p =
      partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p := by
    rw [partialV_congr hScalarDiff hp]
    exact partialV_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialV hs.2.2.2.2.1 hs.2.1 hp)
      (differentiableWithinAt_partialV hRef.2.2.2.2.1 hs.2.1 hp)
  have hrSmall := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrU 2)
    (zero_le_one.trans hX)).trans hsmall
  have hFull₁ : |partialV D φ p| ≤ (1+T)*S := by
    rw [hScalarDiff hp] at hF₁
    have hh := abs_add_le (partialV D φ p-partialV D (phi c) p) (partialV D (phi c) p)
    rw [sub_add_cancel] at hh
    have hGain : T*r p^2*X*S ≤ T*S := by
      calc
        _ = T*S*(r p^2*X) := by ring
        _ ≤ T*S*1 := mul_le_mul_of_nonneg_left hrSmall (mul_nonneg hT hS)
        _ = _ := mul_one _
    linarith only [hh,hGain,hF₁,hBg₁]
  have hRX : r p*X ≤ S := by
    have hSprod : 1 ≤ U*S := by
      have h := mul_le_mul_of_nonneg_right hVU (show 0 ≤ U*S^2 by positivity)
      have hsq : (1:ℝ)^2 ≤ (U*S)^2 := by nlinarith only [h,hSS]
      exact (sq_le_sq₀ zero_le_one (mul_nonneg hU.le hS)).mp hsq
    apply (le_of_mul_le_mul_left _ hU)
    calc
      U*(r p*X) ≤ U*(U*X) := by gcongr
      _ ≤ 1 := by linarith only [hsmall]
      _ ≤ U*S := hSprod
  have hFull₂ : |partialV D (partialV D φ) p| ≤ (1+B)*S/V := by
    rw [hScalarDiff₂] at hF₂'
    have hh := abs_add_le (partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p)
      (partialV D (partialV D (phi c)) p)
    rw [sub_add_cancel] at hh
    calc
      _ ≤ B*r p*X/V+S/V := hh.trans (add_le_add hF₂' hBg₂)
      _ ≤ _ := by
        rw [show B*r p*X/V+S/V = B*(r p*X)/V+S/V by ring,
          show (1+B)*S/V = B*S/V+S/V by ring]
        gcongr
  have hsGroups := ribC3r_scalarGroups hr hV hS (zero_le_one.trans hX)
    hC hT (by positivity : 0 ≤ 1+T) (by positivity : 0 ≤ 1+B) hB
    hw₁ hw₂ hw₃ hrSmall hRv hRerr hFull₁ hFull₂ hBg₁ hF₁ hF₂' hRefR
  have hLog : ContDiffOn ℝ 2 O D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  let OG := fun q => Real.log (lapse c q)
  have hLogG : ContDiffOn ℝ 2 OG D :=
    hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')
  have hLogDiff : EqOn (partialV D L)
      (fun q => partialV D O q-partialV D OG q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq)
      (hLog.differentiableOn (by norm_num) q hq)
      (hLogG.differentiableOn (by norm_num) q hq)
  have hLogDiff₂ : partialV D (partialV D L) p =
      partialV D (partialV D O) p-partialV D (partialV D OG) p := by
    rw [partialV_congr hLogDiff hp]
    exact partialV_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialV hLog hs.2.1 hp)
      (differentiableWithinAt_partialV hLogG hs.2.1 hp)
  rw [hLogDiff₂,hPow₁] at hL₂
  rw [hPow₁] at hRvv
  rw [hPow₂] at hH
  have hLapseGroup := r63b4_thirdRadiusLapseGroups (Λ := Λ)
    hr hV hVU hrU hX hC hCR hCL hCC hE hRv
    (hRvv.trans_eq (by ring)) hO₁ hO₂ (hL₂.trans_eq (by ring)) (hH.trans_eq (by ring))
  exact ribC3r_combine hU hV (ribC3r_groupedIdentity hs hD hp)
    hsGroups.1 hsGroups.2 hLapseGroup

end CriticalCollapse.RrChainA
