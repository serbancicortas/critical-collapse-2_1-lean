module

public import CriticalCollapse.Proofs.RrChainC.FirstStripSecondScalar
public import CriticalCollapse.Proofs.RrChainC.FirstStripSecondRadius

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set DoubleNull RrChainC

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§4.1–4.2). On a corrected
fibre the first-order rows and weighted scalar matching value control the
second outgoing radius and scalar derivatives throughout the fibre. -/
theorem rr64b2Sides_secondOutgoingFibreRows
    {Λ K B : ℝ} (hK : 0 ≤ K) (hB : 1 ≤ B) :
    ∃ Cᵣ > 0, ∃ Cφ > 0, ∀ {a m : ℝ}, 1/2 ≤ a → ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    (∀ q ∈ D, 0 < r q) →
    ∀ {u s V : ℝ}, u ≤ s → s < 0 → |u| ≤ 1 → V < 0 → |V| ≤ 1 →
    |V|^m ≤ K*|s| → (∀ t ∈ Icc u s, (t,V) ∈ D) →
    let L := fun q => Real.log (Ω q)
    let dU := partialU D
    let dV := partialV D
    let W := |V|
    let T := |s|
    |dV (fun q => Real.sqrt (r q)*dV φ q) (s,V)| ≤ B*W^(m-2) →
    (∀ t ∈ Icc u s,
      let p := (t,V)
      let U := |t|
      U/4 ≤ r p ∧ |r p| ≤ B*U ∧
      |dV r p| ≤ B*(U^(a+2)+W^(2*m-1)) ∧
      |dU φ p| ≤ B*U⁻¹ ∧
      |dV φ p| ≤ B*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) ∧
      |dU (dV φ) p| ≤ B*(W^(m-1)*U^(-(3/2):ℝ)+U^a) ∧
      |dV L p| ≤ B*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))) →
    ∀ t ∈ Icc u s,
      let p := (t,V)
      let U := |t|
      |dV (dV r) p| ≤ Cᵣ*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) ∧
      |Real.sqrt (r p)*dV (dV φ) p| ≤ Cφ*(W^(m-2)+U^(2*a+5/2)) ∧
      |dV (dV φ) p| ≤ 2*Cφ*(U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)) := by
  have hB₀ := zero_le_one.trans hB
  let R₂ := B^2*(2+K)+2*B^3
  let G := B+R₂
  let J := 14*(4*G^2*B+G*B+G*B)*(1+K^2+K+1)
  let S₂ := B+J*(1+K)+G*B*(1+1+K^2+K*1)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hR₂ : 0 < R₂ := by dsimp [R₂]; positivity
  have hG : 0 ≤ G := add_nonneg hB₀ hR₂.le
  have hG₁ : B ≤ G := le_add_of_nonneg_right hR₂.le
  have hG₂ : R₂ ≤ G := le_add_of_nonneg_left hB₀
  have hS₂ : 0 < S₂ := by dsimp [S₂,J]; positivity
  refine ⟨R₂,hR₂,S₂,hS₂,?_⟩
  intro a m ha D Ω r φ hsol hcl hpos u s V hus hs hu hV hV₁ hCurve hseg
    L dU dV W T hTraceφ hRows
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hW : 0 < W := abs_pos.mpr hV.ne
  have hT : 0 < T := abs_pos.mpr hs.ne
  have hneg (t) (ht : t ∈ Icc u s) : t < 0 := ht.2.trans_lt hs
  have hsmall (t) (ht : t ∈ Icc u s) : |t| ≤ 1 := by
    rw [abs_of_neg (hneg t ht)]
    rw [abs_of_neg (hus.trans_lt hs)] at hu
    linarith [ht.1]
  have hts (t) (ht : t ∈ Icc u s) : T ≤ |t| := by
    rw [show T = |s| from rfl, abs_of_neg hs, abs_of_neg (hneg t ht)]
    exact neg_le_neg ht.2
  have hT₁ := (hts u ⟨le_rfl,hus⟩).trans hu
  have hCurve' : W^m * T^(-1:ℝ) ≤ K := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_iff₀ hT).2 hCurve
  have hsol₂ : IsDoubleNullSolution 2 Λ D Ω r φ :=
    ⟨by decide,hsol.2.1,hsol.2.2.1.of_le (by norm_num),hsol.2.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.2⟩
  have hr₂ (t) (ht : t ∈ Icc u s) :
      |dV (dV r) (t,V)| ≤
        R₂*(|t|^(2*a+3)+|t|^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) :=
    rr64b2Sides_secondRadiusEstimate hsol₂ (hseg t ht) (abs_pos.mpr (hneg t ht).ne)
      (hsmall t ht) hW hV₁ hT hT₁ ha₀ hB₀ hK hCurve (hRows t ht).2.1
      (hRows t ht).2.2.1 (hRows t ht).2.2.2.2.1
      (hRows t ht).2.2.2.2.2.2
  have hs₂ (t) (ht : t ∈ Icc u s) :
      |Real.sqrt (r (t,V))*dV (dV φ) (t,V)| ≤ S₂*(W^(m-2)+|t|^(2*a+5/2)) := by
    have hsub (x) (hx : x ∈ Icc t s) : x ∈ Icc u s := ⟨ht.1.trans hx.1,hx.2⟩
    have h := rr64b2Sides_secondScalarEstimate (T := B) (V := V) ht.2 hs hV.ne (hsmall t ht) ha hK
      zero_le_one hV₁ hG hB₀ hB₀
      hCurve' hsol hpos (fun x hx => hseg x (hsub x hx))
      (fun x hx => hcl (hseg x (hsub x hx)))
      (fun x hx => (hRows x (hsub x hx)).1)
      (fun x hx => ((hRows x (hsub x hx)).2.2.1).trans
        (mul_le_mul_of_nonneg_right hG₁ (by positivity)))
      (fun x hx => (hr₂ x (hsub x hx)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hG₂ (by positivity)))
      (fun x hx => by simpa only [Real.rpow_neg_one] using (hRows x (hsub x hx)).2.2.2.1)
      (fun x hx => (hRows x (hsub x hx)).2.2.2.2.2.1)
      (hRows t ht).2.2.2.2.1 hTraceφ
    simpa only [S₂,J,W] using h
  have hφ₂ (t) (ht : t ∈ Icc u s) :
      |dV (dV φ) (t,V)| ≤ 2*S₂*(|t|^(2*a+2)+W^(m-2)*|t|^(-(1/2):ℝ)) := by
    have ht₀ := abs_pos.mpr (hneg t ht).ne
    have hroot := RiiOwnerB.inverse_sqrt_radius_le ht₀ (hRows t ht).1
    have hposRoot := Real.sqrt_pos.2 (hpos _ (hseg t ht))
    have h := mul_le_mul (hs₂ t ht) hroot (by positivity)
      (mul_nonneg hS₂.le (add_nonneg (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg ht₀.le _)))
    rw [abs_mul,abs_of_pos hposRoot] at h
    have hEq : Real.sqrt (r (t,V)) * |dV (dV φ) (t,V)| * (1/(2*Real.sqrt (r (t,V)))) =
        |dV (dV φ) (t,V)|/2 := by field_simp [hposRoot.ne']
    rw [hEq] at h
    have hpow : |t|^(2*a+5/2)*|t|^(-(1/2):ℝ) = |t|^(2*a+2) := by
      rw [← Real.rpow_add ht₀]
      congr 1
      ring
    rw [show S₂*(W^(m-2)+|t|^(2*a+5/2))*|t|^(-(1/2):ℝ) =
      S₂*(W^(m-2)*|t|^(-(1/2):ℝ)+|t|^(2*a+5/2)*|t|^(-(1/2):ℝ)) by ring,hpow] at h
    linarith only [h]
  exact fun t ht => ⟨hr₂ t ht,hs₂ t ht,hφ₂ t ht⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.1 and 5.3).
The matching-power comparison gives one additional power of decay in
the absolute matching time for the regular third-lapse integral. -/
theorem rr64b2Sides_matchingPowerForLapse {m n T W K : ℝ}
    (hm : (199/50:ℝ) ≤ m) (hmn : m ≤ n) (hK : 1 ≤ K)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hW : 0 < W)
    (hcurve : W ≤ K*T^((6*m-1)/(4*m^2))) :
    W^(m-1) ≤ K^n*T := by
  let β := (6*m-1)/(4*m^2)
  have hm₀ : 0 < m := by linarith
  have he : 1 ≤ β*(m-1) := by
    dsimp only [β]
    rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < 4*m^2 by positivity)]
    nlinarith only [sq_nonneg (m-199/50),hm]
  calc
    W^(m-1) ≤ (K*T^β)^(m-1) :=
      Real.rpow_le_rpow hW.le hcurve (by linarith)
    _ = K^(m-1)*T^(β*(m-1)) := by
      rw [Real.mul_rpow (zero_le_one.trans hK) (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
    _ ≤ K^n*T := mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT hT₁ he)
      (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg (zero_le_one.trans hK) _)

end CriticalCollapse.FrontierW74
