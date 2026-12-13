module

public import CriticalCollapse.Proofs.FrontierW74.C23LowerRows
public import CriticalCollapse.Proofs.FrontierW74.C23UpperRows
public import CriticalCollapse.Proofs.FrontierW74.LabelWeights
public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set GarfEight

/-- A positive coefficient can absorb a common comparison factor on
an outgoing weight and all the unaffected incoming weights. -/
private theorem scaleFibreBound {B E p q z : ℝ} (hB : 0 ≤ B) (h : p ≤ E*q)
    (hz : z ≤ B*p) : z ≤ (B*E)*q :=
  hz.trans ((mul_le_mul_of_nonneg_left h hB).trans_eq (mul_assoc B E q).symm)

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§4–5.4). From the first-order
rows and the four matching endpoint estimates on a smooth corrected
fibre, all C23 rows follow with a single coefficient. The two signed
leading terms are read in the original label; the result uses the
corrected label in every weight. -/
theorem rr64b2Sides_allFibreRows {Λ N K B J : ℝ}
    (hN : 3 ≤ N) (hK : 0 ≤ K) (hB : 1 ≤ B) (hJ : 0 ≤ J) :
    ∃ M > 0, ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {u b v V c m α H : ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    (∀ q ∈ D, 0 < r q) → u ≤ b → b < 0 → |u| ≤ 1 →
    v < 0 → |v| ≤ 1 → V < 0 → |V| ≤ 1 → |v| ≤ 2*|V| → |V| ≤ 2*|v| →
    3 ≤ m → m ≤ N → 1/2 ≤ c^2 → 2*m*c^2 = 2*m-1 → |c| ≤ 1 → 13/8 ≤ α →
    Real.exp (-3*H) ≤ J →
    |v|^m ≤ K*|b| → |V|^m ≤ K*|b| → |V|^(m-1) ≤ K*|b| → |b|^(2-α) ≤ K*|V| →
    (∀ t ∈ Icc u b, (t,v) ∈ D) →
    (∀ t ∈ Ico u b, ∃ l d : ℝ, l < d ∧ v ∈ Icc l d ∧ Icc u t ×ˢ Icc l d ⊆ D) →
    let dU := partialU D
    let dV := partialV D
    let L := fun q => Real.log (Ω q)
    let a := c^2
    let W := |v|
    let T := |b|
    let x := |V|
    |dV (fun q => Real.sqrt (r q)*dV φ q) (b,v)| ≤ B*W^(m-2) →
    |dV (dV L) (b,v)| ≤ B*W^(m-2)*T^(-(1/2):ℝ) →
    |Real.sqrt (r (b,v))*dV (dV (dV φ)) (b,v)-Real.sqrt (T/2)*
      (Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V)| ≤ B*x^(m-2) →
    |dV (dV (dV L)) (b,v)-Real.exp (-3*H)*
      iteratedDerivWithin 3 (fun w => Real.log (chartLapse c m b w)) (Iio 0) V| ≤
      B*(x^(m-2)*T^(-(1/2):ℝ)) →
    (∀ t ∈ Icc u b,
      let p := (t,v)
      let X := |t|
      X/4 ≤ r p ∧ |r p| ≤ B*X ∧ |r p-X/2| ≤ B*X^(a+2) ∧
      |Ω p| ≤ B*X^a ∧ |dU r p| ≤ B ∧ |dU L p| ≤ B*X⁻¹ ∧
      |dV r p| ≤ B*(X^(a+2)+W^(2*m-1)) ∧
      |dU φ p| ≤ B*X⁻¹ ∧ |dU φ p-c/X| ≤ B*X^(1-α) ∧
      |dV φ p| ≤ B*(W^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
      |dU (dV φ) p| ≤ B*(W^(m-1)*X^(-(3/2):ℝ)+X^a) ∧
      |dV L p| ≤ B*(X^(a+1)+W^(m-1)*T^(-(1/2):ℝ))) →
    let p := (u,v)
    let X := |u|
    |dV (dV r) p| ≤ M*(X^(2*a+3)+X^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) ∧
    |Real.sqrt (r p)*dV (dV φ) p| ≤ M*(W^(m-2)+X^(2*a+5/2)) ∧
    |dU (dV (dV φ)) p| ≤ M*(X^(-(3/2):ℝ)*W^(m-2)+X^(2*a+1)) ∧
    |dU (dV L) p| ≤ M*(X^a+W^(m-1)*X^(-(3/2):ℝ)) ∧
    |dU (dU (dV r)) p| ≤ M*X^a ∧
    |dU (dV (dV r)) p| ≤ M*(X^(2*a+2)+X^(a+1)*W^(m-1)*T^(-(1/2):ℝ)) ∧
    |dU (dV (dV L)) p| ≤ M*(X^(2*a+1)+X^(-(3/2):ℝ)*W^(m-2)) ∧
    |dV (dV L) p| ≤ M*(X^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ)) ∧
    |dV (dV (dV r)) p| ≤ M*(X^(3*a+4)+X^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) ∧
    |Real.sqrt (r p)*dV (dV (dV φ)) p| ≤
      M*(X^(3*a+7/2)+W^(m-3)+W^(m-2)*T^(-(1/2):ℝ)*X^(a+3/2)) ∧
    |dV (dV (dV L)) p| ≤ M*(X^(3*a+3)+W^(m-2)*T^(-(1/2):ℝ)+W^(m-3)*X^(-(1/2):ℝ)) ∧
    |dV (dV (dV (dV r))) p| ≤ M*(X^(4*a+5)+X^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(m-3)) := by
  obtain ⟨C,hC,HC⟩ := rr64b2Sides_lowerFibreRows (Λ := Λ) hK hB
  let E := (2:ℝ)^(2*N)
  have hE : 1 ≤ E := Real.one_le_rpow (by norm_num) (by linarith only [hN])
  let A := 4+B*E+2*C*E
  have hB₀ := zero_le_one.trans hB
  have hBE : 0 ≤ B*E := mul_nonneg hB₀ (zero_le_one.trans hE)
  have hCE : 0 ≤ 2*C*E := by positivity
  have hA : 4 ≤ A := by dsimp only [A]; linarith only [hBE,hCE]
  have hBA : B ≤ A := (le_mul_of_one_le_right hB₀ hE).trans (by dsimp only [A]; linarith only [hCE])
  have hCA : C*E ≤ A := by dsimp only [A]; linarith only [hBE,hCE]
  obtain ⟨P,hP,HP⟩ := rr64b2Sides_upperFibreRows (Λ := Λ) (N := N) hK hA hJ hB₀
    (by linarith only [hN])
  let M := C+P*E
  have hPE : 0 ≤ P*E := by positivity
  have hCM : C ≤ M := le_add_of_nonneg_right hPE
  have hPM : P*E ≤ M := le_add_of_nonneg_left hC.le
  refine ⟨M,hC.trans_le hCM,?_⟩
  intro D Ω r φ u b v V c m α H hsol hcl hpos hub hb hu hv hv₁ hV hV₁ hvV hVv
    hm hmn ha hc hc₁ hα hExp hcurve hcurve₁ hcurve₂ hcurve₃ hseg hrect dU dV L a W T x
    hφTrace hΩTrace hφSigned hΩSigned hRows p X
  have rows (t : ℝ) (ht : t ∈ Icc u b) := hRows t ht
  have hLower (t : ℝ) (ht : t ∈ Icc u b) :=
    HC (a := a) (m := m) ha (by linarith only [hm]) hsol hcl hpos ht.2 hb
      (show |t| ≤ 1 by rw [abs_of_neg (ht.2.trans_lt hb)]; exact
        (neg_le_neg ht.1).trans (by simpa only [abs_of_neg (hub.trans_lt hb)] using hu))
      hv hv₁ hcurve (fun s hs => hseg s ⟨ht.1.trans hs.1,hs.2⟩) hφTrace hΩTrace
      (fun s hs => by
        obtain ⟨hr₀,hr,_,oh,ru,lu,rv,pu,_,pv,puv,lv⟩ := rows s ⟨ht.1.trans hs.1,hs.2⟩
        exact ⟨hr₀,hr,oh,ru,lu,rv,pu,pv,puv,lv⟩)
  have hPower := rr64b2Sides_compareLabelPowers (n := N) (abs_nonneg v) (abs_nonneg V) hvV hVv
  have hUp (j : ℝ) (hj : 0 ≤ j) (hjN : j ≤ 2*N) : W^j ≤ E*x^j := (hPower j hj hjN).1
  have hDown (j : ℝ) (hj : 0 ≤ j) (hjN : j ≤ 2*N) : x^j ≤ E*W^j := (hPower j hj hjN).2
  have same {z : ℝ} (hz : 0 ≤ z) : z ≤ E*z := le_mul_of_one_le_left hz hE
  have plus {y z y' z' : ℝ} (hy : y ≤ E*y') (hz : z ≤ E*z') : y+z ≤ E*(y'+z') := by
    rw [mul_add]
    exact add_le_add hy hz
  have left {y z k : ℝ} (hk : 0 ≤ k) (hy : y ≤ E*z) : k*y ≤ E*(k*z) :=
    (mul_le_mul_of_nonneg_left hy hk).trans_eq (by ring)
  have right {y z k : ℝ} (hk : 0 ≤ k) (hy : y ≤ E*z) : y*k ≤ E*(z*k) :=
    (mul_le_mul_of_nonneg_right hy hk).trans_eq (by ring)
  have lowerBound {z q : ℝ} (hq : 0 ≤ q) (hz : z ≤ C*q) : z ≤ M*q :=
    hz.trans (mul_le_mul_of_nonneg_right hCM hq)
  have forUpper {z q : ℝ} (hq : 0 ≤ q) (hz : z ≤ B*q) : z ≤ A*q :=
    hz.trans (mul_le_mul_of_nonneg_right hBA hq)
  have changeB {z y q : ℝ} (h : y ≤ E*q) (hq : 0 ≤ q) (hz : z ≤ B*y) : z ≤ A*q :=
    (scaleFibreBound hB₀ h hz).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hCE]) hq)
  have changeC {z y q : ℝ} (h : y ≤ E*q) (hq : 0 ≤ q) (hz : z ≤ C*y) : z ≤ A*q :=
    (scaleFibreBound hC.le h hz).trans (mul_le_mul_of_nonneg_right hCA hq)
  have changeP {z y q : ℝ} (h : y ≤ E*q) (hq : 0 ≤ q) (hz : z ≤ P*y) : z ≤ M*q :=
    (scaleFibreBound hP.le h hz).trans (mul_le_mul_of_nonneg_right hPM hq)
  have p₁ := hUp (m-1) (by linarith only [hm]) (by linarith only [hm,hmn])
  have p₂ := hUp (m-2) (by linarith only [hm]) (by linarith only [hm,hmn])
  have r₁ := hUp (2*m-1) (by linarith only [hm]) (by linarith only [hmn])
  have r₂ := hUp (2*m-2) (by linarith only [hm]) (by linarith only [hmn])
  have r₃ := hUp (2*m-3) (by linarith only [hm]) (by linarith only [hmn])
  obtain ⟨h₃,hL₃,h₄⟩ := HP hsol hcl hpos hub hb hu hV hV₁ hm hmn hc hc₁ hα hExp
    hcurve₁ hcurve₂ hcurve₃ hseg hrect hφSigned hΩSigned (by
      intro t ht
      let Y := |t|
      obtain ⟨hr₀,hr,hrE,oh,_,_,rv,pu,puE,pv,puv,lv⟩ := rows t ht
      obtain ⟨rvv,pvv,puvv,_,_,_,_,lvv,rvvv⟩ := hLower t ht
      have hy := abs_pos.mpr (ht.2.trans_lt hb).ne
      have huvv := RiiOwnerC.unweight_sqrt_bound hy (by norm_num : (0:ℝ) < 1/4)
        (show (1/4:ℝ)*Y ≤ r (t,v) by linarith only [hr₀]) pvv
      have hpvv : |dV (dV φ) (t,v)| ≤ 2*C*(Y^(2*a+2)+W^(m-2)*Y^(-(1/2):ℝ)) := by
        apply huvv.trans_eq
        have hpow : Y^(-(1/2):ℝ)*Y^(2*a+5/2) = Y^(2*a+2) := by
          rw [← Real.rpow_add hy]
          congr 1
          ring
        have hfour : ((1/4:ℝ)^(-1/2:ℝ)) = 2 := by
          rw [neg_div,Real.rpow_neg (by norm_num : 0 ≤ (1/4:ℝ)), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
          norm_num
        rw [hfour,neg_div]
        calc
          _ = 2*C*(Y^(-(1/2):ℝ)*Y^(2*a+5/2)+W^(m-2)*Y^(-(1/2):ℝ)) := by ring
          _ = _ := by rw [hpow]
      have hφ₂ := scaleFibreBound (show 0 ≤ 2*C by positivity)
        (plus (same (show 0 ≤ Y^(2*a+2) by positivity)) (right (by positivity : 0 ≤ Y^(-(1/2):ℝ)) p₂)) hpvv
      refine ⟨hr₀,forUpper (by positivity) hr,forUpper (by positivity) hrE,forUpper (by positivity) oh,
        forUpper (by positivity) (by simpa only [Real.rpow_neg_one] using pu),forUpper (by positivity) puE,
        changeB (plus (same (by positivity)) r₁) (by positivity) rv,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · have h := plus (plus (same (show 0 ≤ Y^(2*a+3) by positivity))
            (left (show 0 ≤ Y^(a+2) by positivity) (right (show 0 ≤ T^(-(1/2):ℝ) by positivity) p₁))) r₂
        exact changeC h (by positivity) (by simpa only [mul_assoc] using rvv)
      · have h := plus (plus (same (show 0 ≤ Y^(3*a+4) by positivity))
            (left (show 0 ≤ Y^(a+2) by positivity) (right (show 0 ≤ T^(-(1/2):ℝ) by positivity) p₂))) r₃
        exact changeC h (by positivity) (by simpa only [mul_assoc] using rvvv)
      · rw [add_comm] at pv
        exact changeB (plus (same (by positivity)) (right (by positivity) p₁)) (by positivity) pv
      · rw [add_comm] at puv
        exact changeB (plus (same (by positivity)) (right (by positivity) p₁)) (by positivity) puv
      · exact hφ₂.trans (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hBE]) (by positivity))
      · rw [add_comm, mul_comm (Y^(-(3/2):ℝ))] at puvv
        exact changeC (plus (same (by positivity)) (right (by positivity) p₂)) (by positivity) puvv
      · exact changeB (plus (same (by positivity)) (right (by positivity) p₁)) (by positivity) lv
      · exact changeC (plus (same (by positivity)) (right (by positivity) p₂)) (by positivity) lvv)
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉⟩ := hLower u ⟨le_rfl,hub⟩
  have q₂ := hDown (m-2) (by linarith only [hm]) (by linarith only [hm,hmn])
  have q₃ := hDown (m-3) (by linarith only [hm]) (by linarith only [hm,hmn])
  exact ⟨lowerBound (by positivity) b₁,lowerBound (by positivity) b₂,lowerBound (by positivity) b₃,
    lowerBound (by positivity) b₄,lowerBound (by positivity) b₅,lowerBound (by positivity) b₆,
    lowerBound (by positivity) b₇,lowerBound (by positivity) b₈,lowerBound (by positivity) b₉,
    changeP (plus (plus (same (by positivity)) q₃) (right (by positivity) (right (by positivity) q₂)))
      (by positivity) h₃,
    changeP (plus (plus (same (by positivity)) (right (by positivity) q₂)) (right (by positivity) q₃))
      (by positivity) hL₃,
    changeP (plus (plus (same (by positivity)) (right (by positivity) (left (by positivity) q₂))) q₃)
      (by positivity) h₄⟩

end CriticalCollapse.FrontierW74
