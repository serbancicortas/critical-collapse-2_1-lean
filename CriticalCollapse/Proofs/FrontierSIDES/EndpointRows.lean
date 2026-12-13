module

public import CriticalCollapse.Proofs.FrontierW74.SignedLapseEndpoint
public import CriticalCollapse.Proofs.FrontierW74.SignedScalarEndpoint
public import CriticalCollapse.Proofs.FrontierW74.LabelWeights

@[expose] public section

namespace CriticalCollapse.FrontierSIDES

open Set GarfEight RrChainB RrChainC FrontierW74

/-- Graph node RR-64-B2-SIDES (C23 §5.3). The clipped anomaly size
bounds the cubic Jacobian factor in the signed endpoint terms. -/
theorem rr64b2Sides_anomalyExpThree {H : ℝ} (hH : |H| ≤ Real.log 2) :
    Real.exp (-3*H) ≤ 8 := by
  have h := (rrF1ChDef_jacobianBounds (x := -H) (by rwa [abs_neg])).2
  calc
    _ = Real.exp ((3 : ℕ) * (-H)) := by push_cast; congr 1; ring
    _ = Real.exp (-H)^3 := Real.exp_nat_mul _ _
    _ ≤ 8 := (pow_le_pow_left₀ (Real.exp_pos _).le h 3).trans_eq (by norm_num)

/-- Graph node RR-64-B2-SIDES (C23 §§4–5.3). The four matching
estimates are simultaneous on the same part of the corrected strip.
The Region I readings and the strip share the ambient continuation. -/
theorem rr64b2Sides_traceRowsOnSide {D S : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {L R P H F : ℝ → ℝ}
    {l V b c m N C K A Λ Cₜ Cₛ rI : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hlV : l < V) (hV : V < 0) (hV₁ : |V| ≤ 1) (hb : b < 0)
    (hm : 3 ≤ m) (hmN : m ≤ N) (hc : |c| ≤ 1) (hIndex : 2*m*c^2 = 2*m-1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hCT : Cₜ ≤ C)
    (hCS : Cₛ ≤ C) (hCSC : 2*Cₛ*K ≤ C) :
    let J := Icc l V
    let Ihat := Icc (F l) (F V)
    let inv := Function.invFunOn F J
    let p := (b,F V)
    let T := |b|
    let W := |V|
    let Lhat := fun q => Real.log (Ω q)
    let lead := 4*c^2*iteratedDerivWithin 3 (fun w => Real.log (1+|w|^m*T^(-1/2:ℝ))) J V
    let B := 8*(1+4*K+2*K^2)*C+A
    ContDiffOn ℝ 2 H J → ContDiffOn ℝ 3 L J → ContDiffOn ℝ 3 P J →
    (∀ w ∈ J, HasDerivWithinAt F (Real.exp (H w)) J w) →
    |H V| ≤ Real.log 2 → |derivWithin H J V| ≤ K → |iteratedDerivWithin 2 H J V| ≤ K/W →
    p ∈ S → MapsTo (fun t => (b,t)) Ihat D →
    EqOn (L ∘ inv) (fun t => Lhat (b,t)) Ihat →
    EqOn (R ∘ inv) (fun t => r (b,t)) Ihat → EqOn (P ∘ inv) (fun t => φ (b,t)) Ihat →
    W^m ≤ K*T → T^(c^2+1) ≤ K*W →
    T/4 ≤ r p → r p ≤ T → |r p-T/2| ≤ A*T^(c^2+2) → r p = rI →
    |derivWithin (L ∘ inv) Ihat (F V)| ≤ Cₜ*T^(-1/2:ℝ)*W^(m-1) →
    |iteratedDerivWithin 2 L J V| ≤ Cₜ*T^(-1/2:ℝ)*W^(m-2) →
    |iteratedDerivWithin 3 (L ∘ inv) Ihat (F V)-Real.exp (-3*H V)*lead| ≤
      Cₜ*T^(-1/2:ℝ)*W^(m-2) →
    |iteratedDerivWithin 1 (R ∘ inv) Ihat (F V)| ≤ Cₜ*W^(2*m-(1:ℕ)) →
    Real.sqrt rI*|iteratedDerivWithin 1 (P ∘ inv) Ihat (F V)| ≤ Cₜ*W^(m-(1:ℕ)) →
    Real.sqrt rI*|iteratedDerivWithin 2 (P ∘ inv) Ihat (F V)| ≤ Cₜ*W^(m-(2:ℕ)) →
    |derivWithin P J V| ≤ Cₛ*(W^(m-1)*T^(-(1/2):ℝ)) →
    |iteratedDerivWithin 2 P J V| ≤ Cₛ*(W^(m-2)*T^(-(1/2):ℝ)) →
    |iteratedDerivWithin 3 P J V-iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V| ≤
      (2*Cₛ*K)*(W^(m-2)*T^(-(1/2):ℝ)) →
    |partialV S (fun q => Real.sqrt (r q)*partialV S φ q) p| ≤ (C+2*C^2*K)*W^(m-2) ∧
    |partialV S (partialV S Lhat) p| ≤ 4*(1+2*K)*C*(W^(m-2)*T^(-(1/2):ℝ)) ∧
    |Real.sqrt (r p)*partialV S (partialV S (partialV S φ)) p-Real.sqrt (T/2)*
      (Real.exp (-3*H V)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V)| ≤
      (B+12*B*8*N^3*K)*W^(m-2) ∧
    |partialV S (partialV S (partialV S Lhat)) p-Real.exp (-3*H V)*
      iteratedDerivWithin 3 (fun w => Real.log (chartLapse c m b w)) (Iio 0) V| ≤
      C*(W^(m-2)*T^(-(1/2):ℝ)) := by
  intro J Ihat inv p T W Lhat lead B hH hL hP hF hH₀ hH₁ hH₂ hp hmap hLhat hRhat hPhat
    hWcurve hTcurve hr₀ hr₁ hrErr hrI hL₁ hL₂ hL₃ hR₁ hP₁ hP₂ hRaw₁ hRaw₂ hRaw₃
  have hm₀ : 0 < m := by linarith only [hm]
  have hJ : V ∈ J := ⟨hlV.le,le_rfl⟩
  have hD := hSol.2.1
  have hΩ := hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hr := hSol.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hφ := hSol.2.2.2.2.1
  have hf := rrF1ChDef_subintervalDiffeomorphism hlV 2 hH hF
  have hFV := hf.mapsTo hJ
  have hExp := rr64b2Sides_anomalyExpThree hH₀
  have enlarge {x y c' : ℝ} (hc' : c' ≤ C) (hy : 0 ≤ y) (h : x ≤ c'*y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hc' hy)
  have adjustLapse {x j : ℝ} (h : x ≤ Cₜ*T^(-1/2:ℝ)*W^j) : x ≤ C*(W^j*T^(-(1/2):ℝ)) := by
    rw [neg_div, mul_assoc, mul_comm (T^(-(1/2):ℝ))] at h
    exact enlarge hCT (by positivity) h
  have hL₃' := adjustLapse hL₃
  simp only [lead,neg_div] at hL₃'
  have hLapse := rr64b2Sides_lapseEndpointRows hD hS hSD hlV hV hJ hV₁ hb hm₀ hIndex hC hK
    hH hL hF hH₀ hH₁ hΩ (fun _ _ => rfl) hp hmap hLhat
    (adjustLapse hL₁) (adjustLapse hL₂) hL₃'
  have hSigned := rr64b2Sides_signedScalarEndpoint hD hS hSD hlV hJ hV hV₁ hb hm hmN hc hC hK hA
    hH hP hF hH₀ hH₁ (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hH₂)
    hExp hφ (fun _ _ => rfl) hp hmap hPhat (enlarge hCS (by positivity) hRaw₁)
    (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using enlarge hCS (by positivity) hRaw₂)
    (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using enlarge hCSC (by positivity) hRaw₃)
    hr₀ hr₁ hrErr hTcurve
  have hWeighted := rr64b2Sides_scalarEndpointFromT2 hD hS hSD hf.uniqueDiffOn' hmap hr hφ
    hRhat hPhat hFV hp hb (abs_pos.mpr hV.ne) hV₁ hm₀.le hC hWcurve hr₀
    (by simpa only [iteratedDerivWithin_one, Nat.cast_one] using enlarge hCT (by positivity) hR₁)
    (by rw [hrI]; simpa only [iteratedDerivWithin_one, Nat.cast_one] using enlarge hCT (by positivity) hP₁)
    (by rw [hrI]; simpa only [Nat.cast_ofNat] using enlarge hCT (by positivity) hP₂)
  refine ⟨hWeighted,?_,?_,?_⟩
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hLapse.1
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hSigned
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hLapse.2

/-- Graph node RR-64-B2-SIDES (C23 §4). The scalar-flux and second-lapse
matching rows use the corrected weight when passed to the fibre proof. -/
theorem rr64b2Sides_lowerTraceLabel {N m V Vhat T B Bφ BΩ x y : ℝ}
    (hN : 3 ≤ N) (hm : 3 ≤ m) (hmN : m ≤ N) (hT : 0 ≤ T)
    (hVhat : |Vhat| ≤ 2*|V|) (hV : |V| ≤ 2*|Vhat|)
    (hBφ : 0 ≤ Bφ) (hBΩ : 0 ≤ BΩ)
    (hφB : Bφ*(2:ℝ)^(2*N) ≤ B) (hΩB : BΩ*(2:ℝ)^(2*N) ≤ B)
    (hφ : x ≤ Bφ*|V|^(m-2)) (hΩ : y ≤ BΩ*(|V|^(m-2)*T^(-(1/2):ℝ))) :
    x ≤ B*|Vhat|^(m-2) ∧ y ≤ B*|Vhat|^(m-2)*T^(-(1/2):ℝ) := by
  have hW := (rr64b2Sides_compareLabelPowers (n := N) (abs_nonneg Vhat) (abs_nonneg V) hVhat hV
    (m-2) (by linarith only [hm]) (by linarith only [hmN,hN])).2
  refine ⟨?_,?_⟩
  · exact hφ.trans (((mul_le_mul_of_nonneg_left hW hBφ).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hφB (by positivity)))
  · have h := (mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ T^(-(1/2):ℝ))).trans_eq
      (mul_assoc ((2:ℝ)^(2*N)) (|Vhat|^(m-2)) (T^(-(1/2):ℝ)))
    rw [mul_assoc]
    exact hΩ.trans (((mul_le_mul_of_nonneg_left h hBΩ).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hΩB (by positivity)))

end CriticalCollapse.FrontierSIDES
