module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarFromRows
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarMatching
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseFromRows
public import CriticalCollapse.Proofs.EpsChainB.FirstStripFourthRadius

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set EpsChainB GarfEight

/-- Multiplication by the square root of the radius exchanges the
incoming half-power in the scalar estimate. -/
private theorem weightedScalarJet {r X x C e j z : ℝ} (hC : 0 ≤ C)
    (hX : 0 < X) (hr : r ≤ C*X)
    (hz : |z| ≤ C*(X^e+x^j*X^(-(1/2):ℝ))) :
    |Real.sqrt r*z| ≤ (C*Real.sqrt C)*(X^(e+1/2)+x^j) := by
  have hSqrt : Real.sqrt r ≤ Real.sqrt C*X^(1/2:ℝ) := by
    simpa only [Real.sqrt_mul hC, Real.sqrt_eq_rpow] using Real.sqrt_le_sqrt hr
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt C*X^(1/2:ℝ))*(C*(X^e+x^j*X^(-(1/2):ℝ))) :=
      mul_le_mul hSqrt hz (abs_nonneg _) (by positivity)
    _ = (C*Real.sqrt C)*(X^(1/2:ℝ)*X^e+x^j*(X^(1/2:ℝ)*X^(-(1/2):ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hX, ← Real.rpow_add hX,
        show (1/2:ℝ)+e=e+1/2 by ring, show (1/2:ℝ)+ -(1/2) = 0 by norm_num,
        Real.rpow_zero,mul_one]

/-- The sum of the three nonnegative coefficients majorizes each
individual coefficient. -/
private theorem upperRowsCommonCoefficient {C₁ C₂ C₃ w₁ w₂ w₃ b₁ b₂ b₃ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hb₁ : b₁ ≤ C₁*w₁) (hb₂ : b₂ ≤ C₂*w₂) (hb₃ : b₃ ≤ C₃*w₃) :
    b₁ ≤ (1+C₁+C₂+C₃)*w₁ ∧ b₂ ≤ (1+C₁+C₂+C₃)*w₂ ∧ b₃ ≤ (1+C₁+C₂+C₃)*w₃ :=
  ⟨hb₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂,hC₃]) hw₁),
    hb₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁,hC₃]) hw₂),
    hb₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁,hC₂]) hw₃)⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§5.2–5.4). On a corrected
fibre, the lower rows and signed matching traces give the three pure
outgoing upper rows. The coefficient is uniform in the real exponent
and in the chart labels. Here the weights use the original power label. -/
theorem rr64b2Sides_upperFibreRows {Λ N K C J B : ℝ}
    (hK : 0 ≤ K) (hC : 4 ≤ C) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ M > 0, ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {u b v W c m α H : ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    (∀ q ∈ D, 0 < r q) → u ≤ b → b < 0 → |u| ≤ 1 → W < 0 → |W| ≤ 1 →
    3 ≤ m → m ≤ N → 2*m*c^2 = 2*m-1 → |c| ≤ 1 → 13/8 ≤ α →
    Real.exp (-3*H) ≤ J →
    |W|^m ≤ K*|b| → |W|^(m-1) ≤ K*|b| → |b|^(2-α) ≤ K*|W| →
    (∀ t ∈ Icc u b, (t,v) ∈ D) →
    (∀ t ∈ Ico u b, ∃ l d : ℝ, l < d ∧ v ∈ Icc l d ∧ Icc u t ×ˢ Icc l d ⊆ D) →
    let U := partialU D
    let V := partialV D
    let L := fun q => Real.log (Ω q)
    let a := c^2
    let x := |W|
    let T := |b|
    let S := fun t => Real.sqrt (r (t,v))*V (V (V φ)) (t,v)
    let lead := Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W
    |S b-Real.sqrt (T/2)*lead| ≤ B*x^(m-2) →
    |V (V (V L)) (b,v) - Real.exp (-3*H)*
      iteratedDerivWithin 3 (fun w => Real.log (chartLapse c m b w)) (Iio 0) W| ≤
      B*(x^(m-2)*T^(-(1/2):ℝ)) →
    (∀ t ∈ Icc u b,
      let p := (t,v)
      let X := |t|
      X/4 ≤ r p ∧ |r p| ≤ C*X ∧ |r p-X/2| ≤ C*X^(a+2) ∧
      |Ω p| ≤ C*X^a ∧ |U φ p| ≤ C*X^(-1:ℝ) ∧ |U φ p-c/X| ≤ C*X^(1-α) ∧
      |V r p| ≤ C*(X^(a+2)+x^(2*m-1)) ∧
      |V (V r) p| ≤ C*(X^(2*a+3)+X^(a+2)*(x^(m-1)*T^(-(1/2):ℝ))+x^(2*m-2)) ∧
      |V (V (V r)) p| ≤ C*(X^(3*a+4)+X^(a+2)*(x^(m-2)*T^(-(1/2):ℝ))+x^(2*m-3)) ∧
      |V φ p| ≤ C*(X^(a+1)+x^(m-1)*X^(-(1/2):ℝ)) ∧
      |U (V φ) p| ≤ C*(X^a+x^(m-1)*X^(-(3/2):ℝ)) ∧
      |V (V φ) p| ≤ C*(X^(2*a+2)+x^(m-2)*X^(-(1/2):ℝ)) ∧
      |U (V (V φ)) p| ≤ C*(X^(2*a+1)+x^(m-2)*X^(-(3/2):ℝ)) ∧
      |V L p| ≤ C*(X^(a+1)+x^(m-1)*T^(-(1/2):ℝ)) ∧
      |V (V L) p| ≤ C*(X^(2*a+2)+x^(m-2)*T^(-(1/2):ℝ))) →
    let p := (u,v)
    let X := |u|
    |S u| ≤ M*(X^(3*a+7/2)+x^(m-3)+x^(m-2)*T^(-(1/2):ℝ)*X^(a+3/2)) ∧
    |V (V (V L)) p| ≤ M*(X^(3*a+3)+x^(m-2)*T^(-(1/2):ℝ)+x^(m-3)*X^(-(1/2):ℝ)) ∧
    |V (V (V (V r))) p| ≤ M*(X^(4*a+5)+X^(a+2)*x^(m-2)*T^(-(1/2):ℝ)+x^(m-3)) := by
  let F := max 32 (C*(1+K))
  let k := max 1 (Real.sqrt K)
  let O := 2*C^6*(8+4*K^2)+2*(F^5*(8*k+6*(3+k)+1))
  let P := B+12*J*N^3
  let E := (|Λ|/2*(C^2+2*C^3*(1+K))+6*C^2)*(4+Real.sqrt K) +
    (2*C*O*(1+2*K)+4*C*P+8*(6*C)*P*K)
  let Dφ := O*(1+K)+2*P
  let DΩ := B+E+24*J*N^3
  let A := C + C*Real.sqrt C + Dφ + DΩ
  let Dr := (A*max 1 ((1/4:ℝ)^(-(1/2):ℝ)))^3*(40+40*K+2*K^2)
  have hC₀ : 0 ≤ C := by linarith
  have hF := (show (0:ℝ) ≤ 32 by norm_num).trans (le_max_left 32 (C*(1+K)))
  have hk := zero_le_one.trans (le_max_left 1 (Real.sqrt K))
  have hO : 0 ≤ O := by dsimp only [O]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hDφ : 0 ≤ Dφ := by dsimp only [Dφ]; positivity
  have hDΩ : 0 ≤ DΩ := by dsimp only [DΩ]; positivity
  have hCA : C ≤ A := by dsimp only [A]; linarith only [hDφ,hDΩ,show 0 ≤ C*Real.sqrt C by positivity]
  have hA : 1 ≤ A := (show 1 ≤ C by linarith only [hC]).trans hCA
  have hDr : 0 ≤ Dr := by dsimp only [Dr]; positivity
  refine ⟨1+Dφ+DΩ+Dr, by positivity, ?_⟩
  intro D Ω r φ u b v W c m α H hSol hcl hPos hub hb hu hW hW₁ hm hmN hc hc₁ hα hExp
    hCurve hCurve₂ hCurve₃ hSeg hRect U V L a x T S lead hTrace hLTrace hRows p X
  have hx := abs_pos.mpr hW.ne
  have hT := abs_pos.mpr hb.ne
  have ha : 0 ≤ a := sq_nonneg c
  have hX := abs_pos.mpr (hub.trans_lt hb).ne
  have hTX : T ≤ X := by
    dsimp only [T,X]
    rw [abs_of_neg hb,abs_of_neg (hub.trans_lt hb)]
    exact neg_le_neg hub
  have hOᵤ := firstStrip_thirdScalarOscillationFromRows hSol hcl hPos hb hu hx hW₁ ha hm
    hK hC hSeg hRect hCurve (by
      intro t ht
      obtain ⟨hr₀,_,_,_,hφu,_,hr₁,hr₂,hr₃,hφ₁,hφuv,hφ₂,hφuvv,_,_⟩ := hRows t ht
      exact ⟨hr₀,hr₁,hr₂,hr₃,hφu,hφuv,hφuvv,hφ₁,hφ₂⟩)
  have hCurve₁ : x^m*T^(-1:ℝ) ≤ K := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hT]
    exact hCurve
  have hP₁ : 12*J*N^3 ≤ P := by dsimp only [P]; linarith only [hB]
  have hL₃ : |V (V (V L)) p| ≤ DΩ*(X^(3*a+3)+x^(m-2)*T^(-(1/2):ℝ)+x^(m-3)*X^(-(1/2):ℝ)) := by
    apply firstStrip_thirdLapseFromRows hSol hcl hPos hub hb hu hW hW₁ hm hmN hc hc₁ hα hExp
      hK (by linarith only [hC] : 1 ≤ C) hB hO hP₁ hCurve₁ hCurve₂ hCurve₃ hSeg hRect
    · intro t ht
      obtain ⟨hr₀,_,hr,ho,hφu,hφu',_,_,_,hφ₁,hφuv,hφ₂,hφuvv,hl₁,hl₂⟩ := hRows t ht
      exact ⟨hr₀,hr,hφu,hφu',ho,hl₁,hl₂,hφ₁,hφuv,hφ₂,hφuvv⟩
    · exact hOᵤ
    · exact hTrace.trans (mul_le_mul_of_nonneg_right
        (show B ≤ P by dsimp only [P]; exact le_add_of_nonneg_right (by positivity)) (by positivity))
    · exact hLTrace
  have hLead : |Real.sqrt (T/2)*lead| ≤ (12*J*N^3)*x^(m-3) := by
    have h := firstStrip_garfThirdScalarBound hm hmN hc₁ hb hW
    have hSqrt : Real.sqrt (T/2)*T^(-(1/2):ℝ) ≤ 1 := by
      calc
        _ ≤ Real.sqrt T*T^(-(1/2):ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hT])) (by positivity)
        _ = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]; norm_num
    dsimp only [lead]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.sqrt (T/2)*(J*(12*N^3*x^(m-3)*T^(-(1/2):ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hExp h (abs_nonneg _) hJ) (Real.sqrt_nonneg _)
      _ = (12*J*N^3*x^(m-3))*(Real.sqrt (T/2)*T^(-(1/2):ℝ)) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSqrt (by positivity : 0 ≤ 12*J*N^3*x^(m-3))
  have hTrace' : |S b| ≤ P*(x^(m-3)+x^(m-2)) := by
    calc
      |S b| ≤ |S b-Real.sqrt (T/2)*lead|+|Real.sqrt (T/2)*lead| := by
        simpa only [sub_add_cancel] using abs_add_le (S b-Real.sqrt (T/2)*lead) (Real.sqrt (T/2)*lead)
      _ ≤ B*x^(m-2)+(12*J*N^3)*x^(m-3) := add_le_add hTrace hLead
      _ ≤ _ := by
        apply le_of_sub_nonneg
        convert (show 0 ≤ B*x^(m-3)+(12*J*N^3)*x^(m-2) by positivity) using 1
        dsimp only [P]
        ring
  have huB : u ∈ Icc u b := ⟨le_rfl,hub⟩
  have hφ₃ := firstStrip_thirdScalarFromMatchingWeight hb hx hW₁ hK hO hP hCurve (hOᵤ u huB) hTrace'
  obtain ⟨hr₀,hr,_,_,_,_,hr₁,hr₂,hr₃,hφ₁,_,hφ₂,_,hl₁,hl₂⟩ := hRows u huB
  have hR : r p ≤ C*X := (le_abs_self _).trans hr
  have hw₁ := weightedScalarJet hC₀ hX hR hφ₁
  have hw₂ := weightedScalarJet hC₀ hX hR hφ₂
  rw [show a+1+1/2 = a+3/2 by ring] at hw₁
  rw [show 2*a+2+1/2 = 2*a+5/2 by ring] at hw₂
  have widen {d z F : ℝ} (hFA : F ≤ A) (hd : 0 ≤ d) (hz : z ≤ F*d) : z ≤ A*d :=
    hz.trans (mul_le_mul_of_nonneg_right hFA hd)
  have hWA : C*Real.sqrt C ≤ A := by dsimp only [A]; linarith only [hC₀,hDφ,hDΩ]
  have hφA : Dφ ≤ A := by dsimp only [A]; linarith only [hC₀,hDΩ,show 0 ≤ C*Real.sqrt C by positivity]
  have hΩA : DΩ ≤ A := by dsimp only [A]; linarith only [hC₀,hDφ,show 0 ≤ C*Real.sqrt C by positivity]
  have hFourth := firstStrip_fourthRadiusOutgoing hSol (hSeg _ huB) hX hu hx hW₁ hT hTX ha hm
    hA (by norm_num : (0:ℝ) < 1/4) hK hCurve (by linarith only [hr₀])
    (widen hCA (by positivity) hr) (widen hCA (by positivity) hr₁)
    (by simpa only [mul_assoc] using widen hCA (by positivity) hr₂)
    (by simpa only [mul_assoc] using widen hCA (by positivity) hr₃)
    (widen hWA (by positivity) hw₁) (widen hWA (by positivity) hw₂)
    (by
      have he : X^(a+3/2)*x^(m-2)*T^(-(1/2):ℝ) = x^(m-2)*T^(-(1/2):ℝ)*X^(a+3/2) := by ring
      rw [he]
      exact widen hφA (by positivity) hφ₃)
    (widen hCA (by positivity) hl₁) (widen hCA (by positivity) hl₂)
    (widen hΩA (by positivity) hL₃)
  exact upperRowsCommonCoefficient hDφ hDΩ hDr (by positivity) (by positivity) (by positivity)
    hφ₃ hL₃ hFourth

end CriticalCollapse.FrontierW74
