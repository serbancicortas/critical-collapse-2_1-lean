module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiWeightedAlgebra

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

private theorem riiE1E_ratio {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Y^(1/3:ℝ) ≤ (X+Y)*X^(-(2/3):ℝ) := by
  rcases le_total Y X with h|h
  · calc
      _ ≤ X^(1/3:ℝ) := Real.rpow_le_rpow hY.le h (by norm_num)
      _ = X*X^(-(2/3):ℝ) := by
        nth_rw 2 [← Real.rpow_one X]
        rw [← Real.rpow_add hX]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.le) (by positivity)
  · calc
      _ = Y*Y^(-(2/3):ℝ) := by
        nth_rw 2 [← Real.rpow_one Y]
        rw [← Real.rpow_add hY]
        congr 1
        norm_num
      _ ≤ Y*X^(-(2/3):ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hX h (by norm_num)) hY.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hX.le) (by positivity)

/-- The undifferentiated outgoing radius controls the first radial scalar
jet in both terms of its lower bound. The second jet then costs at most
nine inverse incoming powers. These crude bounds control products with a
second factor that already carries the outgoing remainder. -/
theorem riiE1E_bondiScalarCrude {κ C K : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ D > 0, ∀ {U W a m r ν p₁ p₂ r₂ f₁ f₂ : ℝ},
      0 < U → U ≤ 1 → 0 < W → W ≤ 1 → 0 ≤ a → a ≤ 1 → (7/2:ℝ) ≤ m →
      κ*U ≤ r → κ*(U^(a+2)+W^(2*m-1)) ≤ ν →
      |p₁| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) →
      |Real.sqrt r*p₂| ≤ C*(W^(m-2)+U^(2*a+5/2)) →
      |r₂| ≤ C*(K+2) →
      f₁ = p₁/ν → f₂ = (p₂-r₂*f₁)/ν^2 →
      |f₁| ≤ D*U^(-3:ℝ) ∧ |f₂| ≤ D*U^(-9:ℝ) := by
  let A := 2*C/κ
  let B := 2*C/(Real.sqrt κ*κ^2)
  let J := C*(K+2)*A/κ^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨A+B+J,by positivity,?_⟩
  intro U W a m r ν p₁ p₂ r₂ f₁ f₂ hU hU₁ hW hW₁ ha ha₁ hm hr hν hp₁ hp₂ hr₂ hf₁ hf₂
  let X := U^(a+2)
  let Y := W^(2*m-1)
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hνX : κ*X ≤ ν :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY.le) hκ.le).trans hν
  have hνPos : 0 < ν := (mul_pos hκ hX).trans_le hνX
  have hWdiv : W^(m-1) ≤ Y^(1/3:ℝ) := by
    dsimp only [Y]
    rw [← Real.rpow_mul hW.le]
    exact Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith only [hm])
  have hRX : U^(-(1/2):ℝ)*X^(-(2/3):ℝ) ≤ U^(-3:ℝ) := by
    dsimp only [X]
    rw [← Real.rpow_mul hU.le,← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith only [ha₁])
  have hPower : U^(a+1) ≤ X*U^(-3:ℝ) := by
    dsimp only [X]
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
  have hFirst : |f₁| ≤ A*U^(-3:ℝ) := by
    rw [hf₁,abs_div,abs_of_pos hνPos]
    apply (div_le_iff₀ hνPos).mpr
    have hLead : W^(m-1)*U^(-(1/2):ℝ) ≤ (X+Y)*U^(-3:ℝ) := calc
      _ ≤ ((X+Y)*X^(-(2/3):ℝ))*U^(-(1/2):ℝ) :=
        mul_le_mul_of_nonneg_right (hWdiv.trans (riiE1E_ratio hX hY)) (by positivity)
      _ = (X+Y)*(U^(-(1/2):ℝ)*X^(-(2/3):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRX (by positivity)
    have hPower' := hPower.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.le) (by positivity : 0 ≤ U^(-3:ℝ)))
    calc
      _ ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) := hp₁
      _ ≤ C*((X+Y)*U^(-3:ℝ)+(X+Y)*U^(-3:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hLead hPower') hC.le
      _ = A*U^(-3:ℝ)*(κ*(X+Y)) := by dsimp only [A]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hν (by positivity)
  have hU3 : U^3 ≤ X := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by norm_num; linarith only [ha₁])
  have hν3 : κ*U^3 ≤ ν := (mul_le_mul_of_nonneg_left hU3 hκ.le).trans hνX
  have hrPos := (mul_pos hκ hU).trans_le hr
  have hroot : Real.sqrt κ*U^(1/2:ℝ) ≤ Real.sqrt r := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul hκ.le]
    exact Real.sqrt_le_sqrt hr
  have hP₂ : |p₂| ≤ (2*C/Real.sqrt κ)*U^(-1:ℝ) := by
    have hterm₁ := Real.rpow_le_one hW.le hW₁ (show 0 ≤ m-2 by linarith only [hm])
    have hterm₂ := Real.rpow_le_one hU.le hU₁ (show 0 ≤ 2*a+5/2 by linarith only [ha])
    have hh := hp₂.trans (mul_le_mul_of_nonneg_left
      (show W^(m-2)+U^(2*a+5/2) ≤ 2 by linarith only [hterm₁,hterm₂]) hC.le)
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    have hUhalf : U^(-(1/2):ℝ) ≤ U^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by norm_num)
    have hNum : |p₂| ≤ (2*C/Real.sqrt κ)*U^(-(1/2):ℝ) := by
      apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.sqrt κ*U^(1/2:ℝ)))
      rw [show (2*C/Real.sqrt κ*U^(-(1/2):ℝ))*(Real.sqrt κ*U^(1/2:ℝ)) = C*2 by
        rw [show (2*C/Real.sqrt κ*U^(-(1/2):ℝ))*(Real.sqrt κ*U^(1/2:ℝ)) =
          (2*C/Real.sqrt κ*Real.sqrt κ)*(U^(-(1/2):ℝ)*U^(1/2:ℝ)) by ring,
          ← Real.rpow_add hU]
        norm_num
        field_simp]
      exact (mul_le_mul_of_nonneg_left hroot (abs_nonneg _)).trans (by rwa [mul_comm])
    exact hNum.trans (mul_le_mul_of_nonneg_left hUhalf (by positivity))
  have hDen : κ^2*U^6 ≤ ν^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ κ*U^3) hν3 2
    convert h using 1
    ring
  have hSecond : |f₂| ≤ (B+J)*U^(-9:ℝ) := by
    rw [hf₂,abs_div,abs_of_pos (pow_pos hνPos _)]
    apply (div_le_iff₀ (pow_pos hνPos _)).mpr
    have hFirst' := mul_le_mul hr₂ hFirst (abs_nonneg _) (by positivity : 0 ≤ C*(K+2))
    have hh : U^(-1:ℝ) ≤ U^(-3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by norm_num)
    calc
      _ ≤ |p₂|+|r₂*f₁| := abs_sub _ _
      _ ≤ (2*C/Real.sqrt κ)*U^(-3:ℝ) + C*(K+2)*(A*U^(-3:ℝ)) :=
        add_le_add (hP₂.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
          (by rwa [abs_mul])
      _ = (B+J)*U^(-9:ℝ)*(κ^2*U^6) := by
        rw [show U^6 = U^(6:ℝ) by norm_num [Real.rpow_natCast]]
        rw [show (B+J)*U^(-9:ℝ)*(κ^2*U^(6:ℝ)) =
          ((B+J)*κ^2)*(U^(-9:ℝ)*U^(6:ℝ)) by ring,← Real.rpow_add hU]
        norm_num
        dsimp only [B,J]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)
  exact ⟨hFirst.trans (mul_le_mul_of_nonneg_right (by linarith only [hB,hJ]) (by positivity)),
    hSecond.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity))⟩

/-- The corrected scalar rows supply both kinds of radial estimates used in
the Bondi transport equations. All derivatives are within the closed side
whose chart data supply the coefficients. -/
theorem riiE1E_bondiScalarFromRows {κ C K : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ M > 0, ∀ {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 r D → ContDiffOn ℝ 3 φ D →
      (∀ p ∈ D, 0 < partialV D r p) →
      ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {U W T a m : ℝ}, 0 < U → U ≤ 1 → 0 < W → W ≤ 1 → 0 < T →
      0 ≤ a → a ≤ 1 → (7/2:ℝ) ≤ m →
      W^(m-2)*T^(-(1/2):ℝ) ≤ K*W^(1/2:ℝ) →
      κ*U ≤ r p → κ*(U^(a+2)+W^(2*m-1)) ≤ partialV D r p →
      let v := partialV D
      let R := BdBondi.radial D r
      |v φ p| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) →
      |v (v r) p| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) →
      |v (v (v r)) p| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) →
      |Real.sqrt (r p)*v (v φ) p| ≤ C*(W^(m-2)+U^(2*a+5/2)) →
      |Real.sqrt (r p)*v (v (v φ)) p| ≤
        C*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) →
      |R φ p| ≤ M*(U^(-1:ℝ)+W^(1/2:ℝ)*U^(-4:ℝ)) ∧
      |R (R φ) p| ≤ M*(U^(-2:ℝ)+W^(1/2:ℝ)*U^(-10:ℝ)) ∧
      |R (R (R φ)) p| ≤ M*(U^(-3:ℝ)+W^(1/2:ℝ)*U^(-16:ℝ)) ∧
      |R φ p| ≤ M*U^(-3:ℝ) ∧ |R (R φ) p| ≤ M*U^(-9:ℝ) := by
  obtain ⟨A,hA,hWeighted⟩ := EpsChainB.firstStrip_bondiScalarWeightedAlgebra hκ hC hK
  have hK₀ := zero_le_one.trans hK
  obtain ⟨B,hB,hCrude⟩ := riiE1E_bondiScalarCrude hκ hC hK₀
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro D r φ hD hr hφ hPos p hp U W T a m hU hU₁ hW hW₁ hT ha ha₁ hm hWT hrU hRv
    v R hφ₁ hr₂ hr₃ hφ₂ hφ₃
  have hWFactor : W^(m-1)*T^(-(1/2):ℝ) ≤ K := by
    have hw := Real.rpow_le_rpow_of_exponent_ge hW hW₁ (show m-2 ≤ m-1 by linarith)
    calc
      _ ≤ W^(m-2)*T^(-(1/2):ℝ) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ K*W^(1/2:ℝ) := hWT
      _ ≤ K := mul_le_of_le_one_right hK₀ (Real.rpow_le_one hW.le hW₁ (by norm_num))
  have hr₂' : |v (v r) p| ≤ C*(K+2) := by
    have h₁ := Real.rpow_le_one hU.le hU₁ (show 0 ≤ 2*a+3 by linarith only [ha])
    have h₂ := Real.rpow_le_one hU.le hU₁ (show 0 ≤ a+2 by linarith only [ha])
    have h₃ := Real.rpow_le_one hW.le hW₁ (show 0 ≤ 2*m-2 by linarith only [hm])
    have hh : U^(a+2)*(W^(m-1)*T^(-(1/2):ℝ)) ≤ K :=
      (mul_le_of_le_one_left (by positivity) h₂).trans hWFactor
    apply hr₂.trans
    rw [mul_assoc (U^(a+2))]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₃,hh]) hC.le
  obtain ⟨eq₂,eq₃⟩ := EpsChainB.firstStrip_bondiScalarJetIdentities hD hr hφ
    (fun q hq => (hPos q hq).ne') hp
  have eq₁ : R φ p = v φ p / v r p := rfl
  obtain ⟨h₁,h₂,h₃⟩ := hWeighted hU hU₁ hW hW₁ hT ha ha₁ hm hWT hrU hRv hφ₁ hr₂
    hr₃ hφ₂ hφ₃ eq₁ eq₂ eq₃
  obtain ⟨h₁',h₂'⟩ := hCrude hU hU₁ hW hW₁ ha ha₁ hm hrU hRv hφ₁ hφ₂ hr₂' eq₁ eq₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₃.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₁'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    h₂'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CriticalCollapse.Cond
