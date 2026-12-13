module

public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-64-A (C3). The radius comparability and chart jet estimates
bound all three Leibniz expressions for the weighted scalar flux.
Here (P = \sqrt U\), (Q = |V|^m\), and (W = |V|\). -/
theorem rr64A_curveWeightedFluxJets {P Q W s A B r₁ r₂ f₁ f₂ f₃ : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q) (hW : 0 < W) (hs : 0 < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlo : P ≤ B*s) (hhi : s ≤ B*P) (hQP : Q^2 ≤ P^2)
    (hr₁ : |r₁| *W ≤ A*Q^2) (hr₂ : |r₂| *W^2 ≤ A*Q^2)
    (hf₁ : |f₁| *W ≤ A*Q/P) (hf₂ : |f₂| *W^2 ≤ A*Q/P)
    (hf₃ : |f₃| *W^3 ≤ A*Q/P) :
    let s₁ := r₁/(2*s)
    let s₂ := r₂/(2*s)-r₁^2/(4*s^3)
    let C := A*B+3*A^2*B+A^3*B^3
    |s*f₁| *W ≤ C*Q ∧
    |s*f₂+s₁*f₁| *W^2 ≤ C*Q ∧
    |s*f₃+2*s₁*f₂+s₂*f₁| *W^3 ≤ C*Q := by
  intro s₁ s₂ C
  have hInv : s⁻¹ ≤ B/P := (le_div_iff₀ hP).2 (by
    calc
      s⁻¹*P ≤ s⁻¹*(B*s) := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hs.le)
      _ = B := by rw [mul_left_comm,inv_mul_cancel₀ hs.ne',mul_one])
  have hInv2 : (2*s)⁻¹ ≤ B/P :=
    (inv_le_inv₀ (by positivity) hs).2 (by linarith only [hs]) |>.trans hInv
  have hInv3 : (4*s^3)⁻¹ ≤ B^3/P^3 := by
    calc
      _ ≤ (s^3)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2 (by
        have h : 0 ≤ s^3 := by positivity
        linarith only [h])
      _ = (s⁻¹)^3 := by rw [inv_pow]
      _ ≤ (B/P)^3 := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hInv 3
      _ = _ := div_pow _ _ _
  have hS₁ : |s₁| *W ≤ A*B*Q^2/P := by
    dsimp only [s₁]
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*s),div_eq_mul_inv]
    calc
      _ = (|r₁| *W)*(2*s)⁻¹ := by ring
      _ ≤ (A*Q^2)*(B/P) := mul_le_mul hr₁ hInv2 (by positivity) (by positivity)
      _ = _ := by ring
  have hA₂ : |r₂/(2*s)| *W^2 ≤ A*B*Q^2/P := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*s),div_eq_mul_inv]
    calc
      _ = (|r₂| *W^2)*(2*s)⁻¹ := by ring
      _ ≤ (A*Q^2)*(B/P) := mul_le_mul hr₂ hInv2 (by positivity) (by positivity)
      _ = _ := by ring
  have hQrat : Q^2/P^2 ≤ 1 := (div_le_one (by positivity)).2 hQP
  have hB₂ : |r₁^2/(4*s^3)| *W^2 ≤ A^2*B^3*Q^2/P := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*s^3),abs_pow,div_eq_mul_inv]
    calc
      _ = (|r₁| *W)^2*(4*s^3)⁻¹ := by ring
      _ ≤ (A*Q^2)^2*(B^3/P^3) := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hr₁ 2) hInv3 (by positivity) (by positivity)
      _ = (A^2*B^3*Q^2/P)*(Q^2/P^2) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hQrat
  have hS₂ : |s₂| *W^2 ≤ (A*B+A^2*B^3)*Q^2/P := by
    calc
      _ ≤ (|r₂/(2*s)| + |r₁^2/(4*s^3)|)*W^2 :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ A*B*Q^2/P+A^2*B^3*Q^2/P := by rw [add_mul]; exact add_le_add hA₂ hB₂
      _ = _ := by ring
  have hBase {f : ℝ} {k : ℕ} (hf : |f| *W^k ≤ A*Q/P) :
      |s*f| *W^k ≤ A*B*Q := by
    rw [abs_mul,abs_of_pos hs,mul_assoc]
    calc
      _ ≤ (B*P)*(A*Q/P) := mul_le_mul hhi hf (by positivity) (by positivity)
      _ = _ := by field_simp
  have hCross {g f D : ℝ} {j k : ℕ} (hg : |g| *W^j ≤ D*Q^2/P) (hD : 0 ≤ D)
      (hf : |f| *W^k ≤ A*Q/P) : |g*f| *W^(j+k) ≤ D*A*Q := by
    rw [abs_mul,pow_add]
    calc
      _ = (|g| *W^j)*(|f| *W^k) := by ring
      _ ≤ (D*Q^2/P)*(A*Q/P) := mul_le_mul hg hf (by positivity) (by positivity)
      _ = (D*A*Q)*(Q^2/P^2) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hQrat
  have H₁ := hBase (k := 1) (by simpa only [pow_one] using hf₁)
  have H₂ := hBase hf₂
  have H₃ := hBase hf₃
  have H₁₁ := hCross (j := 1) (k := 1) (by simpa only [pow_one] using hS₁)
    (by positivity : 0 ≤ A*B) (by simpa only [pow_one] using hf₁)
  have H₁₂ := hCross (j := 1) (k := 2) (by simpa only [pow_one] using hS₁)
    (by positivity : 0 ≤ A*B) hf₂
  have H₂₁ := hCross (j := 2) (k := 1) hS₂ (by positivity) (by simpa only [pow_one] using hf₁)
  have hN : 0 ≤ A^2*B*Q := by positivity
  have hN' : 0 ≤ A^3*B^3*Q := by positivity
  refine ⟨?_,?_,?_⟩
  · rw [pow_one] at H₁
    dsimp only [C]
    nlinarith only [H₁,hN,hN']
  · calc
      _ ≤ |s*f₂| *W^2+|s₁*f₁| *W^2 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ A*B*Q+(A*B)*A*Q := add_le_add H₂ H₁₁
      _ ≤ _ := by dsimp only [C]; nlinarith only [hN,hN']
  · calc
      _ ≤ (|s*f₃| + |2*s₁*f₂| + |s₂*f₁|)*W^3 :=
        mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (by positivity)
      _ = |s*f₃| *W^3+2*(|s₁*f₂| *W^3)+|s₂*f₁| *W^3 := by
        rw [show 2*s₁*f₂ = 2*(s₁*f₂) by ring,
          abs_mul (2:ℝ) (s₁*f₂),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ ≤ A*B*Q+2*((A*B)*A*Q)+(A*B+A^2*B^3)*A*Q :=
        add_le_add (add_le_add H₃ (mul_le_mul_of_nonneg_left H₁₂ (by norm_num))) H₂₁
      _ = _ := by dsimp only [C]; ring


/-- RR-64-A (C3). The three flux expressions are the actual derivatives
on the closed outgoing chart interval. Positivity is required only on
that interval. -/
theorem rr64A_curveWeightedFluxIdentities {a b : ℝ} {r f : ℝ → ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 2 r (Set.Icc a b))
    (hf : ContDiffOn ℝ 3 f (Set.Icc a b))
    (hpos : ∀ w ∈ Set.Icc a b, 0 < r w) :
    let I := Set.Icc a b
    let r₁ := derivWithin r I
    let r₂ := derivWithin r₁ I
    let f₁ := derivWithin f I
    let f₂ := derivWithin f₁ I
    let f₃ := derivWithin f₂ I
    let s := fun w => Real.sqrt (r w)
    let s₁ := fun w => r₁ w/(2*s w)
    let s₂ := fun w => r₂ w/(2*s w)-(r₁ w)^2/(4*(s w)^3)
    let flux := fun w => s w*f₁ w
    ∀ w ∈ I,
      derivWithin flux I w = s w*f₂ w+s₁ w*f₁ w ∧
      iteratedDerivWithin 2 flux I w = s w*f₃ w+2*s₁ w*f₂ w+s₂ w*f₁ w := by
  intro I r₁ r₂ f₁ f₂ f₃ s s₁ s₂ flux
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hr₁ : ContDiffOn ℝ 1 r₁ I := hr.derivWithin hI (by norm_num)
  have hf₁ : ContDiffOn ℝ 2 f₁ I := hf.derivWithin hI (by norm_num)
  have hf₂ : ContDiffOn ℝ 1 f₂ I := hf₁.derivWithin hI (by norm_num)
  have hDs (w : ℝ) (hw : w ∈ I) : HasDerivWithinAt s (s₁ w) I w :=
    (((hr.differentiableOn (by norm_num)) w hw).hasDerivWithinAt.sqrt (hpos w hw).ne')
  have hf₁' (w : ℝ) (hw : w ∈ I) : HasDerivWithinAt f₁ (f₂ w) I w :=
    ((hf₁.differentiableOn (by norm_num)) w hw).hasDerivWithinAt
  have hFirst : Set.EqOn (derivWithin flux I) (fun w => s w*f₂ w+s₁ w*f₁ w) I :=
    fun w hw => ((hDs w hw).mul (hf₁' w hw)).derivWithin (hI w hw) |>.trans (by ring)
  intro w hw
  refine ⟨hFirst hw,?_⟩
  have hs0 : 0 < s w := Real.sqrt_pos.2 (hpos w hw)
  have hs₁ : HasDerivWithinAt s₁ (s₂ w) I w := by
    have h := ((hr₁.differentiableOn (by norm_num) w hw).hasDerivWithinAt.div
      ((hDs w hw).const_mul 2) (by positivity : 2*s w ≠ 0))
    convert h using 1
    dsimp only [s₁,s₂]
    field_simp [hs0.ne'] <;> ring
  have hf₂' : HasDerivWithinAt f₂ (f₃ w) I w :=
    ((hf₂.differentiableOn (by norm_num)) w hw).hasDerivWithinAt
  have h := (((hDs w hw).mul hf₂').add (hs₁.mul (hf₁' w hw))).derivWithin (hI w hw)
  change derivWithin (fun z => s z*f₂ z+s₁ z*f₁ z) I w = _ at h
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one,
    derivWithin_congr hFirst (hFirst hw),h]
  ring

/-- RR-64-A (C3). The scalar-flux row through order two follows on
the actual outgoing interval from the radius and scalar jet bounds. -/
theorem rr64A_curveWeightedFluxWithin {a b w U m A B : ℝ} {r f : ℝ → ℝ}
    (hab : a < b) (hw : w ∈ Set.Icc a b) (hw0 : w < 0) (hU : 0 < U)
    (hr : ContDiffOn ℝ 2 r (Set.Icc a b)) (hf : ContDiffOn ℝ 3 f (Set.Icc a b))
    (hpos : ∀ z ∈ Set.Icc a b, 0 < r z) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let I := Set.Icc a b
    let W := |w|
    let P := Real.sqrt U
    let Q := W^m
    let s := Real.sqrt (r w)
    let flux := fun z => Real.sqrt (r z)*derivWithin f I z
    let C := A*B+3*A^2*B+A^3*B^3
    P ≤ B*s → s ≤ B*P → W^(2*m) ≤ U →
    |derivWithin r I w| * W ≤ A*Q^2 →
    |iteratedDerivWithin 2 r I w| * W^2 ≤ A*Q^2 →
    |derivWithin f I w| * W ≤ A*Q/P →
    |iteratedDerivWithin 2 f I w| * W^2 ≤ A*Q/P →
    |iteratedDerivWithin 3 f I w| * W^3 ≤ A*Q/P →
    |flux w| ≤ C*W^(m-1) ∧
    |derivWithin flux I w| ≤ C*W^(m-2) ∧
    |iteratedDerivWithin 2 flux I w| ≤ C*W^(m-3) := by
  intro I W P Q s flux C hlo hhi hWU hr₁ hr₂ hf₁ hf₂ hf₃
  have hW : 0 < W := abs_pos.mpr hw0.ne
  have hQP : Q^2 ≤ P^2 := by
    dsimp only [Q,P]
    rw [Real.sq_sqrt hU.le,← Real.rpow_mul_natCast hW.le]
    norm_num only [Nat.cast_ofNat, mul_comm m]
    exact hWU
  have h₂ (g : ℝ → ℝ) : iteratedDerivWithin 2 g I =
      derivWithin (derivWithin g I) I := by
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
  have h₃ : iteratedDerivWithin 3 f I = derivWithin (derivWithin (derivWithin f I) I) I := by
    rw [show (3:ℕ) = 2+1 by rfl,iteratedDerivWithin_succ,h₂]
  obtain ⟨H₁,H₂,H₃⟩ := rr64A_curveWeightedFluxJets
    (r₂ := derivWithin (derivWithin r I) I w) (f₂ := derivWithin (derivWithin f I) I w)
    (f₃ := derivWithin (derivWithin (derivWithin f I) I) I w) (Real.sqrt_pos.2 hU)
    (Real.rpow_nonneg hW.le m) hW (Real.sqrt_pos.2 (hpos w hw)) hA hB hlo hhi hQP hr₁
    (by rwa [← h₂]) hf₁ (by rwa [← h₂]) (by rwa [← h₃])
  obtain ⟨hId₁,hId₂⟩ := rr64A_curveWeightedFluxIdentities hab hr hf hpos w hw
  have hConvert {g : ℝ} {k : ℕ} (H : |g| * W^k ≤ C*Q) : |g| ≤ C*W^(m-k) := by
    apply (le_div_iff₀ (pow_pos hW k)).2 at H
    rwa [mul_div_assoc,← Real.rpow_natCast,← Real.rpow_sub hW] at H
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.cast_one,flux] using hConvert (k := 1) (by simpa only [pow_one] using H₁)
  · rw [hId₁]
    simpa only [Nat.cast_ofNat] using hConvert (k := 2) H₂
  · rw [hId₂]
    simpa only [Nat.cast_ofNat] using hConvert (k := 3) H₃

end CriticalCollapse.RrChainB
