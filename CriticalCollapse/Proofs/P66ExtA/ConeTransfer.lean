module

public import CriticalCollapse.Proofs.P66ExtA.Transfer
public import CriticalCollapse.Proofs.P66ExtA.ScalarRadial

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-TRANS (P66-CLOSE §3.3, Steps 1–2): the full weighted
C3 composition estimate, including its first and second orders, with the
source constant 5 K^3 F. All derivatives are within their original domains. -/
theorem weightedComposition_three_bounds {S T : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f V : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f T) (hV : ContDiffOn ℝ 3 V S)
    (hmap : MapsTo V S T) {K F t : ℝ} (hK : 1 ≤ K) (hF : 0 ≤ F) (ht : 0 ≤ t)
    (hfRows : ∀ w ∈ T, ∀ j ∈ Icc (1 : ℕ) 3,
      |iteratedDerivWithin j f T w| ≤ F*t^j)
    (hVRows : ∀ w ∈ S,
      |derivWithin V S w| ≤ K ∧
      |iteratedDerivWithin 2 V S w| ≤ K*t ∧
      |iteratedDerivWithin 3 V S w| ≤ K*t^2) :
    ContDiffOn ℝ 3 (f ∘ V) S ∧
    ∀ w ∈ S, ∀ j ∈ Icc (1 : ℕ) 3,
      |iteratedDerivWithin j (f ∘ V) S w| ≤ 5*K^3*F*t^j := by
  have hK0 : 0 ≤ K := by linarith
  have hK1 : K ≤ K^3 := by nlinarith [sq_nonneg (K-1)]
  have hK2 : K^2 ≤ K^3 := by
    nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  refine ⟨hf.comp hV hmap, ?_⟩
  intro w hw j hj
  have hf₁ : |derivWithin f T (V w)| ≤ F*t := by
    simpa only [iteratedDerivWithin_one, pow_one] using
      hfRows (V w) (hmap hw) 1 (by constructor <;> omega)
  have hf₂ := hfRows (V w) (hmap hw) 2 (by constructor <;> omega)
  have hf₃ := hfRows (V w) (hmap hw) 3 (by constructor <;> omega)
  obtain ⟨hV₁,hV₂,hV₃⟩ := hVRows w hw
  have hc : j = 1 ∨ j = 2 ∨ j = 3 := by obtain ⟨hj1,hj3⟩ := hj; omega
  rcases hc with rfl | rfl | rfl
  · rw [iteratedDerivWithin_one, derivWithin_comp w
      (hf.differentiableOn (by norm_num) (V w) (hmap hw))
      (hV.differentiableOn (by norm_num) w hw) hmap, abs_mul]
    calc
      _ ≤ (F*t)*K := by gcongr
      _ ≤ 5*K^3*F*t^1 := by
        have h := mul_le_mul_of_nonneg_right hK1 (mul_nonneg hF ht)
        nlinarith [mul_nonneg (pow_nonneg hK0 3) (mul_nonneg hF ht)]
  · rw [iteratedDerivWithin_comp_two ((hf (V w) (hmap hw)).of_le (by norm_num))
      ((hV w hw).of_le (by norm_num)) hT hS hw hmap]
    calc
      _ ≤ |iteratedDerivWithin 2 f T (V w) * derivWithin V S w^2| +
          |derivWithin f T (V w) * iteratedDerivWithin 2 V S w| := abs_add_le _ _
      _ = |iteratedDerivWithin 2 f T (V w)| * |derivWithin V S w|^2 +
          |derivWithin f T (V w)| * |iteratedDerivWithin 2 V S w| := by
            simp only [abs_mul, abs_pow]
      _ ≤ (F*t^2)*K^2 + (F*t)*(K*t) := by gcongr
      _ ≤ 5*K^3*F*t^2 := by
        have h₁ := mul_le_mul_of_nonneg_right hK1 (mul_nonneg hF (sq_nonneg t))
        have h₂ := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hF (sq_nonneg t))
        nlinarith [mul_nonneg (pow_nonneg hK0 3) (mul_nonneg hF (sq_nonneg t))]
  · rw [iteratedDerivWithin_comp_three (hf (V w) (hmap hw)) (hV w hw) hT hS hw hmap]
    have hb := compositionThird_bound hK hF ht hf₁ hf₂ hf₃ hV₁ hV₂ hV₃
    convert hb using 1
    congr 1
    ring

/-- Graph node P66-TRANS (P66-CLOSE §3.3 Step 4, L2/L3): a next-jet
bound gives the corresponding outgoing jet increment, including at zero
and at the far endpoint of the closed outgoing interval. -/
theorem withinJet_increment {W M : ℝ} {j : ℕ} (hW : 0 < W)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (j+1 : ℕ) f (Icc 0 W))
    (hBound : ∀ w ∈ Icc 0 W, |iteratedDerivWithin (j+1) f (Icc 0 W) w| ≤ M) :
    ∀ w ∈ Icc 0 W,
      |iteratedDerivWithin j f (Icc 0 W) w - iteratedDerivWithin j f (Icc 0 W) 0| ≤ M*w := by
  let S := Icc (0 : ℝ) W
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hW
  have hd (w : ℝ) (hw : w ∈ S) :
      HasDerivWithinAt
        (fun z => iteratedDerivWithin j f S z - iteratedDerivWithin j f S 0)
        (iteratedDerivWithin (j+1) f S w) S w := by
    have h := (hf.differentiableOn_iteratedDerivWithin
      (show (j : WithTop ℕ∞) < (j+1 : ℕ) by exact_mod_cast Nat.lt_succ_self j)
      hS w hw).hasDerivWithinAt.sub_const (iteratedDerivWithin j f S 0)
    simpa only [iteratedDerivWithin_succ] using h
  exact fun w hw => meanValue_zero hd (sub_self _) hBound hw

/-- Graph node P66-TRANS (P66-CLOSE §3.3 Step 4): the entire k=2
outgoing remainder/increment check from the pure C3 scalar/log-lapse and
radius bounds. The matched ingoing coefficients are supplied separately
by P66-CORNER; here the coefficients are the outgoing datum's own jets. -/
theorem outgoingRemainderAndIncrements {W C U β : ℝ} (hW : 0 < W) (hC : 0 ≤ C)
    {φ ω r : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (Icc 0 W)) (hω : ContDiffOn ℝ 3 ω (Icc 0 W))
    (hr : ContDiffOn ℝ 4 r (Icc 0 W))
    (hφRows : ∀ w ∈ Icc 0 W, ∀ j ∈ Icc (1 : ℕ) 3,
      |iteratedDerivWithin j φ (Icc 0 W) w| ≤ C*|U|^((j : ℝ)*β))
    (hωRows : ∀ w ∈ Icc 0 W, ∀ j ∈ Icc (1 : ℕ) 3,
      |iteratedDerivWithin j ω (Icc 0 W) w| ≤ C*|U|^((j : ℝ)*β))
    (hrRows : ∀ w ∈ Icc 0 W, ∀ j ∈ Icc (1 : ℕ) 3,
      |iteratedDerivWithin j r (Icc 0 W) w| ≤ C*|U|^((j : ℝ)*β+1)) :
    let ψ := exteriorPsi φ (fun j => iteratedDerivWithin j φ (Icc 0 W) 0)
    ∀ w ∈ Icc 0 W,
      (|ψ w| ≤ C*w^3*|U|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ C*w^2*|U|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ C*w*|U|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ω (Icc 0 W) w-iteratedDerivWithin j ω (Icc 0 W) 0| ≤
          C*w*|U|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) r (Icc 0 W) w-
          iteratedDerivWithin (i+1) r (Icc 0 W) 0| ≤ C*w*|U|^(((i : ℝ)+2)*β+1)) := by
  have hTaylor := exteriorPsi_taylor hW
    (show 0 ≤ C*|U|^(3*β) by positivity) hφ
    (fun w hw => hφRows w hw 3 (by constructor <;> omega)) (fun _ _ => rfl)
  dsimp only
  intro w hw
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using hTaylor w hw
  · intro j hj
    have hjN : (j : WithTop ℕ∞)+1 ≤ 3 := by exact_mod_cast (show j+1 ≤ 3 by omega)
    have h := withinJet_increment hW (hω.of_le hjN)
      (fun v hv => hωRows v hv (j+1) (by constructor <;> omega)) w hw
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using h
  · intro i hi
    have hiN : (i+1 : ℕ)+1 ≤ 4 := by omega
    have h := withinJet_increment hW (hr.of_le (by exact_mod_cast hiN))
      (fun v hv => hrRows v hv ((i+1)+1) (by constructor <;> omega)) w hw
    have he : (((i+1)+1 : ℕ) : ℝ)*β+1 = ((i : ℝ)+2)*β+1 := by push_cast; ring
    rw [he] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end CriticalCollapse.P66ExtA
