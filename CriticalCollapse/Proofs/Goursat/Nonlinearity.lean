module

public import Mathlib

@[expose] public section

/-!
# The Goursat nonlinearity `F` of the reduced double-null system

Graph nodes GT-10#bielecki-contraction and GT-17 ( §2.4,
L.320-336, and §2.8, L.619-620). The unknown is `X = (r, ω, φ) ∈ ℝ × ℝ × ℝ` with `ω = log Ω²`;
`A ≈ ∂_u X`, `B ≈ ∂_v X`. We define `F = (F_r, F_ω, F_φ)` and prove the structure bounds (ii)
of GT-10 on the set `‖X‖, ‖B‖ ≤ M_X`, `r ≥ r₀`:
`‖F‖ ≤ K (1 + ‖A‖)` and
`‖F(X,A,B) - F(X',A',B')‖ ≤ K (1 + ‖A‖)(‖X - X'‖ + ‖B - B'‖) + K ‖A - A'‖`,
with the explicit constant `K = (1 + Λ̄) e^{M_X} (1 + M_X) (1 + 1/r₀)²` (`|Λ| ≤ Λ̄`).
Norms on `ℝ × ℝ × ℝ` are the sup norm.
-/

namespace CriticalCollapse
namespace Goursat

open Set

/-- The Goursat nonlinearity ( GT-10 (i), L.320-324): for `X = (r, ω, φ)`,
`A = (A_r, A_ω, A_φ)`, `B = (B_r, B_ω, B_φ)`,
`F_r = (Λ/2) e^ω r`, `F_ω = -A_φ B_φ + (Λ/2) e^ω`, `F_φ = -(A_r B_φ + B_r A_φ)/(2r)`.
The double-null wave equations (arXiv v1 L.824-826) read `∂_u ∂_v X = F(X, ∂_u X, ∂_v X)`. -/
noncomputable def waveF (Λ : ℝ) (X A B : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Λ / 2 * Real.exp X.2.1 * X.1,
   -(A.2.2 * B.2.2) + Λ / 2 * Real.exp X.2.1,
   -(A.1 * B.2.2 + B.1 * A.2.2) / (2 * X.1))

/-- The structure constant `K(Λ̄, r₀, M_X) = (1 + Λ̄) e^{M_X} (1 + M_X) (1 + 1/r₀)²`
of GT-10 (ii), here one constant for both `K₀` and `K₁`. -/
noncomputable def structK (Λbar r₀ Mx : ℝ) : ℝ :=
  (1 + Λbar) * Real.exp Mx * (1 + Mx) * (1 + 1 / r₀) ^ 2

lemma abs_exp_sub_exp_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have key : ∀ a b : ℝ, a ≤ b → |b| ≤ M → |Real.exp b - Real.exp a| ≤ Real.exp M * |b - a| := by
    intro a b hab hb
    have h1 : Real.exp b * (1 + (a - b)) ≤ Real.exp a := by
      have := Real.add_one_le_exp (a - b)
      calc Real.exp b * (1 + (a - b)) ≤ Real.exp b * Real.exp (a - b) := by
            rw [add_comm]; exact mul_le_mul_of_nonneg_left this (Real.exp_pos b).le
        _ = Real.exp a := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    have hbM : Real.exp b ≤ Real.exp M := Real.exp_le_exp.mpr (le_trans (le_abs_self b) hb)
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hab)]
    nlinarith [mul_le_mul_of_nonneg_right hbM (sub_nonneg.mpr hab)]
  rcases le_total x y with h | h
  · rw [abs_sub_comm (Real.exp x), abs_sub_comm x]; exact key x y h hy
  · exact key y x h hx

section bounds

variable {Λ Λbar r₀ Mx : ℝ}

lemma structK_facts (hΛbar : 0 ≤ Λbar) (hr₀ : 0 < r₀) (hMx : 0 ≤ Mx) :
    1 ≤ structK Λbar r₀ Mx ∧ Mx ≤ structK Λbar r₀ Mx ∧
    Λbar * Real.exp Mx * (1 + Mx) ≤ structK Λbar r₀ Mx ∧
    Mx * (1 / r₀) ≤ structK Λbar r₀ Mx ∧ 1 / r₀ ≤ structK Λbar r₀ Mx ∧
    Mx * (1 / r₀) ^ 2 ≤ structK Λbar r₀ Mx := by
  have hρ : 0 < 1 / r₀ := by positivity
  set ρ := 1 / r₀
  have he : 1 ≤ Real.exp Mx := Real.one_le_exp hMx
  have hq1 : 1 ≤ (1 + ρ) ^ 2 := by nlinarith
  have hq2 : ρ ≤ (1 + ρ) ^ 2 := by nlinarith
  have hq3 : ρ ^ 2 ≤ (1 + ρ) ^ 2 := by nlinarith
  have hA : 1 ≤ (1 + Λbar) * Real.exp Mx := by nlinarith
  have hA0 : 0 ≤ (1 + Λbar) * Real.exp Mx := by linarith
  have hB : (1 : ℝ) ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) := by nlinarith
  have hB' : Mx ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) := by nlinarith
  have hB0 : 0 ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) := by positivity
  unfold structK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : Λbar * Real.exp Mx * (1 + Mx) ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) := by
      have : 0 ≤ Real.exp Mx * (1 + Mx) := by positivity
      nlinarith
    nlinarith
  · calc Mx * ρ ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) * ρ :=
          mul_le_mul_of_nonneg_right hB' hρ.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hq2 hB0
  · calc ρ = 1 * ρ := (one_mul ρ).symm
      _ ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) * (1 + ρ) ^ 2 :=
          mul_le_mul hB hq2 hρ.le hB0
  · calc Mx * ρ ^ 2 ≤ (1 + Λbar) * Real.exp Mx * (1 + Mx) * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right hB' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hq3 hB0

lemma comps_le {X : ℝ × ℝ × ℝ} {M : ℝ} (h : ‖X‖ ≤ M) :
    |X.1| ≤ M ∧ |X.2.1| ≤ M ∧ |X.2.2| ≤ M := by
  have h1 := norm_prod_le_iff.mp h
  have h2 := norm_prod_le_iff.mp h1.2
  simp only [Real.norm_eq_abs] at h1 h2
  exact ⟨h1.1, h2.1, h2.2⟩

lemma norm_le_of_comps {X : ℝ × ℝ × ℝ} {M : ℝ} (h1 : |X.1| ≤ M) (h2 : |X.2.1| ≤ M)
    (h3 : |X.2.2| ≤ M) : ‖X‖ ≤ M :=
  norm_prod_le_iff.mpr ⟨by simpa using h1, norm_prod_le_iff.mpr ⟨by simpa using h2,
    by simpa using h3⟩⟩

/-- GT-10 (ii), first bound: `‖F(X,A,B)‖ ≤ K (1 + ‖A‖)` when `‖X‖, ‖B‖ ≤ M_X` and `r ≥ r₀`. -/
theorem waveF_norm_le (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) {X A B : ℝ × ℝ × ℝ}
    (hX : ‖X‖ ≤ Mx) (hB : ‖B‖ ≤ Mx) (hr : r₀ ≤ X.1) :
    ‖waveF Λ X A B‖ ≤ structK Λbar r₀ Mx * (1 + ‖A‖) := by
  have hΛbar : 0 ≤ Λbar := (abs_nonneg Λ).trans hΛ
  have hMx : 0 ≤ Mx := (norm_nonneg X).trans hX
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := structK_facts hΛbar hr₀ hMx
  set K := structK Λbar r₀ Mx
  obtain ⟨xr, xw, xp⟩ := comps_le hX
  obtain ⟨br, bw, bp⟩ := comps_le hB
  obtain ⟨ar, aw, ap⟩ := comps_le (le_refl ‖A‖)
  set a := ‖A‖
  have ha : 0 ≤ a := norm_nonneg A
  have hexp : Real.exp X.2.1 ≤ Real.exp Mx := Real.exp_le_exp.mpr ((le_abs_self _).trans xw)
  have hexp0 : 0 < Real.exp X.2.1 := Real.exp_pos _
  have hr0 : 0 < X.1 := lt_of_lt_of_le hr₀ hr
  have hΛ2 : |Λ / 2| ≤ Λbar := by
    rw [abs_div, abs_two]; linarith [abs_nonneg Λ]
  apply norm_le_of_comps
  · -- F_r
    simp only [waveF]
    rw [abs_mul, abs_mul, abs_of_pos hexp0]
    have : |Λ / 2| * Real.exp X.2.1 * |X.1| ≤ Λbar * Real.exp Mx * (1 + Mx) := by
      have h1 : |Λ / 2| * Real.exp X.2.1 ≤ Λbar * Real.exp Mx :=
        mul_le_mul hΛ2 hexp hexp0.le hΛbar
      exact mul_le_mul h1 (by linarith) (abs_nonneg _) (by positivity)
    nlinarith
  · -- F_ω
    simp only [waveF]
    have h1 : |-(A.2.2 * B.2.2)| ≤ a * Mx := by
      rw [abs_neg, abs_mul]; exact mul_le_mul ap bp (abs_nonneg _) ha
    have h2 : |Λ / 2 * Real.exp X.2.1| ≤ Λbar * Real.exp Mx := by
      rw [abs_mul, abs_of_pos hexp0]; exact mul_le_mul hΛ2 hexp hexp0.le hΛbar
    have h3 : Λbar * Real.exp Mx ≤ K := by
      have : Λbar * Real.exp Mx ≤ Λbar * Real.exp Mx * (1 + Mx) := by
        have : 0 ≤ Λbar * Real.exp Mx := by positivity
        nlinarith
      linarith
    calc |-(A.2.2 * B.2.2) + Λ / 2 * Real.exp X.2.1|
        ≤ |-(A.2.2 * B.2.2)| + |Λ / 2 * Real.exp X.2.1| := abs_add_le _ _
      _ ≤ a * Mx + Λbar * Real.exp Mx := add_le_add h1 h2
      _ ≤ K * (1 + a) := by nlinarith
  · -- F_φ
    simp only [waveF]
    have hnum : |-(A.1 * B.2.2 + B.1 * A.2.2)| ≤ 2 * (a * Mx) := by
      rw [abs_neg]
      calc |A.1 * B.2.2 + B.1 * A.2.2| ≤ |A.1 * B.2.2| + |B.1 * A.2.2| := abs_add_le _ _
        _ = |A.1| * |B.2.2| + |B.1| * |A.2.2| := by rw [abs_mul, abs_mul]
        _ ≤ a * Mx + Mx * a := add_le_add (mul_le_mul ar bp (abs_nonneg _) ha)
            (mul_le_mul br ap (abs_nonneg _) hMx)
        _ = 2 * (a * Mx) := by ring
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * X.1)]
    rw [div_le_iff₀ (by linarith)]
    have : 2 * (a * Mx) ≤ K * (1 + a) * (2 * X.1) := by
      have hk : Mx ≤ K * X.1 := by
        have := k4
        have hh : Mx * (1 / r₀) * r₀ = Mx := by field_simp
        have : Mx ≤ K * r₀ := by
          calc Mx = Mx * (1 / r₀) * r₀ := hh.symm
            _ ≤ K * r₀ := mul_le_mul_of_nonneg_right k4 hr₀.le
        nlinarith
      nlinarith
    linarith

/-- Component `r` of the Lipschitz bound. -/
lemma waveF_lip_r {Λ Λbar Mx dX ω ω' r r' : ℝ} (hΛ2 : |Λ / 2| ≤ Λbar) (hMx : 0 ≤ Mx)
    (hw : |ω| ≤ Mx) (hw' : |ω'| ≤ Mx) (hr' : |r'| ≤ Mx) (hdr : |r - r'| ≤ dX)
    (hdw : |ω - ω'| ≤ dX) :
    |Λ / 2 * Real.exp ω * r - Λ / 2 * Real.exp ω' * r'| ≤ Λbar * Real.exp Mx * (1 + Mx) * dX := by
  have hdX : 0 ≤ dX := (abs_nonneg _).trans hdr
  have hexp : Real.exp ω ≤ Real.exp Mx := Real.exp_le_exp.mpr ((le_abs_self _).trans hw)
  have hexp0 : 0 < Real.exp ω := Real.exp_pos _
  have hedif : |Real.exp ω - Real.exp ω'| ≤ Real.exp Mx * dX :=
    (abs_exp_sub_exp_le hw hw').trans (mul_le_mul_of_nonneg_left hdw (Real.exp_pos _).le)
  have e1 : Λ / 2 * Real.exp ω * r - Λ / 2 * Real.exp ω' * r' =
      Λ / 2 * (Real.exp ω * (r - r') + r' * (Real.exp ω - Real.exp ω')) := by ring
  rw [e1, abs_mul]
  have h2 : |Real.exp ω * (r - r') + r' * (Real.exp ω - Real.exp ω')| ≤
      Real.exp Mx * (1 + Mx) * dX := by
    calc _ ≤ |Real.exp ω * (r - r')| + |r' * (Real.exp ω - Real.exp ω')| := abs_add_le _ _
      _ = Real.exp ω * |r - r'| + |r'| * |Real.exp ω - Real.exp ω'| := by
          rw [abs_mul, abs_mul, abs_of_pos hexp0]
      _ ≤ Real.exp Mx * dX + Mx * (Real.exp Mx * dX) :=
          add_le_add (mul_le_mul hexp hdr (abs_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul hr' hedif (abs_nonneg _) hMx)
      _ = Real.exp Mx * (1 + Mx) * dX := by ring
  have h0 : 0 ≤ Real.exp Mx * (1 + Mx) * dX := by positivity
  calc |Λ / 2| * |_| ≤ |Λ / 2| * (Real.exp Mx * (1 + Mx) * dX) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ Λbar * (Real.exp Mx * (1 + Mx) * dX) := mul_le_mul_of_nonneg_right hΛ2 h0
    _ = Λbar * Real.exp Mx * (1 + Mx) * dX := by ring

/-- Component `ω` of the Lipschitz bound. -/
lemma waveF_lip_w {Λ Λbar Mx a dX dA dB ω ω' Ap Ap' Bp Bp' : ℝ} (hΛ2 : |Λ / 2| ≤ Λbar)
    (hΛbar : 0 ≤ Λbar) (hMx : 0 ≤ Mx) (hw : |ω| ≤ Mx) (hw' : |ω'| ≤ Mx) (hAp : |Ap| ≤ a)
    (hBp' : |Bp'| ≤ Mx) (hdw : |ω - ω'| ≤ dX) (hdB : |Bp - Bp'| ≤ dB) (hdA : |Ap - Ap'| ≤ dA) :
    |-(Ap * Bp) + Λ / 2 * Real.exp ω - (-(Ap' * Bp') + Λ / 2 * Real.exp ω')| ≤
      a * dB + Mx * dA + Λbar * Real.exp Mx * dX := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hAp
  have hedif : |Real.exp ω - Real.exp ω'| ≤ Real.exp Mx * dX :=
    (abs_exp_sub_exp_le hw hw').trans (mul_le_mul_of_nonneg_left hdw (Real.exp_pos _).le)
  have e1 : -(Ap * Bp) + Λ / 2 * Real.exp ω - (-(Ap' * Bp') + Λ / 2 * Real.exp ω') =
      -(Ap * (Bp - Bp') + Bp' * (Ap - Ap')) + Λ / 2 * (Real.exp ω - Real.exp ω') := by ring
  rw [e1]
  have h1 : |-(Ap * (Bp - Bp') + Bp' * (Ap - Ap'))| ≤ a * dB + Mx * dA := by
    rw [abs_neg]
    calc _ ≤ |Ap * (Bp - Bp')| + |Bp' * (Ap - Ap')| := abs_add_le _ _
      _ = |Ap| * |Bp - Bp'| + |Bp'| * |Ap - Ap'| := by rw [abs_mul, abs_mul]
      _ ≤ a * dB + Mx * dA := add_le_add (mul_le_mul hAp hdB (abs_nonneg _) ha)
          (mul_le_mul hBp' hdA (abs_nonneg _) hMx)
  have h2 : |Λ / 2 * (Real.exp ω - Real.exp ω')| ≤ Λbar * (Real.exp Mx * dX) := by
    rw [abs_mul]; exact mul_le_mul hΛ2 hedif (abs_nonneg _) hΛbar
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ a * dB + Mx * dA + Λbar * (Real.exp Mx * dX) := add_le_add h1 h2
    _ = _ := by ring

/-- Component `φ` of the Lipschitz bound. -/
lemma waveF_lip_p {r₀ Mx a dX dA dB r r' Ar Ar' Ap Ap' Br Br' Bp Bp' : ℝ} (hr₀ : 0 < r₀)
    (hMx : 0 ≤ Mx) (hr : r₀ ≤ r) (hr' : r₀ ≤ r') (hAr : |Ar| ≤ a) (hAp : |Ap| ≤ a)
    (hBr : |Br| ≤ Mx) (hBp : |Bp| ≤ Mx) (hBr' : |Br'| ≤ Mx) (hBp' : |Bp'| ≤ Mx)
    (hdr : |r - r'| ≤ dX) (hdBr : |Br - Br'| ≤ dB) (hdBp : |Bp - Bp'| ≤ dB)
    (hdAr : |Ar - Ar'| ≤ dA) (hdAp : |Ap - Ap'| ≤ dA) :
    |-(Ar * Bp + Br * Ap) / (2 * r) - -(Ar' * Bp' + Br' * Ap') / (2 * r')| ≤
      (a * dB + Mx * dA) * (1 / r₀) + a * Mx * (1 / r₀) ^ 2 * dX := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hAr
  have hdX : 0 ≤ dX := (abs_nonneg _).trans hdr
  have hdA : 0 ≤ dA := (abs_nonneg _).trans hdAr
  have hdB : 0 ≤ dB := (abs_nonneg _).trans hdBr
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hr0' : 0 < r' := lt_of_lt_of_le hr₀ hr'
  set N := Ar * Bp + Br * Ap
  set N' := Ar' * Bp' + Br' * Ap'
  have e1 : -N / (2 * r) - -N' / (2 * r') =
      -((N - N') / (2 * r') + N * (r' - r) / (2 * r * r')) := by
    field_simp; ring
  rw [e1, abs_neg]
  have hNN : |N - N'| ≤ 2 * (a * dB) + 2 * (Mx * dA) := by
    have e2 : N - N' = Ar * (Bp - Bp') + Bp' * (Ar - Ar') +
        (Ap * (Br - Br') + Br' * (Ap - Ap')) := by simp only [N, N']; ring
    rw [e2]
    have t1 : |Ar * (Bp - Bp')| ≤ a * dB := by
      rw [abs_mul]; exact mul_le_mul hAr hdBp (abs_nonneg _) ha
    have t2 : |Bp' * (Ar - Ar')| ≤ Mx * dA := by
      rw [abs_mul]; exact mul_le_mul hBp' hdAr (abs_nonneg _) hMx
    have t3 : |Ap * (Br - Br')| ≤ a * dB := by
      rw [abs_mul]; exact mul_le_mul hAp hdBr (abs_nonneg _) ha
    have t4 : |Br' * (Ap - Ap')| ≤ Mx * dA := by
      rw [abs_mul]; exact mul_le_mul hBr' hdAp (abs_nonneg _) hMx
    calc _ ≤ |Ar * (Bp - Bp') + Bp' * (Ar - Ar')| +
          |Ap * (Br - Br') + Br' * (Ap - Ap')| := abs_add_le _ _
      _ ≤ (a * dB + Mx * dA) + (a * dB + Mx * dA) :=
          add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
            ((abs_add_le _ _).trans (add_le_add t3 t4))
      _ = _ := by ring
  have hN : |N| ≤ 2 * (a * Mx) := by
    calc |N| ≤ |Ar * Bp| + |Br * Ap| := abs_add_le _ _
      _ = |Ar| * |Bp| + |Br| * |Ap| := by rw [abs_mul, abs_mul]
      _ ≤ a * Mx + Mx * a := add_le_add (mul_le_mul hAr hBp (abs_nonneg _) ha)
          (mul_le_mul hBr hAp (abs_nonneg _) hMx)
      _ = 2 * (a * Mx) := by ring
  have hT1 : |(N - N') / (2 * r')| ≤ (a * dB + Mx * dA) * (1 / r₀) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * r'), div_le_iff₀ (by linarith)]
    have hh : 1 ≤ (1 / r₀) * r' := by
      rw [one_div, ← div_eq_inv_mul, one_le_div hr₀]; exact hr'
    have h0 : 0 ≤ a * dB + Mx * dA := by positivity
    have : (a * dB + Mx * dA) * 1 ≤ (a * dB + Mx * dA) * ((1 / r₀) * r') :=
      mul_le_mul_of_nonneg_left hh h0
    nlinarith
  have hT2 : |N * (r' - r) / (2 * r * r')| ≤ a * Mx * (1 / r₀) ^ 2 * dX := by
    have hden : 0 < 2 * r * r' := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul]
    have hnum : |N| * |r' - r| ≤ 2 * (a * Mx) * dX := by
      rw [abs_sub_comm]; exact mul_le_mul hN hdr (abs_nonneg _) (by positivity)
    have hrr : r₀ * r₀ ≤ r * r' := mul_le_mul hr hr' hr₀.le hr0.le
    have h1 : 1 ≤ (1 / r₀) ^ 2 * (r * r') := by
      rw [div_pow, one_pow, one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
      nlinarith
    have h0 : 0 ≤ a * Mx * dX := by positivity
    have : a * Mx * dX * 1 ≤ a * Mx * dX * ((1 / r₀) ^ 2 * (r * r')) :=
      mul_le_mul_of_nonneg_left h1 h0
    nlinarith
  calc _ ≤ |(N - N') / (2 * r')| + |N * (r' - r) / (2 * r * r')| := abs_add_le _ _
    _ ≤ _ := add_le_add hT1 hT2

/-- The common majorant of the three component bounds. -/
lemma lip_majorant {K a dX dB dA : ℝ} (hK0 : 0 ≤ K) (hdB : 0 ≤ dB) :
    K * dX + K * a * dB + K * dA + K * a * dX ≤ K * (1 + a) * (dX + dB) + K * dA := by
  rw [← sub_nonneg]
  have e : K * (1 + a) * (dX + dB) + K * dA - (K * dX + K * a * dB + K * dA + K * a * dX) =
      K * dB := by ring
  rw [e]; positivity

/-- GT-10 (ii), Lipschitz bound: on the set `‖X‖, ‖B‖ ≤ M_X`, `r ≥ r₀`,
`‖F(X,A,B) - F(X',A',B')‖ ≤ K (1 + ‖A‖)(‖X - X'‖ + ‖B - B'‖) + K ‖A - A'‖`. -/
theorem waveF_lip (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) {X A B X' A' B' : ℝ × ℝ × ℝ}
    (hX : ‖X‖ ≤ Mx) (hB : ‖B‖ ≤ Mx) (hr : r₀ ≤ X.1)
    (hX' : ‖X'‖ ≤ Mx) (hB' : ‖B'‖ ≤ Mx) (hr' : r₀ ≤ X'.1) :
    ‖waveF Λ X A B - waveF Λ X' A' B'‖ ≤
      structK Λbar r₀ Mx * (1 + ‖A‖) * (‖X - X'‖ + ‖B - B'‖) +
        structK Λbar r₀ Mx * ‖A - A'‖ := by
  have hΛbar : 0 ≤ Λbar := (abs_nonneg Λ).trans hΛ
  have hMx : 0 ≤ Mx := (norm_nonneg X).trans hX
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := structK_facts hΛbar hr₀ hMx
  have hΛ2 : |Λ / 2| ≤ Λbar := by
    rw [abs_div, abs_two]; linarith [abs_nonneg Λ]
  obtain ⟨xr, xw, xp⟩ := comps_le hX
  obtain ⟨br, bw, bp⟩ := comps_le hB
  obtain ⟨xr', xw', xp'⟩ := comps_le hX'
  obtain ⟨br', bw', bp'⟩ := comps_le hB'
  obtain ⟨ar, aw, ap⟩ := comps_le (le_refl ‖A‖)
  obtain ⟨dxr, dxw, dxp⟩ := comps_le (le_refl ‖X - X'‖)
  obtain ⟨dbr, dbw, dbp⟩ := comps_le (le_refl ‖B - B'‖)
  obtain ⟨dar, daw, dap⟩ := comps_le (le_refl ‖A - A'‖)
  simp only [Prod.fst_sub, Prod.snd_sub] at dxr dxw dxp dbr dbw dbp dar daw dap
  have hR := waveF_lip_r hΛ2 hMx xw xw' xr' dxr dxw
  have hW := waveF_lip_w hΛ2 hΛbar hMx xw xw' ap bp' dxw dbp dap
  have hP := waveF_lip_p hr₀ hMx hr hr' ar ap br bp br' bp' dxr dbr dbp dar dap
  have ha : 0 ≤ ‖A‖ := norm_nonneg _
  have hdX : 0 ≤ ‖X - X'‖ := norm_nonneg _
  have hdB : 0 ≤ ‖B - B'‖ := norm_nonneg _
  have hdA : 0 ≤ ‖A - A'‖ := norm_nonneg _
  have hK0 : 0 ≤ structK Λbar r₀ Mx := zero_le_one.trans k1
  have hmaj := lip_majorant (a := ‖A‖) (dX := ‖X - X'‖) (dA := ‖A - A'‖) hK0 hdB
  have hΛe : Λbar * Real.exp Mx ≤ Λbar * Real.exp Mx * (1 + Mx) := by
    have : 0 ≤ Λbar * Real.exp Mx := by positivity
    have : Λbar * Real.exp Mx * 1 ≤ Λbar * Real.exp Mx * (1 + Mx) :=
      mul_le_mul_of_nonneg_left (by linarith) this
    linarith
  have v1 : ‖A‖ * ‖B - B'‖ ≤ structK Λbar r₀ Mx * ‖A‖ * ‖B - B'‖ := by
    have := mul_le_mul_of_nonneg_right k1 (mul_nonneg ha hdB)
    linarith only [this, mul_assoc (structK Λbar r₀ Mx) ‖A‖ ‖B - B'‖]
  have v2 : Mx * ‖A - A'‖ ≤ structK Λbar r₀ Mx * ‖A - A'‖ := mul_le_mul_of_nonneg_right k2 hdA
  have v3 : Λbar * Real.exp Mx * (1 + Mx) * ‖X - X'‖ ≤ structK Λbar r₀ Mx * ‖X - X'‖ :=
    mul_le_mul_of_nonneg_right k3 hdX
  have v4 : Λbar * Real.exp Mx * ‖X - X'‖ ≤ Λbar * Real.exp Mx * (1 + Mx) * ‖X - X'‖ :=
    mul_le_mul_of_nonneg_right hΛe hdX
  have v5 : ‖A‖ * ‖B - B'‖ * (1 / r₀) ≤ structK Λbar r₀ Mx * ‖A‖ * ‖B - B'‖ := by
    have := mul_le_mul_of_nonneg_left k5 (mul_nonneg ha hdB)
    have e1 : structK Λbar r₀ Mx * ‖A‖ * ‖B - B'‖ = ‖A‖ * ‖B - B'‖ * structK Λbar r₀ Mx := by
      ring
    linarith only [this, e1]
  have v6 : Mx * ‖A - A'‖ * (1 / r₀) ≤ structK Λbar r₀ Mx * ‖A - A'‖ := by
    have := mul_le_mul_of_nonneg_right k4 hdA
    have e1 : Mx * ‖A - A'‖ * (1 / r₀) = Mx * (1 / r₀) * ‖A - A'‖ := by ring
    linarith only [this, e1]
  have v7 : ‖A‖ * Mx * (1 / r₀) ^ 2 * ‖X - X'‖ ≤ structK Λbar r₀ Mx * ‖A‖ * ‖X - X'‖ := by
    have := mul_le_mul_of_nonneg_right k6 (mul_nonneg ha hdX)
    have e1 : ‖A‖ * Mx * (1 / r₀) ^ 2 * ‖X - X'‖ = Mx * (1 / r₀) ^ 2 * (‖A‖ * ‖X - X'‖) := by
      ring
    have e2 : structK Λbar r₀ Mx * ‖A‖ * ‖X - X'‖ =
        structK Λbar r₀ Mx * (‖A‖ * ‖X - X'‖) := by ring
    linarith only [this, e1, e2]
  have v8 : 0 ≤ structK Λbar r₀ Mx * ‖A‖ * ‖B - B'‖ := by positivity
  have v9 : 0 ≤ structK Λbar r₀ Mx * ‖A‖ * ‖X - X'‖ := by positivity
  have v10 : 0 ≤ structK Λbar r₀ Mx * ‖A - A'‖ := by positivity
  have v11 : 0 ≤ structK Λbar r₀ Mx * ‖X - X'‖ := by positivity
  apply norm_le_of_comps
  · simp only [waveF, Prod.fst_sub]
    linarith only [hR, v3, hmaj, v8, v9, v10]
  · simp only [waveF, Prod.fst_sub, Prod.snd_sub]
    linarith only [hW, v1, v2, v3, v4, hmaj, v9]
  · simp only [waveF, Prod.snd_sub]
    have e1 : (‖A‖ * ‖B - B'‖ + Mx * ‖A - A'‖) * (1 / r₀) =
        ‖A‖ * ‖B - B'‖ * (1 / r₀) + Mx * ‖A - A'‖ * (1 / r₀) := by ring
    linarith only [hP, v5, v6, v7, hmaj, v11, e1]

/-- Continuity of `F` on the region `r ≠ 0`. -/
theorem continuousOn_waveF (Λ : ℝ) :
    ContinuousOn (fun Y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => waveF Λ Y.1 Y.2.1 Y.2.2)
      {Y | Y.1.1 ≠ 0} := by
  intro Y hY
  apply ContinuousAt.continuousWithinAt
  simp only [waveF]
  apply ContinuousAt.prodMk (by fun_prop)
  apply ContinuousAt.prodMk (by fun_prop)
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  simpa using hY

end bounds

end Goursat
end CriticalCollapse
