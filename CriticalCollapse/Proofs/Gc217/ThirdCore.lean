module

public import CriticalCollapse.Proofs.Gc217.HolderTools

@[expose] public section

/-!
# Pointwise algebra behind `|Ψ‴| + [Ψ‴]_β` in CTX-GC(a)

Source: L.684-688. Notation as in `SecondCore`: with
`g₀ = r(u₁,·)`, `g_c = r̄(u₁,·)`, `e = g_c′∘Ψ`, `p_j = Ψ^{(j)}`, `a_j = g₀^{(j)}`,
`b_j = g_c^{(j)}∘Ψ`, the three differentiated cone identities are
`e p₁ = a₁`, `e p₂ = a₂ − b₂ p₁²`, `e p₃ = a₃ − b₃ p₁³ − 3 b₂ p₁ p₂` (the source formula for
`Ψ‴`). Step-0 bounds: `p₁ ∈ [2/K,2K]`, `|p₂| ≤ 2G`, `a₁ ∈ [K⁻¹,K]`, `|a₂| ≤ G`.
-/

namespace CriticalCollapse.Gc217

/-- CTX-GC(a), pointwise step: `e = a₁/p₁ ∈ [(2K²)⁻¹, K²/2]`
and `|b₂| ≤ K²(G+K²G)/4`. -/
theorem cone_pointwise_bounds {K G p1 p2 e a1 a2 b2 : ℝ} (hK : 0 < K)
    (hp1 : 2/K ≤ p1 ∧ p1 ≤ 2*K) (hp2 : |p2| ≤ 2*G) (ha1 : K⁻¹ ≤ a1 ∧ a1 ≤ K) (ha2 : |a2| ≤ G)
    (hI1 : e*p1 = a1) (hI2 : e*p2 = a2 - b2*p1^2) :
    (2*K^2)⁻¹ ≤ e ∧ e ≤ K^2/2 ∧ |b2| ≤ K^2*(G + K^2*G)/4 := by
  have hKi : 0 < K⁻¹ := inv_pos.mpr hK
  have h2K : 0 < 2/K := by positivity
  have hp10 : 0 < p1 := h2K.trans_le hp1.1
  have hex : e = a1/p1 := eq_div_of_mul_eq hp10.ne' hI1
  have helo : (2*K^2)⁻¹ ≤ e := by
    rw [hex]
    have h1 : K⁻¹/(2*K) ≤ a1/p1 := div_le_div₀ (hKi.le.trans ha1.1) ha1.1 hp10 hp1.2
    have h2 : K⁻¹/(2*K) = (2*K^2)⁻¹ := by field_simp
    linarith
  have hehi : e ≤ K^2/2 := by
    rw [hex]
    have h1 : a1/p1 ≤ K/(2/K) := div_le_div₀ hK.le ha1.2 h2K hp1.1
    have h2 : K/(2/K) = K^2/2 := by field_simp
    linarith
  have he0 : 0 ≤ e := (by positivity : (0:ℝ) ≤ (2*K^2)⁻¹).trans helo
  refine ⟨helo, hehi, ?_⟩
  have hsq : 4/K^2 ≤ p1^2 := by
    have := pow_le_pow_left₀ h2K.le hp1.1 2
    rwa [div_pow, show (2:ℝ)^2 = 4 by norm_num] at this
  have heq : b2*p1^2 = a2 - e*p2 := by linarith
  have hr : |b2| * p1^2 ≤ G + K^2*G := by
    have h1 : |b2| * p1^2 = |a2 - e*p2| := by
      rw [← heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ p1^2)]
    rw [h1]
    calc |a2 - e*p2| ≤ |a2| + |e*p2| := abs_sub _ _
      _ = |a2| + e*|p2| := by rw [abs_mul, abs_of_nonneg he0]
      _ ≤ G + K^2/2*(2*G) := by gcongr
      _ = G + K^2*G := by ring
  have h4 : |b2| * (4/K^2) ≤ G + K^2*G :=
    (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans hr
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h4
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- CTX-GC(a), pointwise sup step: from the third differentiated
cone identity, `|Ψ‴| ≤ 2K²(sA + 8K³ sB + 12 K G S_B)` where `|g₀‴| ≤ sA`, `|g_c‴∘Ψ| ≤ sB`
and `S_B = K²(G+K²G)/4` bounds `|g_c″∘Ψ|`. -/
theorem psiThird_sup_core {K G sA sB p1 p2 p3 e a1 a2 a3 b2 b3 : ℝ} (hK : 0 < K) (hG : 0 ≤ G)
    (hp1 : 2/K ≤ p1 ∧ p1 ≤ 2*K) (hp2 : |p2| ≤ 2*G) (ha1 : K⁻¹ ≤ a1 ∧ a1 ≤ K) (ha2 : |a2| ≤ G)
    (ha3 : |a3| ≤ sA) (hb3 : |b3| ≤ sB)
    (hI1 : e*p1 = a1) (hI2 : e*p2 = a2 - b2*p1^2) (hI3 : e*p3 = a3 - b3*p1^3 - 3*b2*p1*p2) :
    |p3| ≤ 2*K^2*(sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4)) := by
  obtain ⟨helo, -, hb2⟩ := cone_pointwise_bounds hK hp1 hp2 ha1 ha2 hI1 hI2
  have hp10 : 0 < p1 := (by positivity : (0:ℝ) < 2/K).trans_le hp1.1
  have hsB : 0 ≤ sB := (abs_nonneg _).trans hb3
  have he0 : 0 < e := (by positivity : (0:ℝ) < (2*K^2)⁻¹).trans_le helo
  have hcube : |p1^3| ≤ 8*K^3 := by
    rw [abs_of_pos (by positivity)]
    have := pow_le_pow_left₀ hp10.le hp1.2 3
    nlinarith
  have hrhs : |a3 - b3*p1^3 - 3*b2*p1*p2| ≤ sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4) := by
    have h1 : |b3*p1^3| ≤ sB*(8*K^3) := by
      rw [abs_mul]; exact mul_le_mul hb3 hcube (abs_nonneg _) hsB
    have h2 : |3*b2*p1*p2| ≤ 3*(K^2*(G + K^2*G)/4)*(2*K)*(2*G) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_pos hp10]
      gcongr
      exact hp1.2
    have h3 := abs_sub (a3 - b3*p1^3) (3*b2*p1*p2)
    have h4 := abs_sub a3 (b3*p1^3)
    have h5 : 3*(K^2*(G + K^2*G)/4)*(2*K)*(2*G) = 12*K*G*(K^2*(G + K^2*G)/4) := by ring
    have h6 : sB*(8*K^3) = 8*K^3*sB := by ring
    linarith
  have hlhs : (2*K^2)⁻¹ * |p3| ≤ |a3 - b3*p1^3 - 3*b2*p1*p2| := by
    rw [← hI3, abs_mul, abs_of_pos he0]
    exact mul_le_mul_of_nonneg_right helo (abs_nonneg _)
  have h := hlhs.trans hrhs
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)] at h
  linarith

/-- CTX-GC(a), pointwise step: `e = g_c′∘Ψ = a₁/p₁` is
Lipschitz, `|e(x) − e(y)| ≤ (K/2)(G + (K²/2)(2G)) d` from `|Δp₁| ≤ 2Gd`, `|Δa₁| ≤ Gd`. -/
theorem e_lipschitz_core {K G d p1x p1y ex ey a1x a1y : ℝ} (hK : 0 < K)
    (hp1x : 2/K ≤ p1x) (hp1y : 2/K ≤ p1y ∧ p1y ≤ 2*K) (ha1y : K⁻¹ ≤ a1y ∧ a1y ≤ K)
    (hI1x : ex*p1x = a1x) (hI1y : ey*p1y = a1y)
    (hΔp1 : |p1x - p1y| ≤ 2*G*d) (hΔa1 : |a1x - a1y| ≤ G*d) :
    |ex - ey| ≤ (K/2)*(G + K^2/2*(2*G))*d := by
  have h2K : 0 < 2/K := by positivity
  have hp1y0 : 0 < p1y := h2K.trans_le hp1y.1
  have hey : ey = a1y/p1y := eq_div_of_mul_eq hp1y0.ne' hI1y
  have hey0 : 0 ≤ ey := by
    rw [hey]; exact div_nonneg ((inv_pos.mpr hK).le.trans ha1y.1) hp1y0.le
  have heyhi : ey ≤ K^2/2 := by
    rw [hey]
    have h1 : a1y/p1y ≤ K/(2/K) := div_le_div₀ hK.le ha1y.2 h2K hp1y.1
    have h2 : K/(2/K) = K^2/2 := by field_simp
    linarith
  have hq := quotient_pair (Sx := ex) (Sy := ey) (Ex := p1x) (Ey := p1y) (Ax := a1x) (Ay := a1y)
    (Bx := 0) (By := 0) (Px := 0) (Py := 0) h2K hp1x (by rw [mul_comm]; simpa using hI1x)
    (by rw [mul_comm]; simpa using hI1y)
  simp only [abs_zero, sub_self, mul_zero, add_zero, inv_div] at hq
  have h1 : |ey| * |p1x - p1y| ≤ K^2/2*(2*G*d) :=
    mul_le_mul (by rw [abs_of_nonneg hey0]; exact heyhi) hΔp1 (abs_nonneg _) (by positivity)
  calc |ex - ey| ≤ K/2*(|a1x - a1y| + |ey| * |p1x - p1y|) := hq
    _ ≤ K/2*(G*d + K^2/2*(2*G*d)) := by gcongr
    _ = (K/2)*(G + K^2/2*(2*G))*d := by ring

/-- CTX-GC(a), algebraic step: increment of a triple product. -/
theorem prod3_diff (b x p y q s : ℝ) :
    |b*x*p - y*q*s| ≤ |b - y| * |q*s| + |b| * (|x| * |p - s| + |s| * |x - q|) := by
  have he : b*x*p - y*q*s = (b - y)*(q*s) + b*(x*(p - s) + s*(x - q)) := by ring
  rw [he]
  calc |(b - y)*(q*s) + b*(x*(p - s) + s*(x - q))|
      ≤ |(b - y)*(q*s)| + |b*(x*(p - s) + s*(x - q))| := abs_add_le _ _
    _ = |b - y| * |q*s| + |b| * |x*(p - s) + s*(x - q)| := by
        rw [abs_mul (b - y), abs_mul b]
    _ ≤ |b - y| * |q*s| + |b| * (|x| * |p - s| + |s| * |x - q|) := by
        gcongr
        calc |x*(p - s) + s*(x - q)| ≤ |x*(p - s)| + |s*(x - q)| := abs_add_le _ _
          _ = |x| * |p - s| + |s| * |x - q| := by rw [abs_mul, abs_mul]

/-- CTX-GC(a), algebraic step: `|x³ − y³| ≤ 12K²|x − y|` for
`x, y ∈ (0,2K]`. -/
theorem cube_diff {K x y : ℝ} (hx : 0 < x ∧ x ≤ 2*K) (hy : 0 < y ∧ y ≤ 2*K) :
    |x^3 - y^3| ≤ 12*K^2*|x - y| := by
  have he : x^3 - y^3 = (x - y)*(x^2 + x*y + y^2) := by ring
  rw [he, abs_mul, abs_of_pos (by nlinarith [hx.1, hy.1] : 0 < x^2 + x*y + y^2), mul_comm]
  have h1 : x^2 + x*y + y^2 ≤ 12*K^2 := by nlinarith [hx.1, hy.1, hx.2, hy.2]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- CTX-GC(a), pointwise step: the four pieces of the quotient
increment of `Ψ‴` (numerator `a₃ − 3b₂p₁p₂`, `b₃ p₁³`, and the denominator `e`). -/
theorem third_bracket {K G SB LE S sB hA hB d t p1x p1y p2x p2y p3y ex ey a3x a3y b2x b2y b3x b3y : ℝ}
    (hK : 0 < K) (hG : 0 ≤ G) (hSB0 : 0 ≤ SB) (hS0 : 0 ≤ S) (hsB : 0 ≤ sB) (hd0 : 0 ≤ d)
    (hp1x : 0 < p1x ∧ p1x ≤ 2*K) (hp1y : 0 < p1y ∧ p1y ≤ 2*K) (hp2y : |p2y| ≤ 2*G)
    (hb2x : |b2x| ≤ SB) (hb3x : |b3x| ≤ sB) (hp3y : |p3y| ≤ S)
    (hΔp1 : |p1x - p1y| ≤ 2*G*d) (hΔp2 : |p2x - p2y| ≤ S*d) (hΔb2 : |b2x - b2y| ≤ sB*(2*K)*d)
    (hΔe : |ex - ey| ≤ LE*d) (hΔa3 : |a3x - a3y| ≤ hA*t) (hΔb3 : |b3x - b3y| ≤ hB*(1+2*K)*t) :
    |(a3x - 3*b2x*p1x*p2x) - (a3y - 3*b2y*p1y*p2y)| + |b3x| * |p1x^3 - p1y^3| +
      |p1y^3| * |b3x - b3y| + |p3y| * |ex - ey| ≤
    hA*t + 3*(sB*(2*K)*d*(2*K*(2*G)) + SB*(2*K*(S*d) + 2*G*(2*G*d))) +
      sB*(12*K^2*(2*G*d)) + 8*K^3*(hB*(1+2*K)*t) + S*(LE*d) := by
  have hBQ := prod3_diff b2x p1x p2x b2y p1y p2y
  have hqs : |p1y*p2y| ≤ 2*K*(2*G) := by
    rw [abs_mul, abs_of_pos hp1y.1]; exact mul_le_mul hp1y.2 hp2y (abs_nonneg _) (by positivity)
  have hBQ' : |b2x*p1x*p2x - b2y*p1y*p2y| ≤
      sB*(2*K)*d*(2*K*(2*G)) + SB*(2*K*(S*d) + 2*G*(2*G*d)) := by
    refine hBQ.trans ?_
    rw [abs_of_pos hp1x.1]
    have t1 : |b2x - b2y| * |p1y*p2y| ≤ sB*(2*K)*d*(2*K*(2*G)) :=
      mul_le_mul hΔb2 hqs (abs_nonneg _) (by positivity)
    have t2 : p1x * |p2x - p2y| + |p2y| * |p1x - p1y| ≤ 2*K*(S*d) + 2*G*(2*G*d) :=
      add_le_add (mul_le_mul hp1x.2 hΔp2 (abs_nonneg _) (by positivity))
        (mul_le_mul hp2y hΔp1 (abs_nonneg _) (by positivity))
    have t3 : |b2x| * (p1x * |p2x - p2y| + |p2y| * |p1x - p1y|) ≤
        SB*(2*K*(S*d) + 2*G*(2*G*d)) :=
      mul_le_mul hb2x t2 (add_nonneg (mul_nonneg hp1x.1.le (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hSB0
    linarith
  have hA : |(a3x - 3*b2x*p1x*p2x) - (a3y - 3*b2y*p1y*p2y)| ≤
      hA*t + 3*(sB*(2*K)*d*(2*K*(2*G)) + SB*(2*K*(S*d) + 2*G*(2*G*d))) := by
    have he : (a3x - 3*b2x*p1x*p2x) - (a3y - 3*b2y*p1y*p2y) =
        (a3x - a3y) - 3*(b2x*p1x*p2x - b2y*p1y*p2y) := by ring
    rw [he]
    have h1 := abs_sub (a3x - a3y) (3*(b2x*p1x*p2x - b2y*p1y*p2y))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h1
    linarith
  have hP : |p1x^3 - p1y^3| ≤ 12*K^2*(2*G*d) :=
    (cube_diff hp1x hp1y).trans (mul_le_mul_of_nonneg_left hΔp1 (by positivity))
  have hPy : |p1y^3| ≤ 8*K^3 := by
    rw [abs_of_pos (pow_pos hp1y.1 3)]
    have := pow_le_pow_left₀ hp1y.1.le hp1y.2 3
    nlinarith
  have hT2 : |b3x| * |p1x^3 - p1y^3| ≤ sB*(12*K^2*(2*G*d)) :=
    mul_le_mul hb3x hP (abs_nonneg _) hsB
  have hT3 : |p1y^3| * |b3x - b3y| ≤ 8*K^3*(hB*(1+2*K)*t) :=
    mul_le_mul hPy hΔb3 (abs_nonneg _) (by positivity)
  have hT4 : |p3y| * |ex - ey| ≤ S*(LE*d) :=
    mul_le_mul hp3y hΔe (abs_nonneg _) hS0
  linarith

/-- CTX-GC(a), final arithmetic of the `Ψ‴` increment: the
bracket of `third_bracket` with `S = s₀ + s₁ sA + s₂ sB` is at most
`(1 + k₀ + k_A + k_B + k_H)(1 + sA + sB + hA + hB) t`. -/
theorem third_final_arith {K G SB LE s0 s1 s2 k0 kA kB kH sA sB hA hB d t X : ℝ}
    (hk0 : k0 = 3*(SB*(2*K*s0 + 4*G^2)) + s0*LE) (hkA : kA = 3*(SB*(2*K*s1)) + s1*LE)
    (hkB : kB = 3*(8*K^2*G + SB*(2*K*s2)) + 24*K^2*G + s2*LE) (hkH : kH = 8*K^3*(1+2*K))
    (hk00 : 0 ≤ k0) (hkA0 : 0 ≤ kA) (hkB0 : 0 ≤ kB) (hkH0 : 0 ≤ kH)
    (hsA : 0 ≤ sA) (hsB : 0 ≤ sB) (hA0 : 0 ≤ hA) (hB0 : 0 ≤ hB) (hd0 : 0 ≤ d) (hdt : d ≤ t)
    (hX : X ≤ hA*t + 3*(sB*(2*K)*d*(2*K*(2*G)) + SB*(2*K*((s0 + s1*sA + s2*sB)*d) + 2*G*(2*G*d))) +
      sB*(12*K^2*(2*G*d)) + 8*K^3*(hB*(1+2*K)*t) + (s0 + s1*sA + s2*sB)*(LE*d)) :
    X ≤ (1 + k0 + kA + kB + kH)*(1 + sA + sB + hA + hB)*t := by
  have e1 : 3*(sB*(2*K)*d*(2*K*(2*G)) + SB*(2*K*((s0 + s1*sA + s2*sB)*d) + 2*G*(2*G*d))) +
      sB*(12*K^2*(2*G*d)) + (s0 + s1*sA + s2*sB)*(LE*d) = k0*d + kA*sA*d + kB*sB*d := by
    rw [hk0, hkA, hkB]; ring
  have e2 : 8*K^3*(hB*(1+2*K)*t) = kH*hB*t := by rw [hkH]; ring
  have hd1 : k0*d ≤ k0*t := mul_le_mul_of_nonneg_left hdt hk00
  have hd2 : kA*sA*d ≤ kA*sA*t := mul_le_mul_of_nonneg_left hdt (mul_nonneg hkA0 hsA)
  have hd3 : kB*sB*d ≤ kB*sB*t := mul_le_mul_of_nonneg_left hdt (mul_nonneg hkB0 hsB)
  have hfin : hA + k0 + kA*sA + kB*sB + kH*hB ≤ (1 + k0 + kA + kB + kH)*(1 + sA + sB + hA + hB) := by
    have h1 : (1 + k0 + kA + kB + kH)*(1 + sA + sB + hA + hB) - (hA + k0 + kA*sA + kB*sB + kH*hB) =
        1 + sA + sB + hB + k0*(sA + sB + hA + hB) + kA*(1 + sB + hA + hB) + kB*(1 + sA + hA + hB) +
          kH*(1 + sA + sB + hA) := by ring
    have h2 : 0 ≤ 1 + sA + sB + hB + k0*(sA + sB + hA + hB) + kA*(1 + sB + hA + hB) +
        kB*(1 + sA + hA + hB) + kH*(1 + sA + sB + hA) := by
      have := mul_nonneg hk00 (by positivity : (0:ℝ) ≤ sA + sB + hA + hB)
      have := mul_nonneg hkA0 (by positivity : (0:ℝ) ≤ 1 + sB + hA + hB)
      have := mul_nonneg hkB0 (by positivity : (0:ℝ) ≤ 1 + sA + hA + hB)
      have := mul_nonneg hkH0 (by positivity : (0:ℝ) ≤ 1 + sA + sB + hA)
      linarith
    linarith
  have ht0 : 0 ≤ t := hd0.trans hdt
  have hfin' : (hA + k0 + kA*sA + kB*sB + kH*hB)*t ≤
      (1 + k0 + kA + kB + kH)*(1 + sA + sB + hA + hB)*t := mul_le_mul_of_nonneg_right hfin ht0
  have hexp : (hA + k0 + kA*sA + kB*sB + kH*hB)*t = hA*t + k0*t + kA*sA*t + kB*sB*t + kH*hB*t := by
    ring
  linarith

end CriticalCollapse.Gc217
