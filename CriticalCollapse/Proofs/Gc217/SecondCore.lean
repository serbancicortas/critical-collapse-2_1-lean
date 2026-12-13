module

public import CriticalCollapse.Proofs.Gc217.HolderTools

@[expose] public section

/-!
# Pointwise algebra behind `[Ψ″]_β` in CTX-GC(a)

Source: L.684-688. With `g₀ := r(u₁,·)` (model cone radius,
`H_m = 2g₀`) and `g_c := r̄(u₁,·)` (centre-normalised, `H_c = 2g_c`), differentiating
`H_c ∘ Ψ = H_m` gives `g_c′(Ψ)Ψ′ = g₀′` and `g_c′(Ψ)Ψ″ = g₀″ − g_c″(Ψ)Ψ′²` (the source quotient
formula). This file bounds the increment of `Ψ″` between two points from the increments of
the jets, using only the step-0 bounds `Ψ′ ∈ [2/K,2K]`, `|Ψ″| ≤ 2G`, `∂_v r ∈ [K⁻¹,K]`,
`|∂_v²r| ≤ G`.
-/

namespace CriticalCollapse.Gc217

/-- CTX-GC(a), pointwise core: from the two differentiated cone
identities at `x` and `y` (`e·p₁ = a₁`, `e·p₂ = a₂ − b·p₁²` with `e = g_c′∘Ψ`, `p_j = Ψ^{(j)}`,
`a_j = g₀^{(j)}`, `b = g_c″∘Ψ`), the step-0 bounds, and the increment bounds of `p₁`, `a₁`
(Lipschitz, `d = |x−y| ≤ t`), `a₂` and `b` (Holder, `t = |x−y|^β`), the increment of `Ψ″`
is at most `2K²(1 + c_l + c_B)(1 + h_A + h_B) t` with the displayed explicit `c_l`, `c_B`. -/
theorem psiSecond_pair_core {K G cl cB hA hB d t p1x p1y p2x p2y ex ey a1x a1y a2x a2y bx by' : ℝ}
    (hcl_def : cl = K^2*(G + K^2*G)/4*(8*K*G) + 2*G*((K/2)*(G + K^2/2*(2*G))))
    (hcB_def : cB = 4*K^2*(1+2*K))
    (hK : 0 < K) (hG : 0 ≤ G) (hA0 : 0 ≤ hA) (hB0 : 0 ≤ hB) (hd0 : 0 ≤ d) (hdt : d ≤ t)
    (hp1x : 2/K ≤ p1x ∧ p1x ≤ 2*K) (hp1y : 2/K ≤ p1y ∧ p1y ≤ 2*K)
    (hp2x : |p2x| ≤ 2*G) (hp2y : |p2y| ≤ 2*G)
    (ha1x : K⁻¹ ≤ a1x ∧ a1x ≤ K) (ha1y : K⁻¹ ≤ a1y ∧ a1y ≤ K)
    (ha2x : |a2x| ≤ G)
    (hI1x : ex*p1x = a1x) (hI1y : ey*p1y = a1y)
    (hI2x : ex*p2x = a2x - bx*p1x^2) (hI2y : ey*p2y = a2y - by'*p1y^2)
    (hΔp1 : |p1x - p1y| ≤ 2*G*d) (hΔa1 : |a1x - a1y| ≤ G*d)
    (hΔa2 : |a2x - a2y| ≤ hA*t) (hΔb : |bx - by'| ≤ hB*(1+2*K)*t) :
    |p2x - p2y| ≤ 2*K^2*(1 + cl + cB) * (1 + hA + hB) * t := by
  have hKi : 0 < K⁻¹ := inv_pos.mpr hK
  have h2K : 0 < 2/K := by positivity
  have hp1x0 : 0 < p1x := h2K.trans_le hp1x.1
  have hp1y0 : 0 < p1y := h2K.trans_le hp1y.1
  have ht0 : 0 ≤ t := hd0.trans hdt
  -- e = a₁/p₁ is bounded below by 1/(2K²) and above by K²/2
  have hex : ex = a1x/p1x := eq_div_of_mul_eq hp1x0.ne' hI1x
  have hey : ey = a1y/p1y := eq_div_of_mul_eq hp1y0.ne' hI1y
  have hexlo : (2*K^2)⁻¹ ≤ ex := by
    rw [hex]
    have h1 : K⁻¹/(2*K) ≤ a1x/p1x := div_le_div₀ (hKi.le.trans ha1x.1) ha1x.1 hp1x0 hp1x.2
    have h2 : K⁻¹/(2*K) = (2*K^2)⁻¹ := by field_simp
    linarith
  have hexhi : ex ≤ K^2/2 := by
    rw [hex]
    have h1 : a1x/p1x ≤ K/(2/K) := div_le_div₀ hK.le ha1x.2 h2K hp1x.1
    have h2 : K/(2/K) = K^2/2 := by field_simp
    linarith
  have hey0 : 0 ≤ ey := by rw [hey]; exact div_nonneg (hKi.le.trans ha1y.1) hp1y0.le
  have heyhi : ey ≤ K^2/2 := by
    rw [hey]
    have h1 : a1y/p1y ≤ K/(2/K) := div_le_div₀ hK.le ha1y.2 h2K hp1y.1
    have h2 : K/(2/K) = K^2/2 := by field_simp
    linarith
  have hex0 : 0 ≤ ex := (by positivity : (0:ℝ) ≤ (2*K^2)⁻¹).trans hexlo
  -- Lipschitz bound of e
  have hΔe : |ex - ey| ≤ (K/2)*(G + K^2/2*(2*G))*d := by
    have hq := quotient_pair (Sx := ex) (Sy := ey) (Ex := p1x) (Ey := p1y) (Ax := a1x) (Ay := a1y)
      (Bx := 0) (By := 0) (Px := 0) (Py := 0) h2K hp1x.1 (by rw [mul_comm]; simpa using hI1x)
      (by rw [mul_comm]; simpa using hI1y)
    simp only [abs_zero, sub_self, mul_zero, add_zero, inv_div] at hq
    have h1 : |ey| * |p1x - p1y| ≤ K^2/2*(2*G*d) :=
      mul_le_mul (by rw [abs_of_nonneg hey0]; exact heyhi) hΔp1 (abs_nonneg _) (by positivity)
    calc |ex - ey| ≤ K/2*(|a1x - a1y| + |ey| * |p1x - p1y|) := hq
      _ ≤ K/2*(G*d + K^2/2*(2*G*d)) := by gcongr
      _ = _ := by ring
  -- sup bound of b = g_c″∘Ψ at x
  have hbx : |bx| ≤ K^2*(G + K^2*G)/4 := by
    have hsq : 4/K^2 ≤ p1x^2 := by
      have := pow_le_pow_left₀ h2K.le hp1x.1 2
      rwa [div_pow, show (2:ℝ)^2 = 4 by norm_num] at this
    have heq : bx*p1x^2 = a2x - ex*p2x := by linarith
    have hr : |bx| *p1x^2 ≤ G + K^2*G := by
      have h1 : |bx| *p1x^2 = |a2x - ex*p2x| := by
        rw [← heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ p1x^2)]
      rw [h1]
      calc |a2x - ex*p2x| ≤ |a2x| + |ex*p2x| := abs_sub _ _
        _ = |a2x| + ex*|p2x| := by rw [abs_mul, abs_of_nonneg hex0]
        _ ≤ G + K^2/2*(2*G) := by gcongr
        _ = G + K^2*G := by ring
    have h4 : |bx| *(4/K^2) ≤ G + K^2*G :=
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans hr
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h4
    rw [le_div_iff₀ (by norm_num)]
    linarith
  -- increments of p₁²
  have hΔP : |p1x^2 - p1y^2| ≤ 8*K*G*d := by
    have hf : p1x^2 - p1y^2 = (p1x + p1y)*(p1x - p1y) := by ring
    rw [hf, abs_mul, abs_of_pos (by linarith)]
    calc (p1x + p1y)*|p1x - p1y| ≤ (4*K)*(2*G*d) :=
          mul_le_mul (by linarith [hp1x.2, hp1y.2]) hΔp1 (abs_nonneg _) (by positivity)
      _ = 8*K*G*d := by ring
  have hPy : |p1y^2| ≤ 4*K^2 := by
    rw [abs_of_nonneg (by positivity)]
    have := pow_le_pow_left₀ hp1y0.le hp1y.2 2
    nlinarith
  -- the quotient increment
  have hq := quotient_pair (by positivity : (0:ℝ) < (2*K^2)⁻¹) hexlo hI2x hI2y
  rw [inv_inv] at hq
  have hcl : 0 ≤ cl := by rw [hcl_def]; positivity
  have hcB : 0 ≤ cB := by rw [hcB_def]; positivity
  have hsum : |a2x - a2y| + |bx| * |p1x^2 - p1y^2| + |p1y^2| * |bx - by'| + |p2y| * |ex - ey| ≤
      (hA + cB*hB + cl)*t := by
    have h1 : |bx| * |p1x^2 - p1y^2| ≤ K^2*(G + K^2*G)/4*(8*K*G*d) :=
      mul_le_mul hbx hΔP (abs_nonneg _) (by positivity)
    have h2 : |p1y^2| * |bx - by'| ≤ 4*K^2*(hB*(1+2*K)*t) :=
      mul_le_mul hPy hΔb (abs_nonneg _) (by positivity)
    have h3 : |p2y| * |ex - ey| ≤ 2*G*((K/2)*(G + K^2/2*(2*G))*d) :=
      mul_le_mul hp2y hΔe (abs_nonneg _) (by positivity)
    have hcld : cl*d ≤ cl*t := mul_le_mul_of_nonneg_left hdt hcl
    have he : K^2*(G + K^2*G)/4*(8*K*G*d) + 2*G*((K/2)*(G + K^2/2*(2*G))*d) = cl*d := by
      rw [hcl_def]; ring
    have he2 : 4*K^2*(hB*(1+2*K)*t) = cB*hB*t := by rw [hcB_def]; ring
    have hcBt : cB*hB*t = (cB*hB)*t := by ring
    have hk : (hA + cB*hB + cl)*t = hA*t + cB*hB*t + cl*t := by ring
    linarith
  have hfin : (hA + cB*hB + cl) ≤ (1 + cl + cB)*(1 + hA + hB) := by
    have h1 : (1+cl+cB)*(1+hA+hB) - (hA + cB*hB + cl) = 1 + hB + cl*hA + cl*hB + cB + cB*hA := by ring
    have h2 : 0 ≤ 1 + hB + cl*hA + cl*hB + cB + cB*hA := by positivity
    linarith
  calc |p2x - p2y| ≤ 2*K^2*(|a2x - a2y| + |bx| * |p1x^2 - p1y^2| + |p1y^2| * |bx - by'| +
        |p2y| * |ex - ey|) := hq
    _ ≤ 2*K^2*((hA + cB*hB + cl)*t) := by gcongr
    _ ≤ 2*K^2*((1 + cl + cB)*(1 + hA + hB)*t) := by gcongr
    _ = 2*K^2*(1 + cl + cB) * (1 + hA + hB) * t := by ring

end CriticalCollapse.Gc217
