module

public import CriticalCollapse.Proofs.GtCore148.HigherRadius
public import CriticalCollapse.Proofs.B03265.CornerWave

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, Raychaudhuri step:
the two pure second radius jets are controlled by first scalar and
logarithmic-lapse jets, without differentiating the scalar equation. -/
theorem bnc0903_pureRadius_bounds {Λ W A R F : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {z : ℝ × ℝ} (hz : z ∈ D) (hW : 0 ≤ W) (_hA : 0 ≤ A) (hR : 0 ≤ R) (_hF : 0 ≤ F)
    (hwU : |partialU D (fun p => Real.log (Ω2 p)) z| ≤ W)
    (hwV : |partialV D (fun p => Real.log (Ω2 p)) z| ≤ W)
    (hrU : |partialU D r z| ≤ A) (hrV : |partialV D r z| ≤ A)
    (hr : |r z| ≤ R)
    (hfU : |partialU D φ z| ≤ F) (hfV : |partialV D φ z| ≤ F) :
    |partialU D (partialU D r) z| ≤ W*A+R*F^2 ∧
      |partialV D (partialV D r) z| ≤ W*A+R*F^2 := by
  have he := GtMisc.gt22_pureRadius_equations hX hz
  have halg (a b c d : ℝ) (ha : |a| ≤ W) (hb : |b| ≤ A)
      (hc : |c| ≤ R) (hd : |d| ≤ F) : |a*b-c*d^2| ≤ W*A+R*F^2 := by
    calc
      _ ≤ |a*b|+|c*d^2| := abs_sub (a*b) (c*d^2)
      _ = |a| *|b|+|c| *|d|^2 := by rw [abs_mul,abs_mul,abs_pow]
      _ ≤ _ := by gcongr
  exact ⟨by rw [he.1]; exact halg _ _ _ _ hwU hrU hr hfU,
    by rw [he.2]; exact halg _ _ _ _ hwV hrV hr hfV⟩

/-- Graph node BNC09-03, differentiated Raychaudhuri step: the pure third radius jets require only second scalar and
logarithmic-lapse jets. The actual identities are reused from GT-22. -/
theorem bnc0903_pureThirdRadius_bounds {Λ W2 W1 A H R F T : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) {z : ℝ × ℝ} (hz : z ∈ D)
    (hW2 : 0 ≤ W2) (hW1 : 0 ≤ W1) (hA : 0 ≤ A) (_hH : 0 ≤ H)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (_hT : 0 ≤ T)
    (hwUU : |partialU D (partialU D (fun p => Real.log (Ω2 p))) z| ≤ W2)
    (hwVV : |partialV D (partialV D (fun p => Real.log (Ω2 p))) z| ≤ W2)
    (hwU : |partialU D (fun p => Real.log (Ω2 p)) z| ≤ W1)
    (hwV : |partialV D (fun p => Real.log (Ω2 p)) z| ≤ W1)
    (hrU : |partialU D r z| ≤ A) (hrV : |partialV D r z| ≤ A)
    (hrUU : |partialU D (partialU D r) z| ≤ H)
    (hrVV : |partialV D (partialV D r) z| ≤ H) (hr : |r z| ≤ R)
    (hfU : |partialU D φ z| ≤ F) (hfV : |partialV D φ z| ≤ F)
    (hfUU : |partialU D (partialU D φ) z| ≤ T)
    (hfVV : |partialV D (partialV D φ) z| ≤ T) :
    |partialU D (partialU D (partialU D r)) z| ≤ W2*A+W1*H+A*F^2+2*R*F*T ∧
      |partialV D (partialV D (partialV D r)) z| ≤ W2*A+W1*H+A*F^2+2*R*F*T := by
  have he := GtCore148.gt22_radiusThird_pure_equations hX hz
  have halg (a b c d e f g h : ℝ) (ha : |a| ≤ W2) (hb : |b| ≤ A)
      (hc : |c| ≤ W1) (hd : |d| ≤ H) (he : |e| ≤ A) (hf : |f| ≤ F)
      (hg : |g| ≤ R) (hh : |h| ≤ T) :
      |a*b+c*d-e*f^2-2*g*f*h| ≤ W2*A+W1*H+A*F^2+2*R*F*T := by
    calc
      _ ≤ |a| *|b|+|c| *|d|+|e| *|f|^2+2*|g| *|f| *|h| := by
        have h1 := abs_sub (a*b+c*d-e*f^2) (2*g*f*h)
        have h2 := abs_sub (a*b+c*d) (e*f^2)
        have h3 := abs_add_le (a*b) (c*d)
        simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1 h2 h3
        linarith only [h1,h2,h3]
      _ ≤ _ := by gcongr
  exact ⟨by rw [he.1]; exact halg _ _ _ _ _ _ _ _ hwUU hrU hwU hrUU hrU hfU hr hfUU,
    by rw [he.2]; exact halg _ _ _ _ _ _ _ _ hwVV hrV hwV hrVV hrV hfV hr hfVV⟩

/-- Graph node BNC09-03, radius wave step:
the two mixed third radius jets depend only on the first radius and
logarithmic-lapse jets and the lapse value. -/
theorem bnc0903_mixedThirdRadius_bounds {Λ L O W R A : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) {z : ℝ × ℝ} (hz : z ∈ D)
    (hL : 0 ≤ L) (hO : 0 ≤ O) (hW : 0 ≤ W) (_hR : 0 ≤ R) (_hA : 0 ≤ A)
    (hΛ : |Λ| ≤ L) (hΩ : |Ω2 z| ≤ O) (hr : |r z| ≤ R)
    (hwU : |partialU D (fun p => Real.log (Ω2 p)) z| ≤ W)
    (hwV : |partialV D (fun p => Real.log (Ω2 p)) z| ≤ W)
    (hrU : |partialU D r z| ≤ A) (hrV : |partialV D r z| ≤ A) :
    |partialU D (partialU D (partialV D r)) z| ≤ L/2*O*(W*R+A) ∧
      |partialV D (partialU D (partialV D r)) z| ≤ L/2*O*(W*R+A) := by
  have he := GtCore148.gt22_radiusThird_mixed_equations hX hz
  have halg (a b : ℝ) (ha : |a| ≤ W) (hb : |b| ≤ A) :
      |Λ/2*Ω2 z*(a*r z+b)| ≤ L/2*O*(W*R+A) := by
    calc
      _ ≤ |Λ|/2*|Ω2 z| *(|a| *|r z|+|b|) := by
        rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [abs_mul] using abs_add_le (a*r z) b) (by positivity)
      _ ≤ _ := by gcongr
  exact ⟨by rw [he.1]; exact halg _ _ hwU hrU,
    by rw [he.2]; exact halg _ _ hwV hrV⟩

end CriticalCollapse.B03265
