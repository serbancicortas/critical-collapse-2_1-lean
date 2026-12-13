module

public import CriticalCollapse.Proofs.P66ExtA.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node EXT-B3 (EXTE-CLOSE §4;, metric
polynomials): differentiate gamma' = gamma rho (phi')^2 twice within
the radial domain. Here p is phi', so p needs only C2 regularity. -/
theorem bondiGamma_secondThird_identities {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {γ p : ℝ → ℝ} (hγ : ContDiffOn ℝ 3 γ S) (hp : ContDiffOn ℝ 2 p S)
    (hFirst : ∀ ρ ∈ S, derivWithin γ S ρ = γ ρ * ρ * (p ρ)^2) :
    ∀ ρ ∈ S,
      iteratedDerivWithin 2 γ S ρ = γ ρ *
        (ρ^2*(p ρ)^4+(p ρ)^2+2*ρ*p ρ*derivWithin p S ρ) ∧
      iteratedDerivWithin 3 γ S ρ = γ ρ *
        (ρ^3*(p ρ)^6+3*ρ*(p ρ)^4+6*ρ^2*(p ρ)^3*derivWithin p S ρ+
          4*p ρ*derivWithin p S ρ+2*ρ*(derivWithin p S ρ)^2+
          2*ρ*p ρ*iteratedDerivWithin 2 p S ρ) := by
  have dγ (j : ℕ) (hj : j < 3) (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j γ S)
        (iteratedDerivWithin (j+1) γ S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ] using
      (hγ.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 3 by exact_mod_cast hj) hS ρ hρ).hasDerivWithinAt
  have dp (j : ℕ) (hj : j < 2) (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j p S)
        (iteratedDerivWithin (j+1) p S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ] using
      (hp.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 2 by exact_mod_cast hj) hS ρ hρ).hasDerivWithinAt
  have dγ₀ (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt γ (derivWithin γ S ρ) S ρ := by
    simpa only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one]
      using dγ 0 (by omega) ρ hρ
  have dp₀ (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt p (derivWithin p S ρ) S ρ := by
    simpa only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one]
      using dp 0 (by omega) ρ hρ
  have dp₁ (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt (derivWithin p S) (iteratedDerivWithin 2 p S ρ) S ρ := by
    simpa only [Nat.reduceAdd, iteratedDerivWithin_one] using dp 1 (by omega) ρ hρ
  have hSecond (ρ : ℝ) (hρ : ρ ∈ S) :
      iteratedDerivWithin 2 γ S ρ = γ ρ *
        (ρ^2*(p ρ)^4+(p ρ)^2+2*ρ*p ρ*derivWithin p S ρ) := by
    have hd := (((dγ₀ ρ hρ).mul (hasDerivWithinAt_id ρ S)).mul ((dp₀ ρ hρ).pow 2))
    have hi : HasDerivWithinAt (fun t => γ t*t*(p t)^2)
        (iteratedDerivWithin 2 γ S ρ) S ρ := by
      have h := dγ 1 (by omega) ρ hρ
      simp only [Nat.reduceAdd, iteratedDerivWithin_one] at h
      exact h.congr_of_mem (fun t ht => (hFirst t ht).symm) hρ
    have he := (hi.derivWithin (hS ρ hρ)).symm.trans (hd.derivWithin (hS ρ hρ))
    rw [hFirst ρ hρ] at he
    simp only [id_eq, Pi.mul_apply, Pi.pow_apply] at he
    exact he.trans (by ring)
  intro ρ hρ
  refine ⟨hSecond ρ hρ, ?_⟩
  have hd := (dγ₀ ρ hρ).mul
    (((((hasDerivWithinAt_id ρ S).pow 2).mul ((dp₀ ρ hρ).pow 4)).add
      ((dp₀ ρ hρ).pow 2)).add
      (((((hasDerivWithinAt_id ρ S).const_mul 2).mul (dp₀ ρ hρ)).mul (dp₁ ρ hρ))))
  have hi : HasDerivWithinAt
      (fun t => γ t*(t^2*(p t)^4+(p t)^2+2*t*p t*derivWithin p S t))
      (iteratedDerivWithin 3 γ S ρ) S ρ := by
    exact (dγ 2 (by omega) ρ hρ).congr_of_mem
      (fun t ht => (hSecond t ht).symm) hρ
  have he := (hi.derivWithin (hS ρ hρ)).symm.trans (hd.derivWithin (hS ρ hρ))
  rw [hFirst ρ hρ] at he
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply, Pi.add_apply] at he
  exact he.trans (by ring)

/-- Graph node EXT-B3 (EXTE-CLOSE §4): the two higher gammabar
identities obtained from gammabar' = |Lambda| rho gamma. All derivatives
are within the radial domain, including its boundary. -/
theorem bondiGammaBar_secondThird_identities {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {g γ : ℝ → ℝ} {L : ℝ}
    (hg : ContDiffOn ℝ 3 g S) (hγ : ContDiffOn ℝ 2 γ S)
    (hFirst : ∀ ρ ∈ S, derivWithin g S ρ = L*ρ*γ ρ) :
    ∀ ρ ∈ S,
      iteratedDerivWithin 2 g S ρ = L*(γ ρ+ρ*derivWithin γ S ρ) ∧
      iteratedDerivWithin 3 g S ρ =
        L*(2*derivWithin γ S ρ+ρ*iteratedDerivWithin 2 γ S ρ) := by
  have dg (j : ℕ) (hj : j < 3) (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j g S)
        (iteratedDerivWithin (j+1) g S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ] using
      (hg.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 3 by exact_mod_cast hj) hS ρ hρ).hasDerivWithinAt
  have dγ₀ (ρ : ℝ) (hρ : ρ ∈ S) :=
    (hγ.differentiableOn (by norm_num) ρ hρ).hasDerivWithinAt
  have dγ₁ (ρ : ℝ) (hρ : ρ ∈ S) :
      HasDerivWithinAt (derivWithin γ S) (iteratedDerivWithin 2 γ S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using
      (hγ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hS ρ hρ).hasDerivWithinAt
  have hSecond (ρ : ℝ) (hρ : ρ ∈ S) :
      iteratedDerivWithin 2 g S ρ = L*(γ ρ+ρ*derivWithin γ S ρ) := by
    have hd := (((hasDerivWithinAt_id ρ S).const_mul L).mul (dγ₀ ρ hρ))
    have hi : HasDerivWithinAt (fun t => L*t*γ t)
        (iteratedDerivWithin 2 g S ρ) S ρ := by
      have h := dg 1 (by omega) ρ hρ
      simp only [Nat.reduceAdd, iteratedDerivWithin_one] at h
      exact h.congr_of_mem (fun t ht => (hFirst t ht).symm) hρ
    have he := (hi.derivWithin (hS ρ hρ)).symm.trans (hd.derivWithin (hS ρ hρ))
    simp only [id_eq] at he
    exact he.trans (by ring)
  intro ρ hρ
  refine ⟨hSecond ρ hρ, ?_⟩
  have hd := ((dγ₀ ρ hρ).add ((hasDerivWithinAt_id ρ S).mul (dγ₁ ρ hρ))).const_mul L
  have hi : HasDerivWithinAt (fun t => L*(γ t+t*derivWithin γ S t))
      (iteratedDerivWithin 3 g S ρ) S ρ :=
    (dg 2 (by omega) ρ hρ).congr_of_mem (fun t ht => (hSecond t ht).symm) hρ
  have he := (hi.derivWithin (hS ρ hρ)).symm.trans (hd.derivWithin (hS ρ hρ))
  simp only [id_eq] at he
  exact he.trans (by ring)

/-- Graph node EXT-B3 (EXTE-CLOSE §4): all three gamma polynomial
bounds, with explicit constants uniform in the radial slice and epsilon.
The inputs are radius and the first three scalar radial size bounds. -/
theorem bondiGamma_polynomial_bounds {x C γ ρ p h k : ℝ}
    (hx : 0 < x) (hC : 0 ≤ C) (hγ : |γ| ≤ C/x^2) (hr : |ρ| ≤ C*x)
    (hp : |p| ≤ C/x) (hh : |h| ≤ C/x^2) (hk : |k| ≤ C/x^3) :
    |γ*ρ*p^2| ≤ C^4/x^3 ∧
    |γ*(ρ^2*p^4+p^2+2*ρ*p*h)| ≤ (C^7+C^3+2*C^4)/x^4 ∧
    |γ*(ρ^3*p^6+3*ρ*p^4+6*ρ^2*p^3*h+4*p*h+2*ρ*h^2+2*ρ*p*k)| ≤
      (C^10+3*C^6+6*C^7+4*C^3+4*C^4)/x^5 := by
  have b₁ : |γ*ρ*p^2| ≤ C^4/x^3 := by
    simp only [abs_mul, abs_pow]
    calc
      _ ≤ (C/x^2)*(C*x)*(C/x)^2 := by gcongr
      _ = _ := by field_simp
  have b₂ : |ρ^2*p^4+p^2+2*ρ*p*h| ≤ |ρ|^2*|p|^4+|p|^2+2*|ρ| *|p| *|h| := by
    have h₁ := abs_add_le (ρ^2*p^4+p^2) (2*ρ*p*h)
    have h₂ := abs_add_le (ρ^2*p^4) (p^2)
    simp only [abs_mul, abs_pow] at h₁ h₂
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h₁
    linarith
  have b₃ : |ρ^3*p^6+3*ρ*p^4+6*ρ^2*p^3*h+4*p*h+2*ρ*h^2+2*ρ*p*k| ≤
      |ρ|^3*|p|^6+3*|ρ| *|p|^4+6*|ρ|^2*|p|^3*|h|+
        4*|p| *|h|+2*|ρ| *|h|^2+2*|ρ| *|p| *|k| := by
    have h₁ := abs_add_le
      (ρ^3*p^6+3*ρ*p^4+6*ρ^2*p^3*h+4*p*h+2*ρ*h^2) (2*ρ*p*k)
    have h₂ := abs_add_le (ρ^3*p^6+3*ρ*p^4+6*ρ^2*p^3*h+4*p*h) (2*ρ*h^2)
    have h₃ := abs_add_le (ρ^3*p^6+3*ρ*p^4+6*ρ^2*p^3*h) (4*p*h)
    have h₄ := abs_add_le (ρ^3*p^6+3*ρ*p^4) (6*ρ^2*p^3*h)
    have h₅ := abs_add_le (ρ^3*p^6) (3*ρ*p^4)
    simp only [abs_mul, abs_pow] at h₁ h₂ h₃ h₄ h₅
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_pos (show (0 : ℝ) < 3 by norm_num),
      abs_of_pos (show (0 : ℝ) < 4 by norm_num),
      abs_of_pos (show (0 : ℝ) < 6 by norm_num)] at h₁ h₂ h₃ h₄ h₅
    linarith
  refine ⟨b₁, ?_, ?_⟩
  · rw [abs_mul]
    calc
      _ ≤ |γ| *(|ρ|^2*|p|^4+|p|^2+2*|ρ| *|p| *|h|) :=
        mul_le_mul_of_nonneg_left b₂ (abs_nonneg γ)
      _ ≤ (C/x^2)*((C*x)^2*(C/x)^4+(C/x)^2+2*(C*x)*(C/x)*(C/x^2)) := by gcongr
      _ = _ := by field_simp
  · rw [abs_mul]
    calc
      _ ≤ |γ| *(|ρ|^3*|p|^6+3*|ρ| *|p|^4+6*|ρ|^2*|p|^3*|h|+
          4*|p| *|h|+2*|ρ| *|h|^2+2*|ρ| *|p| *|k|) :=
        mul_le_mul_of_nonneg_left b₃ (abs_nonneg γ)
      _ ≤ (C/x^2)*((C*x)^3*(C/x)^6+3*(C*x)*(C/x)^4+
          6*(C*x)^2*(C/x)^3*(C/x^2)+4*(C/x)*(C/x^2)+
          2*(C*x)*(C/x^2)^2+2*(C*x)*(C/x)*(C/x^3)) := by gcongr
      _ = _ := by field_simp; ring

/-- Graph node EXT-B3 (EXTE-CLOSE §4): the three gammabar bounds
from its transport polynomials and the gamma bounds. L = |Lambda|. -/
theorem bondiGammaBar_polynomial_bounds {x C L ρ γ γ₁ γ₂ : ℝ}
    (hx : 0 < x) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : |ρ| ≤ C*x)
    (hγ : |γ| ≤ C/x^2) (hγ₁ : |γ₁| ≤ C^4/x^3)
    (hγ₂ : |γ₂| ≤ (C^7+C^3+2*C^4)/x^4) :
    |L*ρ*γ| ≤ L*C^2/x ∧
    |L*(γ+ρ*γ₁)| ≤ L*(C+C^5)/x^2 ∧
    |L*(2*γ₁+ρ*γ₂)| ≤ L*(2*C^4+C^8+C^4+2*C^5)/x^3 := by
  have b₁ : |L*ρ*γ| ≤ L*C^2/x := by
    simp only [abs_mul, abs_of_nonneg hL]
    calc
      _ ≤ L*(C*x)*(C/x^2) := by gcongr
      _ = _ := by field_simp
  refine ⟨b₁,?_,?_⟩
  · simp only [abs_mul, abs_of_nonneg hL]
    calc
      _ ≤ L*(|γ|+|ρ| *|γ₁|) := by
        gcongr
        simpa only [abs_mul] using abs_add_le γ (ρ*γ₁)
      _ ≤ L*((C/x^2)+(C*x)*(C^4/x^3)) := by gcongr
      _ = _ := by field_simp
  · simp only [abs_mul, abs_of_nonneg hL]
    calc
      _ ≤ L*(2*|γ₁|+|ρ| *|γ₂|) := by
        gcongr
        simpa only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
          abs_add_le (2*γ₁) (ρ*γ₂)
      _ ≤ L*(2*(C^4/x^3)+(C*x)*((C^7+C^3+2*C^4)/x^4)) := by gcongr
      _ = _ := by field_simp; ring

end CriticalCollapse.P66ExtA
