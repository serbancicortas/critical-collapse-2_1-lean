module

public import CriticalCollapse.Proofs.B0x287.H1Analysis
public import CriticalCollapse.Proofs.B0x287.H1Energy

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 Elem B0x287

/-- Graph node B0-HYP51#h1-threshold, source-data
form: the derivative asymptotic, the ansatz value, zero matching-curve error, and
the A1-II slice energy imply a uniform O(1) profile error on every cone of size at
most one and, after imposing the exact exponential threshold, the
comparison. A is the source estimate coefficient, fixed only by n and |Lambda|
before u_in. The constant returned here is independent of the initial cone.
The trace and derivative hypotheses below are classical within their source intervals. -/
theorem b0Hyp51H1_threshold (n : ℕ) (hn : 4 ≤ n) (Λ A : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ Cφ > 0, ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ 1 →
      ∀ (φ φu ψ ψV : ℝ → ℝ) (φa : ℝ),
        ContinuousOn φ (Ico uIn 0) →
        (∀ s ∈ Ioo uIn 0, HasDerivAt φ (φu s) s) →
        (∀ s ∈ Ioo uIn 0,
          |φu s - b0c n / (|s|)| ≤ A * |s| ^ (1 - b0alpha n)) →
        φ uIn = φa + ψ 0 →
        |φa - (-b0c n * Real.log |uIn| + 2 * b0c n * Real.log 2)| ≤
          A * |uIn| ^ (2 - b0alpha n) →
        ContinuousOn ψ (Icc (b0VC n Λ uIn) 0) →
        ContinuousOn ψV (Icc (b0VC n Λ uIn) 0) →
        (∀ V ∈ Ioo (b0VC n Λ uIn) 0, HasDerivAt ψ (ψV V) V) →
        ψ (b0VC n Λ uIn) = 0 →
        (∫ V in b0VC n Λ uIn..0, ψV V ^ 2) ≤
          |uIn| ^ (2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) →
        ∀ u ∈ Ico uIn 0,
          |φ u + b0c n * Real.log (-u)| ≤ Cφ ∧
          (|uIn| ≤ Real.exp (-2 * Cφ / b0c n) →
            b0c n / 2 * |Real.log (-u)| ≤ |φ u| ∧
            |φ u| ≤ 3 * b0c n / 2 * |Real.log (-u)|) := by
  let M := b0K n Λ ^ (1 / (2 * (n : ℝ)))
  let C0 := 2 * b0c n * |Real.log 2| + A + (1 + M) / 2
  let Cφ := C0 + A / (2 - b0alpha n)
  have hc := b0Par_c_pos n hn
  have hβ := (b0Par_two_sub_alpha n hn).2.1
  have hM : 0 ≤ M := Real.rpow_nonneg (b0K_pos n hΛ).le _
  have hC0 : 0 < C0 := by
    have hh := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le) (abs_nonneg (Real.log 2))
    dsimp only [C0]
    linarith
  have hCφ : 0 < Cφ := hC0.trans_le (le_add_of_nonneg_right (div_nonneg hA.le hβ.le))
  refine ⟨Cφ, hCφ, ?_⟩
  intro uIn huIn hu1 φ φu ψ ψV φa hφ hder hdu hdecomp hφa hψ hψV hψder hzero henergy
  have hδ : 0 ≤ 2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 ≤ (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have henergy1 : (∫ V in b0VC n Λ uIn..0, ψV V ^ 2) ≤ 1 :=
    henergy.trans (Real.rpow_le_one (abs_nonneg _) hu1 hδ)
  have hinit : |φ uIn + b0c n * Real.log (-uIn)| ≤ C0 :=
    h1_initialError hn hΛ huIn hu1 hA.le hdecomp hφa hψ hψV hψder hzero henergy1
  have hlog : ∀ u ∈ Ico uIn 0, |φ u + b0c n * Real.log (-u)| ≤ Cφ :=
    h1_logError hβ hA.le huIn hu1 hφ hder hdu hinit
  intro u hu
  refine ⟨hlog u hu, ?_⟩
  intro hsmall
  exact h1_threshold hc hCφ.le huIn hsmall hlog u hu

end CriticalCollapse.B0ChainA
