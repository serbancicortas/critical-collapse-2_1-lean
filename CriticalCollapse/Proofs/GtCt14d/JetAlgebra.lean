module

public import CriticalCollapse.Proofs.GtCt14d.Calculus

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.356–362): extracting one partial from a jet distance. -/
theorem JetDist.pd {D : Set (ℝ × ℝ)} {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε : ℝ}
    (h : JetDist (n + 1) D f g ε) (d : Bool) : JetDist n D (Loc4b.pd D d f) (Loc4b.pd D d g) ε := by
  cases d
  · exact h.2.2
  · exact h.2.1

/-- Graph node GT-CT-14 (proof L.356–362): lowering the order of a jet distance. -/
theorem JetDist.lower {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {ε : ℝ} :
    ∀ {n : ℕ}, JetDist (n + 1) D f g ε → JetDist n D f g ε
  | 0, h => h.1
  | _ + 1, h => ⟨h.1, h.2.1.lower, h.2.2.lower⟩

/-- Graph node GT-CT-14 (proof L.356–362): extracting a bounded partial. -/
theorem JetDist.pd_zero {D : Set (ℝ × ℝ)} {n : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (h : JetDist (n + 1) D f (fun _ => 0) B) (d : Bool) :
    JetDist n D (Loc4b.pd D d f) (fun _ => 0) B := by
  have hz : EqOn (Loc4b.pd D d (fun _ => (0 : ℝ))) (fun _ => 0) D := by
    cases d <;> intro p hp <;> simp [Loc4b.pd, partialU, partialV]
  exact (h.pd d).congr (fun _ _ => rfl) hz

/-- Graph node GT-CT-14 (proof L.356–362): elementary product comparison. -/
theorem abs_mul_sub_mul_bound {a b c d A B ε η : ℝ} (hA : |a| ≤ A) (hB : |d| ≤ B)
    (hε : |a - c| ≤ ε) (hη : |b - d| ≤ η) : |a * b - c * d| ≤ A * η + B * ε := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  calc _ = |a * (b - d) + (a - c) * d| := by congr 1; ring
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ ≤ A * η + ε * B := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hA hη (abs_nonneg _) hA0)
        (mul_le_mul hε hB (abs_nonneg _) ((abs_nonneg _).trans hε))
    _ = _ := by ring

/-- Graph node GT-CT-14 (proof L.356–362): addition is bounded on classical jets. -/
theorem jetDist_add {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) :
    ∀ {n : ℕ} {f₁ f₂ g₁ g₂ : ℝ × ℝ → ℝ} {ε η : ℝ},
      ContDiffOn ℝ n f₁ D → ContDiffOn ℝ n f₂ D →
      ContDiffOn ℝ n g₁ D → ContDiffOn ℝ n g₂ D →
      JetDist n D f₁ f₂ ε → JetDist n D g₁ g₂ η →
      JetDist n D (fun q => f₁ q + g₁ q) (fun q => f₂ q + g₂ q) (ε + η)
  | 0, f₁, f₂, g₁, g₂, ε, η, _, _, _, _, hf, hg => by
      intro p hp
      calc _ = |(f₁ p - f₂ p) + (g₁ p - g₂ p)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hf p hp) (hg p hp))
  | n + 1, f₁, f₂, g₁, g₂, ε, η, cf₁, cf₂, cg₁, cg₂, hf, hg => by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        calc _ = |(f₁ p - f₂ p) + (g₁ p - g₂ p)| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hf.zero p hp) (hg.zero p hp))
      all_goals
        first
        | exact (jetDist_add hu (pd_contDiffOn hu cf₁ true) (pd_contDiffOn hu cf₂ true)
            (pd_contDiffOn hu cg₁ true) (pd_contDiffOn hu cg₂ true) (hf.pd true) (hg.pd true)).congr
            (fun p hp => (pd_add hu (cf₁.differentiableOn (by simp))
              (cg₁.differentiableOn (by simp)) true hp).symm)
            (fun p hp => (pd_add hu (cf₂.differentiableOn (by simp))
              (cg₂.differentiableOn (by simp)) true hp).symm)
        | exact (jetDist_add hu (pd_contDiffOn hu cf₁ false) (pd_contDiffOn hu cf₂ false)
            (pd_contDiffOn hu cg₁ false) (pd_contDiffOn hu cg₂ false) (hf.pd false) (hg.pd false)).congr
            (fun p hp => (pd_add hu (cf₁.differentiableOn (by simp))
              (cg₁.differentiableOn (by simp)) false hp).symm)
            (fun p hp => (pd_add hu (cf₂.differentiableOn (by simp))
              (cg₂.differentiableOn (by simp)) false hp).symm)

/-- Graph node GT-CT-14 (proof L.356–362): multiplication is locally Lipschitz on
classical jets; the bound uses all ordered derivatives up to the given order. -/
theorem jetDist_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) :
    ∀ {n : ℕ} {f₁ f₂ g₁ g₂ : ℝ × ℝ → ℝ} {A B ε η : ℝ},
      0 ≤ ε → 0 ≤ η → ContDiffOn ℝ n f₁ D → ContDiffOn ℝ n f₂ D →
      ContDiffOn ℝ n g₁ D → ContDiffOn ℝ n g₂ D →
      JetDist n D f₁ (fun _ => 0) A → JetDist n D g₂ (fun _ => 0) B →
      JetDist n D f₁ f₂ ε → JetDist n D g₁ g₂ η →
      JetDist n D (fun q => f₁ q * g₁ q) (fun q => f₂ q * g₂ q)
        (2 ^ n * (A * η + B * ε))
  | 0, f₁, f₂, g₁, g₂, A, B, ε, η, _, _, _, _, _, _, bf, bg, hf, hg => by
      intro p hp
      simpa using abs_mul_sub_mul_bound (by simpa using bf p hp) (by simpa using bg p hp)
        (hf p hp) (hg p hp)
  | n + 1, f₁, f₂, g₁, g₂, A, B, ε, η, hε, hη, cf₁, cf₂, cg₁, cg₂, bf, bg, hf, hg => by
      have value : ∀ p ∈ D, |f₁ p * g₁ p - f₂ p * g₂ p| ≤
          2 ^ (n + 1) * (A * η + B * ε) := by
        intro p hp
        have bA : |f₁ p| ≤ A := by simpa using bf.zero p hp
        have bB : |g₂ p| ≤ B := by simpa using bg.zero p hp
        have hh := abs_mul_sub_mul_bound bA bB (hf.zero p hp) (hg.zero p hp)
        have hn : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
        have hz : 0 ≤ A * η + B * ε := by
          have hA := (abs_nonneg _).trans bA
          have hB := (abs_nonneg _).trans bB
          positivity
        exact hh.trans (by nlinarith)
      have deriv : ∀ d : Bool, JetDist n D (Loc4b.pd D d (fun q => f₁ q * g₁ q))
          (Loc4b.pd D d (fun q => f₂ q * g₂ q)) (2 ^ (n + 1) * (A * η + B * ε)) := by
        intro d
        have cdf₁ := pd_contDiffOn hu cf₁ d
        have cdf₂ := pd_contDiffOn hu cf₂ d
        have cdg₁ := pd_contDiffOn hu cg₁ d
        have cdg₂ := pd_contDiffOn hu cg₂ d
        have h1 := jetDist_mul hu hε hη cdf₁ cdf₂ (cg₁.of_le (by simp)) (cg₂.of_le (by simp))
          (bf.pd_zero d) bg.lower (hf.pd d) hg.lower
        have h2 := jetDist_mul hu hε hη (cf₁.of_le (by simp)) (cf₂.of_le (by simp)) cdg₁ cdg₂
          bf.lower (bg.pd_zero d) hf.lower (hg.pd d)
        have hh := jetDist_add hu (cdf₁.mul (cg₁.of_le (by simp)))
          (cdf₂.mul (cg₂.of_le (by simp))) ((cf₁.of_le (by simp)).mul cdg₁)
          ((cf₂.of_le (by simp)).mul cdg₂) h1 h2
        have hh' := hh.congr
          (fun p hp => (pd_mul hu (cf₁.differentiableOn (by simp))
            (cg₁.differentiableOn (by simp)) d hp).symm)
          (fun p hp => (pd_mul hu (cf₂.differentiableOn (by simp))
            (cg₂.differentiableOn (by simp)) d hp).symm)
        convert hh' using 1; ring
      exact ⟨value, deriv true, deriv false⟩

end CriticalCollapse.GtCt14
