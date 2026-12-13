module

public import CriticalCollapse.Proofs.Bnc238.RemExp

/-!
# BNC09-00#corrector, step 3: jets of the quadratic remainder sources

For `X₁, X₂` in the GT-CT-14 balls `𝔅(M)` (data `F₁, F₂`) with `‖X₁ − X₂‖ ≤ ε`, the source
remainders `H(X₁) − H(X₂) − H′_{X₂}(X₁ − X₂)` are `O(ε²)` in `C²` (radius) and `C¹` (lapse,
scalar), with a constant depending only on `M`; the radius and scalar remainders vanish on `Γ`.
"The remainder is a sum of products of two differences" (L.117).
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- The componentwise difference `X₁ − X₂` of two triples. -/
def tripleDiff (X₁ X₂ : Triple) : Triple :=
  (fun q => X₁.1 q - X₂.1 q, fun q => X₁.2.1 q - X₂.2.1 q, fun q => X₁.2.2 q - X₂.2.2 q)

/-- The constant of the quadratic remainder source bounds (depends only on `M`). -/
def remJetConstant (M : ℝ) : ℝ := 4000 * (M + 1) ^ 4

theorem remJetConstant_nonneg (M : ℝ) : 0 ≤ remJetConstant M := by
  unfold remJetConstant; positivity

section Setup

variable {Λ t₀ δ M ε : ℝ} {F₁ F₂ : ℝ → ℝ} {X₁ X₂ : Triple}

/-- The radius remainder: `H_r(X₁) − H_r(X₂) − H_r′_{X₂}(X₁ − X₂)` is `O(ε²)` in `C²` and
vanishes on `Γ`. -/
theorem remRadius_jets (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF₁ : ContDiffOn ℝ 2 F₁ (Icc t₀ (t₀ + δ))) (hF₂ : ContDiffOn ℝ 2 F₂ (Icc t₀ (t₀ + δ)))
    (hM₁ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₁ ^ 2) ≤ M) (hM₂ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₂ ^ 2) ≤ M)
    (hX₁ : X₁ ∈ gtCt14Ball Λ t₀ δ F₁ M) (hX₂ : X₂ ∈ gtCt14Ball Λ t₀ δ F₂ M) (hε : 0 ≤ ε)
    (h : TripleDist (deltaJ t₀ δ) X₁ X₂ ε) :
    JetDist 2 (deltaJ t₀ δ) (fun q => radiusSource Λ X₁ q - radiusSource Λ X₂ q -
        linRadiusSource Λ X₂ (tripleDiff X₁ X₂) q) (fun _ => 0) (remJetConstant M * ε ^ 2) ∧
      ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → radiusSource Λ X₁ (0, t) - radiusSource Λ X₂ (0, t) -
        linRadiusSource Λ X₂ (tripleDiff X₁ X₂) (0, t) = 0 := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, -, -, -⟩ := ball_small_parameters hδ hδM hM₁
  have hm : 0 ≤ M := by linarith
  have hLM : |Λ| ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F₁)]
  obtain ⟨br₁, bw₁, -, -⟩ := ball_jetBounds hδ hδM hF₁ hM₁ hX₁
  obtain ⟨br₂, bw₂, -, -⟩ := ball_jetBounds hδ hδM hF₂ hM₂ hX₂
  obtain ⟨⟨cr₁, cw₁, -⟩, -, -⟩ := id hX₁
  obtain ⟨⟨cr₂, cw₂, -⟩, -, -⟩ := id hX₂
  have cr₁2 : ContDiffOn ℝ 2 X₁.1 D := cr₁.of_le (by norm_num)
  have cr₂2 : ContDiffOn ℝ 2 X₂.1 D := cr₂.of_le (by norm_num)
  have hT := expTaylor_jets hu hm hε cw₁ cw₂ bw₁ bw₂ h.2.1
    (ball_lapse_small hδ hδM hM₁ hX₁) (ball_lapse_small hδ hδM hM₂ hX₂)
  have cT : ContDiffOn ℝ 2 (fun q => Real.exp (X₁.2.1 q) - Real.exp (X₂.2.1 q) -
      Real.exp (X₂.2.1 q) * (X₁.2.1 q - X₂.2.1 q)) D :=
    (cw₁.exp.sub cw₂.exp).sub (cw₂.exp.mul (cw₁.sub cw₂))
  have dω := jetDist_sub hu cw₁ cw₂ h.2.1
  have dr := jetDist_sub hu cr₁2 cr₂2 h.1.lower
  have be := jetBound_exp_two hu hm cw₂ bw₂ (ball_lapse_small hδ hδM hM₂ hX₂)
  have m1 := jetBound_mul hu (mul_nonneg (by unfold expTaylorConstant; positivity) (sq_nonneg ε))
    hm cT cr₁2 hT br₁
  have m2 := jetBound_mul hu (by positivity) hε cw₂.exp (cw₁.sub cw₂) be dω
  have m3 := jetBound_mul hu (by positivity) hε (cw₂.exp.mul (cw₁.sub cw₂)) (cr₁2.sub cr₂2) m2 dr
  have s := jb_add hu (cT.mul cr₁2) ((cw₂.exp.mul (cw₁.sub cw₂)).mul (cr₁2.sub cr₂2)) m1 m3
  have s2 := jb_cmul hu ((cT.mul cr₁2).add ((cw₂.exp.mul (cw₁.sub cw₂)).mul (cr₁2.sub cr₂2))) s
    (2 * |Λ|)
  have e : ∀ q, 2 * |Λ| * ((Real.exp (X₁.2.1 q) - Real.exp (X₂.2.1 q) -
        Real.exp (X₂.2.1 q) * (X₁.2.1 q - X₂.2.1 q)) * X₁.1 q +
        Real.exp (X₂.2.1 q) * (X₁.2.1 q - X₂.2.1 q) * (X₁.1 q - X₂.1 q)) =
      radiusSource Λ X₁ q - radiusSource Λ X₂ q - linRadiusSource Λ X₂ (tripleDiff X₁ X₂) q :=
    fun q => by simp only [radiusSource, linRadiusSource, tripleDiff]; ring
  refine ⟨(s2.congr (fun q _ => e q) (fun _ _ => rfl)).mono ?_, fun t ht => ?_⟩
  · rw [abs_mul, abs_two, abs_abs]
    unfold expTaylorConstant remJetConstant
    have hA : 2 * |Λ| ≤ 2 * (M + 1) := by linarith
    have hB : 0 ≤ 2 ^ 2 * (8 * (M + 1) ^ 2 * ε ^ 2) * M +
        2 ^ 2 * (2 ^ 2 * (4 * (M + 1) ^ 2) * ε) * ε := by positivity
    calc 2 * |Λ| * (2 ^ 2 * (8 * (M + 1) ^ 2 * ε ^ 2) * M +
          2 ^ 2 * (2 ^ 2 * (4 * (M + 1) ^ 2) * ε) * ε)
        ≤ 2 * (M + 1) * (2 ^ 2 * (8 * (M + 1) ^ 2 * ε ^ 2) * (M + 1) +
          2 ^ 2 * (2 ^ 2 * (4 * (M + 1) ^ 2) * ε) * ε) := by
          apply mul_le_mul hA _ hB (by linarith)
          gcongr; linarith
      _ = 2 * (32 * (M + 1) ^ 4 + 64 * (M + 1) ^ 3) * ε ^ 2 := by ring
      _ ≤ 2 * (32 * (M + 1) ^ 4 + 64 * (M + 1) ^ 4) * ε ^ 2 := by
          have : (M + 1) ^ 3 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr
      _ ≤ 4000 * (M + 1) ^ 4 * ε ^ 2 := by
          have : 0 ≤ (M + 1) ^ 4 * ε ^ 2 := by positivity
          nlinarith
  · obtain ⟨g1, -, -, -, g5, -⟩ := hX₁.2.1 t ht
    obtain ⟨-, -, -, -, g5', -⟩ := hX₂.2.1 t ht
    rw [← e, g1, g5, g5']
    ring

/-- The lapse remainder: `H_ω(X₁) − H_ω(X₂) − H_ω′_{X₂}(X₁ − X₂)` is `O(ε²)` in `C¹`. -/
theorem remLapse_jets (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF₁ : ContDiffOn ℝ 2 F₁ (Icc t₀ (t₀ + δ))) (hF₂ : ContDiffOn ℝ 2 F₂ (Icc t₀ (t₀ + δ)))
    (hM₁ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₁ ^ 2) ≤ M) (hM₂ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₂ ^ 2) ≤ M)
    (hX₁ : X₁ ∈ gtCt14Ball Λ t₀ δ F₁ M) (hX₂ : X₂ ∈ gtCt14Ball Λ t₀ δ F₂ M) (hε : 0 ≤ ε)
    (h : TripleDist (deltaJ t₀ δ) X₁ X₂ ε) :
    JetDist 1 (deltaJ t₀ δ) (fun q => lapseSource Λ t₀ δ X₁ q - lapseSource Λ t₀ δ X₂ q -
        linLapseSource Λ t₀ δ X₂ (tripleDiff X₁ X₂) q) (fun _ => 0) (remJetConstant M * ε ^ 2) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, -, -, -⟩ := ball_small_parameters hδ hδM hM₁
  have hm : 0 ≤ M := by linarith
  have hLM : |Λ| ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F₁)]
  obtain ⟨-, bw₁, -, -⟩ := ball_jetBounds hδ hδM hF₁ hM₁ hX₁
  obtain ⟨-, bw₂, -, -⟩ := ball_jetBounds hδ hδM hF₂ hM₂ hX₂
  obtain ⟨⟨-, cw₁, cφ₁⟩, -, -⟩ := id hX₁
  obtain ⟨⟨-, cw₂, cφ₂⟩, -, -⟩ := id hX₂
  have hT := expTaylor_jets hu hm hε cw₁ cw₂ bw₁ bw₂ h.2.1
    (ball_lapse_small hδ hδM hM₁ hX₁) (ball_lapse_small hδ hδM hM₂ hX₂)
  have cw₁1 : ContDiffOn ℝ 1 X₁.2.1 D := cw₁.of_le (by norm_num)
  have cw₂1 : ContDiffOn ℝ 1 X₂.2.1 D := cw₂.of_le (by norm_num)
  have cT : ContDiffOn ℝ 1 (fun q => Real.exp (X₁.2.1 q) - Real.exp (X₂.2.1 q) -
      Real.exp (X₂.2.1 q) * (X₁.2.1 q - X₂.2.1 q)) D :=
    (cw₁1.exp.sub cw₂1.exp).sub (cw₂1.exp.mul (cw₁1.sub cw₂1))
  have cp₁ := fun d => pd_contDiffOn hu (n := 1) cφ₁ d
  have cp₂ := fun d => pd_contDiffOn hu (n := 1) cφ₂ d
  have dφ := fun d => jetDist_sub hu (cp₁ d) (cp₂ d) (h.2.2.pd d)
  have sq := fun d => jetBound_mul hu hε hε ((cp₁ d).sub (cp₂ d)) ((cp₁ d).sub (cp₂ d)) (dφ d) (dφ d)
  have s := jb_sub hu (((cp₁ false).sub (cp₂ false)).mul ((cp₁ false).sub (cp₂ false)))
    (((cp₁ true).sub (cp₂ true)).mul ((cp₁ true).sub (cp₂ true))) (sq false) (sq true)
  have t := jb_cmul hu cT hT.lower (2 * |Λ|)
  have tot := jb_add hu ((((cp₁ false).sub (cp₂ false)).mul ((cp₁ false).sub (cp₂ false))).sub
    (((cp₁ true).sub (cp₂ true)).mul ((cp₁ true).sub (cp₂ true)))) (contDiffOn_const.mul cT) s t
  have dφ₁ : DifferentiableOn ℝ X₁.2.2 D := cφ₁.differentiableOn (by norm_num)
  have dφ₂ : DifferentiableOn ℝ X₂.2.2 D := cφ₂.differentiableOn (by norm_num)
  have e : EqOn (fun q => ((pd D false X₁.2.2 q - pd D false X₂.2.2 q) *
        (pd D false X₁.2.2 q - pd D false X₂.2.2 q) -
        (pd D true X₁.2.2 q - pd D true X₂.2.2 q) * (pd D true X₁.2.2 q - pd D true X₂.2.2 q)) +
        2 * |Λ| * (Real.exp (X₁.2.1 q) - Real.exp (X₂.2.1 q) -
          Real.exp (X₂.2.1 q) * (X₁.2.1 q - X₂.2.1 q)))
      (fun q => lapseSource Λ t₀ δ X₁ q - lapseSource Λ t₀ δ X₂ q -
        linLapseSource Λ t₀ δ X₂ (tripleDiff X₁ X₂) q) D := by
    intro q hq
    have a : partialU D (fun q => X₁.2.2 q - X₂.2.2 q) q =
        partialU D X₁.2.2 q - partialU D X₂.2.2 q := pd_sub hu true dφ₁ dφ₂ hq
    have b : partialV D (fun q => X₁.2.2 q - X₂.2.2 q) q =
        partialV D X₁.2.2 q - partialV D X₂.2.2 q := pd_sub hu false dφ₁ dφ₂ hq
    simp only [lapseSource, linLapseSource, tripleDiff]
    rw [a, b]
    simp only [pd, Bool.false_eq_true, ite_false, ite_true]
    ring
  refine (tot.congr e (fun _ _ => rfl)).mono ?_
  rw [abs_mul, abs_two, abs_abs]
  unfold expTaylorConstant remJetConstant
  have hA : 2 * |Λ| ≤ 2 * (M + 1) := by linarith
  have h3 : (M + 1) ^ 2 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 1 ≤ (M + 1) ^ 4 := one_le_pow₀ (by linarith)
  calc 2 ^ 1 * ε * ε + 2 ^ 1 * ε * ε + 2 * |Λ| * (8 * (M + 1) ^ 2 * ε ^ 2)
      ≤ 4 * ε ^ 2 + 2 * (M + 1) * (8 * (M + 1) ^ 2 * ε ^ 2) := by
        have := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 8 * (M + 1) ^ 2 * ε ^ 2)
        nlinarith
    _ = 4 * ε ^ 2 + 16 * (M + 1) ^ 3 * ε ^ 2 := by ring
    _ ≤ 4000 * (M + 1) ^ 4 * ε ^ 2 := by
        have h3' : (M + 1) ^ 3 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have := mul_le_mul_of_nonneg_right h3' (sq_nonneg ε)
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
        nlinarith

end Setup

end CriticalCollapse.Bnc238
