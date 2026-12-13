module

public import CriticalCollapse.Proofs.C3xH3_200.NormCalculus

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open scoped ENNReal

/-- Graph node C3X-H3: the first three exponential jets, with only the third top jet entering linearly. -/
theorem exp_jet_norm {D : Set (ℝ × ℝ)} {α l B : ℝ} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (hl : 1 ≤ l) (hB : 0 ≤ B)
    (nE : zNorm α D (fun p => Real.exp (f p)) ≤ ENNReal.ofReal l)
    (nf₁ : zNorm α D (pd D false f) ≤ ENNReal.ofReal l)
    (nf₂ : zNorm α D (pd D false (pd D false f)) ≤ ENNReal.ofReal l)
    (nf₃ : zNorm α D (pd D false (pd D false (pd D false f))) ≤ ENNReal.ofReal B) :
    zNorm α D (pd D false (fun p => Real.exp (f p))) ≤ ENNReal.ofReal (l^2) ∧
    zNorm α D (pd D false (pd D false (fun p => Real.exp (f p)))) ≤ ENNReal.ofReal (2*l^3) ∧
    zNorm α D (pd D false (pd D false (pd D false (fun p => Real.exp (f p))))) ≤
      ENNReal.ofReal (4*l^4+l*B) := by
  let E := fun p => Real.exp (f p)
  have hl0 : 0 ≤ l := by linarith
  have hf₁ := GC3.pd_contDiffOn hu hf false
  have hE : ContDiffOn ℝ 3 E D := hf.exp
  have hform := pd_exp hu (hf.differentiableOn (by norm_num)) false
  have n₁ : zNorm α D (pd D false E) ≤ ENNReal.ofReal (l^2) := by
    calc _ = zNorm α D (fun p => E p*pd D false f p) := zNorm_congr hform
      _ ≤ _ := by simpa only [pow_two] using zNorm_mul_bound hl0 nE nf₁
  have n₂ : zNorm α D (pd D false (pd D false E)) ≤ ENNReal.ofReal (2*l^3) := by
    calc _ = zNorm α D (pd D false (fun p => E p*pd D false f p)) :=
        zNorm_congr (GC3.pd_congr hform false)
      _ ≤ ENNReal.ofReal (l*l+l*l^2) := norm_pd_mul hu
        (hE.differentiableOn (by norm_num)) (hf₁.differentiableOn (by norm_num)) false
        hl0 hl0 (sq_nonneg l) hl0 nE nf₁ n₁ nf₂
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg l)])
  have n₃ : zNorm α D (pd D false (pd D false (pd D false E))) ≤ ENNReal.ofReal (4*l^4+l*B) := by
    calc _ = zNorm α D (pd D false (pd D false (fun p => E p*pd D false f p))) :=
        zNorm_congr (GC3.pd_congr (GC3.pd_congr hform false) false)
      _ ≤ ENNReal.ofReal ((2*l^3)*l+2*(l^2)*l+l*B) := norm_pd_mul_two hu
        (hE.of_le (by norm_num)) hf₁ false hl0 (sq_nonneg l) (by positivity)
        hl0 hl0 hB nE n₁ n₂ nf₁ nf₂ nf₃
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := mul_nonneg (show 0 ≤ l-1 by linarith) (pow_nonneg hl0 3)
        nlinarith)
  exact ⟨n₁,n₂,n₃⟩

/-- Graph node C3X-H3: the radius-source third derivative, from the source's lower and top factors. -/
theorem radius_third_of_factors {D : Set (ℝ × ℝ)} {α Λ l B : ℝ}
    (hu : UniqueDiffOn ℝ D) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 D) (hw : ContDiffOn ℝ 3 X.2.1 D)
    (hl : 1 ≤ l) (hB : 0 ≤ B) (hΛ : |Λ| ≤ l)
    (nE : zNorm α D (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal l)
    (nr : ∀ w : List Bool, w.length ≤ 3 →
      zNorm α D (w.foldr (fun b g => pd D b g) X.1) ≤ ENNReal.ofReal l)
    (nw₁ : zNorm α D (pd D false X.2.1) ≤ ENNReal.ofReal l)
    (nw₂ : zNorm α D (pd D false (pd D false X.2.1)) ≤ ENNReal.ofReal l)
    (nw₃ : zNorm α D (pd D false (pd D false (pd D false X.2.1))) ≤ ENNReal.ofReal B) :
    zNorm α D (pd D false (pd D false (pd D false (SmallSet2.Unique.radiusSource Λ X)))) ≤
      ENNReal.ofReal (30*l^5*(l+B)) := by
  let E := fun p => Real.exp (X.2.1 p)
  have hl0 : 0 ≤ l := by linarith
  obtain ⟨n₁,n₂,n₃⟩ := exp_jet_norm hu hw hl hB nE nw₁ nw₂ nw₃
  have nn := norm_pd_mul_three hu hw.exp hr hl0 (sq_nonneg l) (by positivity) (by positivity)
    hl0 hl0 hl0 hl0 nE n₁ n₂ n₃ (nr [] (by simp)) (nr [false] (by simp))
    (nr [false,false] (by simp)) (nr [false,false,false] (by simp))
  have hb := norm_word_const_mul hu [false,false,false] (hw.exp.mul hr) (2*|Λ|) nn
  have he : SmallSet2.Unique.radiusSource Λ X = (fun p => (2*|Λ|)*(E p*X.1 p)) := by
    funext p; dsimp [SmallSet2.Unique.radiusSource,E]; ring
  rw [he]
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have hp (n : ℕ) (hn : n ≤ 5) : l^n ≤ l^5 := pow_le_pow_right₀ hl hn
  have hpoly : (4*l^4+l*B)*l+3*((2*l^3)*l)+3*((l^2)*l)+l*l ≤ 14*l^5+l^2*B := by
    nlinarith [hp 2 (by omega),hp 3 (by omega),hp 4 (by omega)]
  calc _ ≤ 2*l*(14*l^5+l^2*B) := mul_le_mul (by linarith) hpoly (by positivity) (by positivity)
    _ ≤ 30*l^5*(l+B) := by
      nlinarith [mul_le_mul_of_nonneg_right (hp 3 (by omega)) hB,
        mul_nonneg (pow_nonneg hl0 5) hB]

end CriticalCollapse.C3xH3_200
