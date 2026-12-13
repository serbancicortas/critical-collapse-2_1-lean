module

public import CriticalCollapse.Proofs.C3xH3_200.Calculus
public import CriticalCollapse.Proofs.C3xH3_200.Factors

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open scoped ENNReal

/-- Graph node C3X-H3: the first product rule in the Z algebra. -/
theorem norm_pd_mul {D : Set (ℝ × ℝ)} {α a b c d : ℝ} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D)
    (j : Bool) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (nf : zNorm α D f ≤ ENNReal.ofReal a) (ng : zNorm α D g ≤ ENNReal.ofReal b)
    (nfj : zNorm α D (pd D j f) ≤ ENNReal.ofReal c)
    (ngj : zNorm α D (pd D j g) ≤ ENNReal.ofReal d) :
    zNorm α D (pd D j (fun p => f p*g p)) ≤ ENNReal.ofReal (a*d+b*c) := by
  calc _ = zNorm α D (fun p => f p*pd D j g p+g p*pd D j f p) :=
      zNorm_congr (GC3.pd_mul hu hf hg j)
    _ ≤ _ := norm_add (by positivity) (by positivity)
      (zNorm_mul_bound ha nf ngj) (zNorm_mul_bound hb ng nfj)

/-- Graph node C3X-H3: the second product rule in the Z algebra. -/
theorem norm_pd_mul_two {D : Set (ℝ × ℝ)} {α a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D) (j : Bool)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (nf₀ : zNorm α D f ≤ ENNReal.ofReal a₀)
    (nf₁ : zNorm α D (pd D j f) ≤ ENNReal.ofReal a₁)
    (nf₂ : zNorm α D (pd D j (pd D j f)) ≤ ENNReal.ofReal a₂)
    (ng₀ : zNorm α D g ≤ ENNReal.ofReal b₀)
    (ng₁ : zNorm α D (pd D j g) ≤ ENNReal.ofReal b₁)
    (ng₂ : zNorm α D (pd D j (pd D j g)) ≤ ENNReal.ofReal b₂) :
    zNorm α D (pd D j (pd D j (fun p => f p*g p))) ≤
      ENNReal.ofReal (a₂*b₀+2*a₁*b₁+a₀*b₂) := by
  have h₁ := zNorm_mul_bound ha₂ nf₂ ng₀
  have h₂ := zNorm_mul_bound ha₁ nf₁ ng₁
  have h₃ := zNorm_mul_bound ha₀ nf₀ ng₂
  calc _ = zNorm α D (fun p => pd D j (pd D j f) p*g p +
      pd D j f p*pd D j g p + pd D j f p*pd D j g p + f p*pd D j (pd D j g) p) :=
      zNorm_congr (pd_mul_two hu hf hg j j)
    _ ≤ ENNReal.ofReal (((a₂*b₀+a₁*b₁)+a₁*b₁)+a₀*b₂) :=
      norm_add (by positivity) (by positivity)
        (norm_add (by positivity) (by positivity) (norm_add (by positivity) (by positivity) h₁ h₂) h₂) h₃
    _ = _ := by congr 1; ring

/-- Graph node C3X-H3: the third time-product rule in the Z algebra. -/
theorem norm_pd_mul_three {D : Set (ℝ × ℝ)} {α a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (nf₀ : zNorm α D f ≤ ENNReal.ofReal a₀)
    (nf₁ : zNorm α D (pd D false f) ≤ ENNReal.ofReal a₁)
    (nf₂ : zNorm α D (pd D false (pd D false f)) ≤ ENNReal.ofReal a₂)
    (nf₃ : zNorm α D (pd D false (pd D false (pd D false f))) ≤ ENNReal.ofReal a₃)
    (ng₀ : zNorm α D g ≤ ENNReal.ofReal b₀)
    (ng₁ : zNorm α D (pd D false g) ≤ ENNReal.ofReal b₁)
    (ng₂ : zNorm α D (pd D false (pd D false g)) ≤ ENNReal.ofReal b₂)
    (ng₃ : zNorm α D (pd D false (pd D false (pd D false g))) ≤ ENNReal.ofReal b₃) :
    zNorm α D (pd D false (pd D false (pd D false (fun p => f p*g p)))) ≤
      ENNReal.ofReal (a₃*b₀+3*(a₂*b₁)+3*(a₁*b₂)+a₀*b₃) := by
  have h₁ := zNorm_mul_bound ha₃ nf₃ ng₀
  have h₂ := zNorm_const_mul_bound (3:ℝ) (zNorm_mul_bound ha₂ nf₂ ng₁)
  have h₃ := zNorm_const_mul_bound (3:ℝ) (zNorm_mul_bound ha₁ nf₁ ng₂)
  have h₄ := zNorm_mul_bound ha₀ nf₀ ng₃
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3)] at h₂ h₃
  calc _ = zNorm α D (fun p => pd D false (pd D false (pd D false f)) p*g p +
      3*(pd D false (pd D false f) p*pd D false g p) +
      3*(pd D false f p*pd D false (pd D false g) p) +
      f p*pd D false (pd D false (pd D false g)) p) := zNorm_congr (pd_mul_three hu hf hg)
    _ ≤ _ := norm_add (by positivity) (by positivity)
      (norm_add (by positivity) (by positivity) (norm_add (by positivity) (by positivity) h₁ h₂) h₃) h₄

/-- Graph node C3X-H3: scalar multiplication commutes with a within derivative. -/
theorem pd_const_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) (c : ℝ) (j : Bool) :
    EqOn (pd D j (fun p => c*f p)) (fun p => c*pd D j f p) D := by
  intro p hp
  rw [GC3.pd_apply,((hf p hp).hasFDerivWithinAt.const_mul c).fderivWithin (hu p hp)]
  simp only [smul_apply,smul_eq_mul,GC3.pd_apply]

/-- Graph node C3X-H3: time derivative words commute with scalar multiplication. -/
theorem foldr_const_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (w : List Bool) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) (c : ℝ) :
    EqOn (w.foldr (fun b g => pd D b g) (fun p => c*f p))
      (fun p => c*w.foldr (fun b g => pd D b g) f p) D := by
  induction w with
  | nil => intro p _; rfl
  | cons b w ih =>
    have hf' : ContDiffOn ℝ (w.length+1 : ℕ) f D := by simpa using hf
    have htail : ContDiffOn ℝ 1 (w.foldr (fun b g => pd D b g) f) D :=
      foldr_regular hu w 1 (by simpa [Nat.add_comm] using hf')
    have hlin := ih (hf.of_le (by exact_mod_cast (show w.length ≤ (b::w).length by simp)))
    exact (GC3.pd_congr hlin b).trans
      (pd_const_mul hu (htail.differentiableOn one_ne_zero) c b)

/-- Graph node C3X-H3: derivative words distribute over sums in the Z norm. -/
theorem norm_word_add {D : Set (ℝ × ℝ)} {α a b : ℝ} (hu : UniqueDiffOn ℝ D)
    (w : List Bool) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ w.length f D) (hg : ContDiffOn ℝ w.length g D)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (nf : zNorm α D (w.foldr (fun b g => pd D b g) f) ≤ ENNReal.ofReal a)
    (ng : zNorm α D (w.foldr (fun b g => pd D b g) g) ≤ ENNReal.ofReal b) :
    zNorm α D (w.foldr (fun b g => pd D b g) (fun p => f p+g p)) ≤ ENNReal.ofReal (a+b) := by
  have h := flatWord_add hu w.reverse (by simpa using hf) (by simpa using hg)
  simp only [flatWord_eq_foldr_reverse,List.reverse_reverse] at h
  calc _ = zNorm α D (fun p => w.foldr (fun b g => pd D b g) f p+
      w.foldr (fun b g => pd D b g) g p) := zNorm_congr h
    _ ≤ _ := norm_add ha hb nf ng

/-- Graph node C3X-H3: scalar multiples of derivative words have the expected norm bound. -/
theorem norm_word_const_mul {D : Set (ℝ × ℝ)} {α a : ℝ} (hu : UniqueDiffOn ℝ D)
    (w : List Bool) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) (c : ℝ)
    (nf : zNorm α D (w.foldr (fun b g => pd D b g) f) ≤ ENNReal.ofReal a) :
    zNorm α D (w.foldr (fun b g => pd D b g) (fun p => c*f p)) ≤ ENNReal.ofReal (|c| * a) := by
  calc _ = zNorm α D (fun p => c*w.foldr (fun b g => pd D b g) f p) :=
      zNorm_congr (foldr_const_mul hu w hf c)
    _ ≤ _ := zNorm_const_mul_bound c nf

/-- Graph node C3X-H3: derivative words distribute over differences in the Z norm. -/
theorem norm_word_sub {D : Set (ℝ × ℝ)} {α a b : ℝ} (hu : UniqueDiffOn ℝ D)
    (w : List Bool) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ w.length f D) (hg : ContDiffOn ℝ w.length g D)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (nf : zNorm α D (w.foldr (fun b g => pd D b g) f) ≤ ENNReal.ofReal a)
    (ng : zNorm α D (w.foldr (fun b g => pd D b g) g) ≤ ENNReal.ofReal b) :
    zNorm α D (w.foldr (fun b g => pd D b g) (fun p => f p-g p)) ≤ ENNReal.ofReal (a+b) := by
  have hn := norm_word_const_mul hu w hg (-1) ng
  norm_num only [abs_neg,abs_one,one_mul] at hn
  have hh := norm_word_add hu w hf (contDiffOn_const.mul hg) ha hb nf hn
  simpa only [neg_one_mul,sub_eq_add_neg] using hh

end CriticalCollapse.C3xH3_200
