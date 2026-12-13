module

public import CriticalCollapse.Proofs.BnChainC.LapsePolygon
public import CriticalCollapse.Proofs.BnChainC.Steps13
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 GGGou2

/-- Graph nodes BNC-08#step-4 and BN-05f:
canonical rows cover every ordered word through order three, with the
same bound and the frozen within-domain derivatives. -/
theorem bn05f_words_of_canonical {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 3 f D)
    (hrows : ∀ i j : ℕ, i+j ≤ 3 → ∀ p ∈ D,
      |((partialU D)^[i] ((partialV D)^[j] f)) p| ≤ C) :
    ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D, |wordPartial D w f p| ≤ C := by
  intro w hw p hp
  rw [wordPartial_eq_canonical hD hcl w hf hw hp]
  exact hrows _ _ (by rw [word_counts]; exact hw) p hp

/-- Graph node BNC-08#step-4: the missing
mixed third scalar row follows globally from the lower jets off the
centre neighbourhood and the complete near-centre third rows on it.
There is no mixed third-scalar assumption away from the centre. -/
theorem bnc08_scalar_uuv_on_polygon
    {Λ a δ m C A : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hR : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 2 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (r ε) p| ≤ C)
    (hP : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 2 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,false] (φ ε) p| ≤ A) :
    0 ≤ max A (3*C^2/(m*δ)) ∧ ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,false] (φ ε) p| ≤ max A (3*C^2/(m*δ)) := by
  refine ⟨hA.trans (le_max_left _ _),?_⟩
  intro ε hε p hp
  by_cases hn : p.2-p.1 ≤ δ
  · exact (hnear ε hε p hp hn).trans (le_max_left _ _)
  have hr : m*δ ≤ r ε p :=
    (mul_le_mul_of_nonneg_left (le_of_not_ge hn) hm.le).trans (hrad ε hε p hp)
  exact (bnc08_scalar_uuv_bound hC (mul_pos hm hδ) (hs ε hε) hp hr
    (hR ε hε [true] (by simp) p hp) (hR ε hε [false] (by simp) p hp)
    (hR ε hε [true,true] (by simp) p hp) (hR ε hε [true,false] (by simp) p hp)
    (hP ε hε [true] (by simp) p hp) (hP ε hε [false] (by simp) p hp)
    (hP ε hε [true,true] (by simp) p hp) (hP ε hε [true,false] (by simp) p hp)).trans
      (le_max_right _ _)

/-- Graph node BNC-08#step-4: the mixed
third logarithmic lapse row is polynomial in the already bounded
second scalar jets and the first squared-lapse derivative. -/
theorem bnc08_lapse_uuv_bound {Λ C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hpu : |partialU D φ p| ≤ C) (hpv : |partialV D φ p| ≤ C)
    (hpuu : |partialU D (partialU D φ) p| ≤ C)
    (hpuv : |partialU D (partialV D φ) p| ≤ C)
    (hΩu : |partialU D Ω p| ≤ C) :
    |wordPartial D [true,true,false] (fun q => Real.log (Ω q)) p| ≤ 2*C^2+|Λ|/2*C := by
  change |partialU D (partialU D (partialV D (fun q => Real.log (Ω q)))) p| ≤ _
  rw [bnc08_lapse_uuv hs hp]
  calc
    _ ≤ |partialU D (partialU D φ) p| * |partialV D φ p|+
        |partialU D φ p| * |partialU D (partialV D φ) p|+|Λ|/2*|partialU D Ω p| := by
      grw [abs_add_le,abs_neg,abs_add_le]
      norm_num [abs_mul,abs_div]
    _ ≤ C*C+C*C+|Λ|/2*C := by gcongr
    _ = 2*C^2+|Λ|/2*C := by ring

end CriticalCollapse.BnChainC
