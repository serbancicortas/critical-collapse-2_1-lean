module

public import CriticalCollapse.Proofs.BnChainC.LeftStripBounds
public import CriticalCollapse.Proofs.BnChainC.SecondTransport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt GGGou2

/-- Graph node BNC09-THM, corner jet transfer:
actual solution equality on K transfers each available derivative
from K to the ambient backward domain, using the common closed
quadrant. No equality of higher derivatives is a premise. -/
theorem bnc09Thm_corner_words {D : Set (ℝ × ℝ)} {c η : ℝ} {n : ℕ}
    {f g : ℝ × ℝ → ℝ} (hη : 0 < η)
    (hQD : bnc09Quadrant c η ⊆ D)
    (hD : UniqueDiffOn ℝ D)
    (hK : UniqueDiffOn ℝ (bnc04Domain (c-η) c (c+η)))
    (hf : ContDiffOn ℝ n f D)
    (hg : ContDiffOn ℝ n g (bnc04Domain (c-η) c (c+η)))
    (he : EqOn f g (bnc04Domain (c-η) c (c+η)))
    (w : List Bool) (hw : w.length ≤ n) :
    EqOn (wordPartial D w f) (wordPartial (bnc04Domain (c-η) c (c+η)) w g)
      (bnc09Quadrant c η) := by
  have hQ : UniqueDiffOn ℝ (bnc09Quadrant c η) := uniqueDiffOn_bnc09Quadrant hη
  have hQK : bnc09Quadrant c η ⊆ bnc04Domain (c-η) c (c+η) := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2⟩
  intro p hp
  have cf : ContDiffOn ℝ w.length f D := hf.of_le (by exact_mod_cast hw)
  have cg : ContDiffOn ℝ w.length g (bnc04Domain (c-η) c (c+η)) :=
    hg.of_le (by exact_mod_cast hw)
  have ef := GtCore148.gt22_words_subset hQD hQ hD w cf hp
  have eg := GtCore148.gt22_words_subset hQK hQ hK w cg hp
  have eq : EqOn f g (bnc09Quadrant c η) := he.mono hQK
  exact ef.symm.trans ((bnc0901B_words_congr eq w hp).trans eg)

/-- Graph node BNC09-THM, lower scalar jet on the corner
: the second scalar jet omitted by a top-jet
bound is recovered by integrating its actual third derivative from
the identified left strip. A common admissible quadrant constant is
(delta+2) times the top-jet constant. -/
theorem bnc09Thm_corner_residual {Λ c δ C A : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hQD : bnc09Quadrant c δ ⊆ D)
    (hinit : ∀ u ∈ Icc (c-δ) c, |partialU D (partialU D φ) (u,c)| ≤ A)
    (htop : ∀ p ∈ bnc09Quadrant c δ,
      |partialU D (partialU D (partialV D φ)) p| ≤ C ∧
      |partialU D (partialU D (partialU D φ)) p| ≤ C) :
    ∀ p ∈ bnc09Quadrant c δ,
      |partialU D (partialU D φ) p|+
        |partialU D (partialU D (partialV D φ)) p|+
        |partialU D (partialU D (partialU D φ)) p| ≤ A+(δ+2)*C := by
  have reg := DoubleNull.contDiffOn_partialU (n := 1)
    (DoubleNull.contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1) hs.2.1
  intro p hp
  have hm : MapsTo (fun v : ℝ => (p.1,v)) (Icc c (c+δ)) D :=
    fun v hv => hQD ⟨hp.1,hv⟩
  have hd : ∀ v ∈ Icc c (c+δ), HasDerivWithinAt
      (fun v => partialU D (partialU D φ) (p.1,v))
      (partialU D (partialU D (partialV D φ)) (p.1,v)) (Icc c (c+δ)) v := by
    intro v hv
    have hpD := hm hv
    have he := GGGou2.wordPartial_eq_canonical hs.2.1 hcl
      [false,true,true] hs.2.2.2.2.1 (by simp) hpD
    have he' : partialV D (partialU D (partialU D φ)) (p.1,v)=
        partialU D (partialU D (partialV D φ)) (p.1,v) := by
      simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using he
    rw [← he']
    exact bnc08_vertical_derivative (reg.differentiableOn one_ne_zero _ hpD) hm
  have hb : ∀ v ∈ Icc c (c+δ),
      ‖partialU D (partialU D (partialV D φ)) (p.1,v)‖ ≤ C := by
    intro v hv
    simpa only [Real.norm_eq_abs] using (htop (p.1,v) ⟨hp.1,hv⟩).1
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc c (c+δ))
    (show c ∈ Icc c (c+δ) from ⟨le_rfl,by linarith⟩) hp.2
  simp only [Real.norm_eq_abs] at he
  have hdist : |p.2-c| ≤ δ := by rw [abs_of_nonneg (by linarith [hp.2.1])]; linarith [hp.2.2]
  have hlow : |partialU D (partialU D φ) p| ≤ A+C*δ := by
    calc
      _ ≤ |partialU D (partialU D φ) p-partialU D (partialU D φ) (p.1,c)|+
          |partialU D (partialU D φ) (p.1,c)| := by
            simpa using abs_add_le
              (partialU D (partialU D φ) p-partialU D (partialU D φ) (p.1,c))
              (partialU D (partialU D φ) (p.1,c))
      _ ≤ C*|p.2-c|+A := add_le_add he (hinit p.1 hp.1)
      _ ≤ A+C*δ := by nlinarith
  obtain ⟨ht1,ht2⟩ := htop p hp
  nlinarith

end CriticalCollapse.BnChainC
