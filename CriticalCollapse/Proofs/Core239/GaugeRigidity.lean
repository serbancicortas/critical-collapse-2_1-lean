module

public import CriticalCollapse.Proofs.DoubleNull.Reparam

@[expose] public section
namespace CriticalCollapse.Core239
open Set DoubleNull

/-- Graph node CTX-VC, uniqueness bridge (653;
GT-32 lapse transformation): an increasing
coordinate change between centre-normalized charts has derivative one.
The lapse symbols denote Omega squared, as in the frozen carrier. -/
theorem ctxVc_gaugeDerivative_one {a b : ℝ} {f : ℝ → ℝ}
    {O₁ O₂ : ℝ × ℝ → ℝ}
    (hpos : ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t)
    (hO₁ : ∀ t ∈ Icc a b, O₁ (t, t) = 1)
    (hO₂ : ∀ t ∈ Icc a b, O₂ (f t, f t) = 1)
    (htrans : ∀ t ∈ Icc a b, O₂ (f t, f t) =
      O₁ (t, t) / (derivWithin f (Icc a b) t * derivWithin f (Icc a b) t)) :
    ∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 1 := by
  intro t ht
  have hp := hpos t ht
  have he := htrans t ht
  rw [hO₁ t ht, hO₂ t ht] at he
  have hs : derivWithin f (Icc a b) t * derivWithin f (Icc a b) t = 1 := by
    simpa only [one_mul] using (eq_div_iff (mul_ne_zero hp.ne' hp.ne')).mp he
  nlinarith

/-- Graph node CTX-VC, uniqueness bridge (653):
a diagonal increasing null reparametrization between normalized charts,
fixing the common vertex, is the identity on the whole closed interval.
Only within-domain regularity is required. -/
theorem ctxVc_centreGaugeRigidity {a b : ℝ} {f : ℝ → ℝ}
    {O₁ O₂ : ℝ × ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hvertex : f a = a)
    (hpos : ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t)
    (hO₁ : ∀ t ∈ Icc a b, O₁ (t, t) = 1)
    (hO₂ : ∀ t ∈ Icc a b, O₂ (f t, f t) = 1)
    (htrans : ∀ t ∈ Icc a b, O₂ (f t, f t) =
      O₁ (t, t) / (derivWithin f (Icc a b) t * derivWithin f (Icc a b) t)) :
    EqOn f id (Icc a b) := by
  have hd := ctxVc_gaugeDerivative_one hpos hO₁ hO₂ htrans
  apply eq_of_derivWithin_eq (hf.differentiableOn one_ne_zero) differentiableOn_id _ hvertex
  intro t ht
  rw [hd t (mem_Icc_of_Ico ht), derivWithin_id]
  exact uniqueDiffOn_Icc hab t (mem_Icc_of_Ico ht)

/-- Graph node CTX-VC, uniqueness bridge (653,
791): if two model-gauge images of normalized charts have equal
centre lapse, the inverse gauges and therefore the gauges agree.
The squared inverse derivatives are exactly the model centre lapse.
The comparison uses the common model interval and proves that its
outer endpoints coincide; equality of those endpoints is not assumed. -/
theorem ctxVc_inverseGauge_unique {b c₁ c₂ : ℝ} {h₁ h₂ g₁ g₂ : ℝ → ℝ}
    (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (H₁ : IsIncrDiffeoOn 3 h₁ g₁ (Icc 0 b) (Icc 0 c₁))
    (H₂ : IsIncrDiffeoOn 3 h₂ g₂ (Icc 0 b) (Icc 0 c₂))
    (h₁0 : h₁ 0 = 0) (h₂0 : h₂ 0 = 0)
    (h₁b : h₁ b = c₁) (h₂b : h₂ b = c₂)
    (hmetric : ∀ t ∈ Icc 0 (min c₁ c₂),
      derivWithin g₁ (Icc 0 c₁) t ^ 2 = derivWithin g₂ (Icc 0 c₂) t ^ 2) :
    c₁ = c₂ ∧ EqOn g₁ g₂ (Icc 0 c₁) ∧ EqOn h₁ h₂ (Icc 0 b) := by
  have hmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hsub₁ : Icc (0 : ℝ) (min c₁ c₂) ⊆ Icc 0 c₁ := Icc_subset_Icc_right (min_le_left _ _)
  have hsub₂ : Icc (0 : ℝ) (min c₁ c₂) ⊆ Icc 0 c₂ := Icc_subset_Icc_right (min_le_right _ _)
  have hg₁ := H₁.contDiffOn_inv.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hg₂ := H₂.contDiffOn_inv.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hzero₁ : g₁ 0 = 0 := by simpa only [h₁0] using H₁.leftInvOn (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
  have hzero₂ : g₂ 0 = 0 := by simpa only [h₂0] using H₂.leftInvOn (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
  have he : EqOn g₁ g₂ (Icc 0 (min c₁ c₂)) := by
    apply eq_of_derivWithin_eq (hg₁.mono hsub₁) (hg₂.mono hsub₂) _ (hzero₁.trans hzero₂.symm)
    intro t ht
    have htm := mem_Icc_of_Ico ht
    rw [derivWithin_subset hsub₁ (uniqueDiffOn_Icc hmin t htm) (hg₁ t (hsub₁ htm)),
      derivWithin_subset hsub₂ (uniqueDiffOn_Icc hmin t htm) (hg₂ t (hsub₂ htm))]
    have hp₁ := H₁.symm.derivWithin_pos (by norm_num) (hsub₁ htm)
    have hp₂ := H₂.symm.derivWithin_pos (by norm_num) (hsub₂ htm)
    have hm := hmetric t htm
    nlinarith
  have hend₁ : g₁ c₁ = b := by simpa only [h₁b] using H₁.leftInvOn (show b ∈ Icc (0 : ℝ) b from ⟨hb.le, le_rfl⟩)
  have hend₂ : g₂ c₂ = b := by simpa only [h₂b] using H₂.leftInvOn (show b ∈ Icc (0 : ℝ) b from ⟨hb.le, le_rfl⟩)
  have hc : c₁ = c₂ := by
    rcases le_total c₁ c₂ with hle | hle
    · have hh : g₁ c₁ = g₂ c₁ := he ⟨hc₁.le, by simp [min_eq_left hle]⟩
      have hright := H₂.rightInvOn (show c₁ ∈ Icc (0 : ℝ) c₂ from ⟨hc₁.le, hle⟩)
      rw [← hh, hend₁, h₂b] at hright
      exact hright.symm
    · have hh : g₁ c₂ = g₂ c₂ := he ⟨hc₂.le, by simp [min_eq_right hle]⟩
      have hright := H₁.rightInvOn (show c₂ ∈ Icc (0 : ℝ) c₁ from ⟨hc₂.le, hle⟩)
      rw [hh, hend₂, h₁b] at hright
      exact hright
  have he' : EqOn g₁ g₂ (Icc 0 c₁) := by simpa only [← hc, min_self] using he
  refine ⟨hc, he', ?_⟩
  intro t ht
  have hmem := H₁.mapsTo ht
  have hh := H₂.rightInvOn (show h₁ t ∈ Icc 0 c₂ by rwa [← hc])
  rw [← he' hmem, H₁.leftInvOn ht] at hh
  exact hh.symm

end CriticalCollapse.Core239
