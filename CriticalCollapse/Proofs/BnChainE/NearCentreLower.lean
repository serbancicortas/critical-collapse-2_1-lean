module

public import CriticalCollapse.Proofs.GtCt14d.SourceBoundsWide
public import CriticalCollapse.Proofs.BnChainE.NearCentreData

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set GtCt14 Loc4 Loc4b CentreExt

/-- Graph node BND-NC, lower orders from the GT-CT-14 top norm
. Radial integration on the centre
triangle controls every order-zero/one jet from the centre traces
and the order-two bound. All derivatives remain within that triangle. -/
theorem bndNc_lower_orders {t₀ δ A B : ℝ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ))
    (hcentre : ∀ t, (0,t) ∈ deltaJ t₀ δ →
      |f (0,t)| ≤ B ∧ ∀ d, |pd (deltaJ t₀ δ) d f (0,t)| ≤ B)
    (htop : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ f) p| ≤ A) :
    ∀ p ∈ deltaJ t₀ δ,
      |f p| ≤ B+(B+A*(δ/2))*(δ/2) ∧
      (∀ d, |pd (deltaJ t₀ δ) d f p| ≤ B+A*(δ/2)) ∧
      ∀ d₁ d₂, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ f) p| ≤ A := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hfirst : ∀ p ∈ D, ∀ d, |pd D d f p| ≤ B+A*(δ/2) := by
    intro p hp d
    have hp0 : (0,p.2) ∈ D :=
      ⟨le_rfl,by linarith [hp.1,hp.2.1],by linarith [hp.1,hp.2.2.1],by linarith [hp.1,hp.2.2.2]⟩
    have hi := radial_difference_bound hδ (pd_contDiffOn hu hf d)
      (fun q hq => htop q hq true d) hp
    have hh : |pd D d f p| ≤ |pd D d f p-pd D d f (0,p.2)|+|pd D d f (0,p.2)| := by
      simpa only [sub_add_cancel] using abs_add_le (pd D d f p-pd D d f (0,p.2)) (pd D d f (0,p.2))
    exact hh.trans ((add_le_add hi ((hcentre p.2 hp0).2 d)).trans (by
      nlinarith [hp.2.1]))
  intro p hp
  have hp0 : (0,p.2) ∈ D :=
    ⟨le_rfl,by linarith [hp.1,hp.2.1],by linarith [hp.1,hp.2.2.1],by linarith [hp.1,hp.2.2.2]⟩
  have hi := radial_difference_bound hδ (hf.of_le (by norm_num))
    (fun q hq => hfirst q hq true) hp
  refine ⟨?_,hfirst p hp,htop p hp⟩
  have hh : |f p| ≤ |f p-f (0,p.2)|+|f (0,p.2)| := by
    simpa only [sub_add_cancel] using abs_add_le (f p-f (0,p.2)) (f (0,p.2))
  exact hh.trans ((add_le_add hi (hcentre p.2 hp0).1).trans (by
    have hK : 0 ≤ B+A*(δ/2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hp.2.1 hK]))

/-- Graph node BND-NC, second radius derivatives from the
third-order GT-CT-14 norm.
The radius difference has vanishing second centre jets, so one
radial integration recovers its full order-two bound. -/
theorem bndNc_radius_second {t₀ δ A : ℝ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ 3 f (deltaJ t₀ δ))
    (hcentre : ∀ t, (0,t) ∈ deltaJ t₀ δ → ∀ d₁ d₂,
      pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ f) (0,t)=0)
    (htop : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ f)) p| ≤ A) :
    ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ f) p| ≤ A*(δ/2) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  intro p hp d₁ d₂
  have hp0 : (0,p.2) ∈ D :=
    ⟨le_rfl,by linarith [hp.1,hp.2.1],by linarith [hp.1,hp.2.2.1],by linarith [hp.1,hp.2.2.2]⟩
  have hi := radial_difference_bound hδ (pd_contDiffOn hu (pd_contDiffOn hu hf d₂) d₁)
    (fun q hq => htop q hq true d₁ d₂) hp
  rw [hcentre p.2 hp0 d₁ d₂,sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hp.2.1 hA)

/-- Graph node BND-NC, translated corner-window coverage
. The part of the near-centre
strip next to its upper vertex lies in the precise left-strip
or corner-square carrier supplied by BNC09-06. -/
theorem bndNc_corner_window {c d δ η δStar u ξ : ℝ}
    (hδ : δ ≤ η) (hδStar : δ ≤ δStar)
    (hu : c-d ≤ u) (huc : u ≤ c) (hξ : u ≤ ξ) (hξδ : ξ ≤ u+δ) :
    (0 ≤ c-u ∧ c-u ≤ d ∧ -(c-u) ≤ ξ-c ∧ ξ-c ≤ 0 ∧
      0 ≤ (c-u)+(ξ-c) ∧ (c-u)+(ξ-c) ≤ δStar) ∨
    ((c-u) ∈ Icc 0 η ∧ (ξ-c) ∈ Icc 0 η) := by
  by_cases hy : ξ ≤ c
  · exact Or.inl ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · right
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end CriticalCollapse.BnChainE
