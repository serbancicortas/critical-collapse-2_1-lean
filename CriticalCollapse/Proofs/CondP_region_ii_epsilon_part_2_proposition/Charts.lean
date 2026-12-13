module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.RrChainD.GChartSolution
public import CriticalCollapse.Proofs.RrChainD.Transport

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull GammaCe Gt36 RrChainC RrChainD Rrx294

set_option autoImplicit false

/-- The physical strip lies in the background chart and is approached from
the interior there, including at the incoming edge and at zero. -/
theorem regionIIEpsilonPart2_backgroundStrip {n : ℕ} (hn : 1 ≤ n)
    {uIn t v V₀ : ℝ} (hu : uIn < t) (htv : t < v) (hv : v < 0) (hV₀ : 0 ≤ V₀) :
    strip2 uIn t (b0Vchart n v) ⊆ b0P n uIn V₀ ∩ closure (interior (b0P n uIn V₀)) := by
  let B := strip2 uIn t (b0Vchart n v)
  have ht := htv.trans hv
  have hSub : B ⊆ b0P n uIn V₀ := by
    intro p hp
    have hp' : uIn ≤ p.1 ∧ p.1 ≤ t ∧ b0Vchart n v ≤ p.2 ∧ p.2 ≤ 0 := hp
    have hp₁ := hp'.2.1.trans_lt ht
    exact ⟨hp'.1, hp₁, ((b0Vchart_le_iff hn hp₁ hv).2
      (hp'.2.1.trans htv.le)).trans hp'.2.2.1, hp'.2.2.2.trans hV₀⟩
  intro p hp
  refine ⟨hSub hp, ?_⟩
  have hClosure := closure_mono (interior_mono hSub)
  exact hClosure ((strip2_closureInterior hu (b0Vchart_neg (n := n) hv)).symm ▸ hp)

/-- The entire full-cone background can be approached from its interior. -/
theorem regionIIEpsilonPart2_fullBackgroundClosure {n : ℕ} (hn : 1 ≤ n)
    {u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀) :
    b0P n u V₀ ⊆ closure (interior (b0P n u V₀)) := by
  let a := b0VGamma n
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, a p.1 + (V₀ - a p.1) * p.2)
  let Q := Ioo u 0 ×ˢ Ioo (0 : ℝ) 1
  have ha : Continuous a := (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos hn).le)).neg
  have hF : Continuous F :=
    continuous_fst.prodMk ((ha.comp continuous_fst).add
      ((continuous_const.sub (ha.comp continuous_fst)).mul continuous_snd))
  let G := {p : ℝ × ℝ | u < p.1 ∧ p.1 < 0 ∧ a p.1 < p.2 ∧ p.2 < V₀}
  have hopen : IsOpen G :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (ha.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hG : G ⊆ b0P n u V₀ := fun p hp => by
    change u < p.1 ∧ p.1 < 0 ∧ a p.1 < p.2 ∧ p.2 < V₀ at hp
    exact ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
  have himage : F '' Q ⊆ interior (b0P n u V₀) := by
    refine Subset.trans ?_ (interior_maximal hG hopen)
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p.1 ∈ Ioo u 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := hp
    have hd : 0 < V₀ - a p.1 := sub_pos.mpr ((b0Vchart_neg hp'.1.2).trans hV₀)
    exact ⟨hp'.1.1, hp'.1.2, lt_add_of_pos_right _ (mul_pos hd hp'.2.1),
      by dsimp [F]; nlinarith [mul_pos hd (sub_pos.mpr hp'.2.2)]⟩
  intro p hp
  have hp' : u ≤ p.1 ∧ p.1 < 0 ∧ a p.1 ≤ p.2 ∧ p.2 ≤ V₀ := hp
  have hd : 0 < V₀ - a p.1 := sub_pos.mpr ((b0Vchart_neg hp'.2.1).trans hV₀)
  let t := (p.2 - a p.1) / (V₀ - a p.1)
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hp'.2.2.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hp'.2.2.2 _)⟩
  have hpre : (p.1, t) ∈ closure Q := by
    simp only [Q, closure_prod_eq, closure_Ioo hu.ne, closure_Ioo zero_ne_one]
    exact ⟨⟨hp'.1, hp'.2.1.le⟩, ht⟩
  have heq : F (p.1, t) = p := by
    refine Prod.ext ?_ ?_
    · rfl
    change a p.1 + (V₀ - a p.1) * ((p.2 - a p.1) / (V₀ - a p.1)) = p.2
    rw [mul_comm (V₀ - a p.1), div_mul_cancel₀ _ hd.ne']
    ring
  exact closure_mono himage (image_closure_subset_closure_image hF ⟨_, hpre, heq⟩)

/-- Transfer the terminal lapse normalization and the exact Jacobian to the
owner's chart, with the canonical inverse on the closed interval. -/
theorem regionIIEpsilonPart2_renormalizedTerminal
    {n : ℕ} {uIn t ε Λ v V V₀ a : ℝ}
    {Ωb rb Ω : ℝ × ℝ → ℝ} {D : NonCollapsingInteriorData t ε Λ}
    (E : NonCollapsingExteriorData D v V V₀)
    (hV : V < 0) (hV₀ : 0 ≤ V₀)
    (hDom : E.domain = b0P n uIn V₀) (hΩb : E.OmegaSq = Ωb) (hrb : E.radius = rb)
    (hTrace : ∀ z ∈ Icc V 0, Ω (t, z) = E.OmegaEpsSq (t, z)) :
    let γ := fun z => bondiGamma (b0P n uIn V₀) Ωb rb (t, z)
    let χ := tildeV ε a |t| γ
    let W := χ V
    let inv := Function.invFunOn χ (Icc V 0)
    W < 0 ∧ IsIncrDiffeoOn 4 χ inv (Icc V 0) (Icc W 0) ∧
    (∀ z ∈ Icc V 0, HasDerivWithinAt χ ((2 * |t| ^ a / γ z) ^ (ε * (2 - ε))) (Icc V 0) z) ∧
    ∀ w ∈ Icc W 0,
      Ω (t, inv w) * Real.exp (-coneLogJacobian E a (inv w)) =
        |t| ^ (-ε * a * (2 - ε)) * Ωb (t, inv w) := by
  intro γ χ W inv
  have hGamma : γ = fun z => E.OmegaSq (t,z) / partialV E.domain E.radius (t,z) := by
    simp only [γ, bondiGamma, hDom, hΩb, hrb]
  have hχ : IsIncrDiffeoOn 4 χ inv (Icc V 0) (Icc W 0) := by
    simpa only [χ, inv, W, hGamma] using strip2G_actualChartC4 (a := a) E hV hV₀
  have hZero : χ 0 = 0 := by simp [χ, tildeV]
  have hW : W < 0 := by
    change χ V < 0
    rw [← hZero]
    exact hχ.strictMonoOn (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV
  refine ⟨hW, hχ, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Icc V V₀ := ⟨hz.1, hz.2.trans hV₀⟩
    simpa only [χ, hGamma] using
      ((renormalizedCoordinate (a := a) E hV.le hV₀ hz').2.2.2.2.mono
        (Icc_subset_Icc le_rfl hV₀))
  · intro w hw
    let z := inv w
    have hz : z ∈ Icc V 0 := hχ.mapsTo_inv hw
    have hz' : z ∈ Icc V V₀ := ⟨hz.1, hz.2.trans hV₀⟩
    have hBase : 0 < (2 * |t| ^ a /
        (E.OmegaSq (t,z) / partialV E.domain E.radius (t,z))) ^ (ε * (2 - ε)) :=
      Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
          (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone z hz')) (E.dRadius_pos z hz'))) _
    change Ω (t,z) * Real.exp (-coneLogJacobian E a z) =
      |t| ^ (-ε * a * (2 - ε)) * Ωb (t,z)
    rw [hTrace z hz, Real.exp_neg, coneLogJacobian, Real.exp_log hBase, ← div_eq_mul_inv]
    have hNorm := (renormalizedCoordinate (a := a) E hV.le hV₀ hz').2.2.1
    rw [hΩb] at hNorm
    rw [hΩb]
    exact hNorm.trans (by rw [show -a * ε * (2 - ε) = -ε * a * (2 - ε) by ring])

end CriticalCollapse.Cond
