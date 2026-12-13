module

public import Mathlib
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set

/--, with the live BN-DEF cutoff
amendment: the seven old thresholds are retained, followed by every
additional regional, background-margin and strip-width threshold.
The list records those finitely many additional positive thresholds. -/
noncomputable def familyThreshold (ε₁ ε₂ ε₃ εStar εMG εF : ℝ)
    (extra : List ℝ) : ℝ :=
  extra.foldr min (min (1/2) (min ε₁ (min ε₂ (min ε₃ (min εStar (min εMG εF))))))

/-- (BN-DEF): the nonpositive
parameter family is the backward scalar trace composed with the
area-radius inverse for negative parameters, and the background datum
at zero. Values at positive parameters are unused here. -/
noncomputable def negativeFamily (trace inverse : ℝ → ℝ → ℝ)
    (background : ℝ → ℝ) (lam ρ : ℝ) : ℝ :=
  if lam < 0 then trace (-lam) (inverse (-lam) ρ) else background ρ

/-- Graph node BN-DEF, finite-minimum bookkeeping
(live BNASM cutoff amendment): the
minimum is positive and preserves every old and new strict cutoff. -/
theorem bnDef_threshold {ε₁ ε₂ ε₃ εStar εMG εF : ℝ} {extra : List ℝ}
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (h₃ : 0 < ε₃)
    (hStar : 0 < εStar) (hMG : 0 < εMG) (hF : 0 < εF)
    (hextra : ∀ a ∈ extra, 0 < a) :
    0 < familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ 1/2 ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ ε₁ ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ ε₂ ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ ε₃ ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ εStar ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ εMG ∧
      familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ εF ∧
      ∀ a ∈ extra, familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ a := by
  have hbase : 0 < min (1/2 : ℝ) (min ε₁ (min ε₂ (min ε₃ (min εStar (min εMG εF))))) :=
    lt_min (by norm_num) (lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min hStar (lt_min hMG hF)))))
  have hfold : ∀ (l : List ℝ), (∀ a ∈ l, 0 < a) →
      0 < l.foldr min (min (1/2 : ℝ) (min ε₁ (min ε₂ (min ε₃ (min εStar (min εMG εF)))))) ∧
      l.foldr min (min (1/2 : ℝ) (min ε₁ (min ε₂ (min ε₃ (min εStar (min εMG εF)))))) ≤
        min (1/2 : ℝ) (min ε₁ (min ε₂ (min ε₃ (min εStar (min εMG εF))))) ∧
      ∀ a ∈ l, l.foldr min (min (1/2 : ℝ) (min ε₁ (min ε₂ (min ε₃ (min εStar (min εMG εF)))))) ≤ a := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨hbase, le_rfl, by simp⟩
    | cons a l ih =>
      intro hl
      obtain ⟨hp, hb, ha⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      refine ⟨lt_min (hl a (by simp)) hp, (min_le_right _ _).trans hb, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ha b hb)
  obtain ⟨hp, hb, ha⟩ := hfold extra hextra
  change 0 < familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra at hp
  change familyThreshold ε₁ ε₂ ε₃ εStar εMG εF extra ≤ _ at hb
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha⟩ <;> exact hb.trans (by simp [min_le_iff])

/-- Graph node BN-DEF, the logarithmic cutoffs
: their positivity
follows from the stated smallness of the cone and U_F. In particular
no positivity of epsilon_1 is assumed for arbitrary negative u_in. -/
theorem bnDef_logarithmic_cutoffs {uIn UF : ℝ}
    (hu : uIn < 0) (hu1 : |uIn| < 1) (hF : 0 < UF) (hF1 : UF < 1) :
    0 < Elem.eps1 uIn ∧ 0 < 1 / Real.logb 2 (1 / UF) ∧
      ∀ ε > 0, ε < min (Elem.eps1 uIn) (1 / Real.logb 2 (1 / UF)) →
        uIn < Elem.uEps ε ∧ Elem.uEps ε < 0 ∧ |Elem.uEps ε| < UF := by
  have hu0 : 0 < |uIn| := abs_pos.mpr hu.ne
  have hlu : 0 < Real.logb 2 (1 / |uIn|) :=
    Real.logb_pos (by norm_num) ((lt_div_iff₀ hu0).mpr (by simpa using hu1))
  have hlF : 0 < Real.logb 2 (1 / UF) :=
    Real.logb_pos (by norm_num) ((lt_div_iff₀ hF).mpr (by simpa using hF1))
  refine ⟨one_div_pos.mpr hlu, one_div_pos.mpr hlF, ?_⟩
  intro ε hε he
  have hu' : -1 < uIn := by rw [abs_of_neg hu] at hu1; linarith
  obtain ⟨hleft, hneg⟩ := (Elem.bn01_between_iff hu hu' hε).mpr
    (he.trans_le (min_le_left _ _))
  have hFcut : ε < Elem.eps1 (-UF) := by
    simpa only [Elem.eps1, abs_neg, abs_of_pos hF] using
      he.trans_le (min_le_right _ _)
  have hsmall := ((Elem.bn01_between_iff (neg_neg_of_pos hF)
    (by linarith : -1 < -UF) hε).mpr hFcut).1
  exact ⟨hleft, hneg, by rw [abs_of_neg hneg]; linarith⟩

/-- Graph node BN-DEF, the literal parameter assignment
: the datum at zero is exactly the
background, and each negative member uses epsilon = -lambda. -/
theorem bnDef_members (trace inverse : ℝ → ℝ → ℝ) (background : ℝ → ℝ) :
    negativeFamily trace inverse background 0 = background ∧
      ∀ lam < 0, negativeFamily trace inverse background lam =
        fun ρ => trace (-lam) (inverse (-lam) ρ) := by
  constructor
  · funext ρ
    simp [negativeFamily]
  · intro lam hlam
    funext ρ
    simp [negativeFamily, hlam]

/-- Graph node BN-14, the closed-interval composition step
: classical C³ scalar data composed
with the C⁴ area-radius inverse remain classical C³ at both endpoints. -/
theorem bn14_composition {rIn : ℝ} {I : Set ℝ} {f inverse : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I)
    (hi : ContDiffOn ℝ 4 inverse (Icc 0 rIn))
    (hm : MapsTo inverse (Icc 0 rIn) I) :
    ContDiffOn ℝ 3 (fun ρ => f (inverse ρ)) (Icc 0 rIn) :=
  hf.comp (hi.of_le (by norm_num)) hm

/-- Graph node BN-14, nonpositive-family assembly
: the source-defined family has
classical C³ regularity for every nonpositive parameter, including
zero and both radial endpoints, once the actual trace, inverse and
background source regularities are supplied. -/
theorem bn14_negative_members {rIn εFam : ℝ}
    {trace inverse : ℝ → ℝ → ℝ} {background : ℝ → ℝ} {I : ℝ → Set ℝ}
    (hbackground : ContDiffOn ℝ 3 background (Icc 0 rIn))
    (htrace : ∀ ε ∈ Ioo 0 εFam, ContDiffOn ℝ 3 (trace ε) (I ε))
    (hinverse : ∀ ε ∈ Ioo 0 εFam, ContDiffOn ℝ 4 (inverse ε) (Icc 0 rIn))
    (hmap : ∀ ε ∈ Ioo 0 εFam, MapsTo (inverse ε) (Icc 0 rIn) (I ε)) :
    ∀ lam ∈ Ioc (-εFam) 0,
      ContDiffOn ℝ 3 (negativeFamily trace inverse background lam) (Icc 0 rIn) := by
  intro lam hlam
  by_cases hneg : lam < 0
  · have hε : -lam ∈ Ioo 0 εFam := ⟨by linarith,by linarith [hlam.1]⟩
    rw [(bnDef_members trace inverse background).2 lam hneg]
    exact bn14_composition (htrace (-lam) hε) (hinverse (-lam) hε) (hmap (-lam) hε)
  · have hz : lam=0 := by linarith [hlam.2]
    rw [hz,(bnDef_members trace inverse background).1]
    exact hbackground

/-- Graph node BN-DEF, representation independence
(BN-F3): equality of the backward
solution's radius and scalar, together with uniqueness of the radial
inverse on the whole cone, makes the induced datum independent of
the chosen solution and inverse representatives. -/
theorem bnDef_representation_independent {I S : Set ℝ}
    {r₁ r₂ φ₁ φ₂ ξ₁ ξ₂ : ℝ → ℝ}
    (hr : EqOn r₁ r₂ I) (hφ : EqOn φ₁ φ₂ I) (hinj : InjOn r₁ I)
    (hm₁ : MapsTo ξ₁ S I) (hm₂ : MapsTo ξ₂ S I)
    (hξ₁ : ∀ ρ ∈ S, r₁ (ξ₁ ρ)=ρ) (hξ₂ : ∀ ρ ∈ S, r₂ (ξ₂ ρ)=ρ) :
    EqOn (fun ρ => φ₁ (ξ₁ ρ)) (fun ρ => φ₂ (ξ₂ ρ)) S := by
  intro ρ hρ
  have he : ξ₁ ρ=ξ₂ ρ := hinj (hm₁ hρ) (hm₂ hρ)
    ((hξ₁ ρ hρ).trans ((hξ₂ ρ hρ).symm.trans (hr (hm₂ hρ)).symm))
  dsimp only
  rw [he,hφ (hm₂ hρ)]

end CriticalCollapse.BnChainC
