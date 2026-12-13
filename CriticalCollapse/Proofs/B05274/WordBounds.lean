module

public import CriticalCollapse.Proofs.B03265.CornerJetProfile
public import CriticalCollapse.Proofs.GtCore148.HigherRay
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section
namespace CriticalCollapse.B05274
open Set B03265 GGGou2 GtCore148 GtCt14

/-- Graph node BNC09-05: the four canonical third
jets together with lower word bounds control every ordered third jet. -/
theorem bnc0905_third_words {D : Set (ℝ × ℝ)}
    (hc : IsCompact D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) {B C : ℝ} (hB : 0 ≤ B)
    (hlow : ∀ p ∈ D, ∀ w : List Bool, w.length ≤ 2 → |wordPartial D w f p| ≤ B)
    (hhigh : ∀ p ∈ D,
      |partialU D (partialU D (partialU D f)) p| ≤ C ∧
      |partialU D (partialU D (partialV D f)) p| ≤ C ∧
      |partialU D (partialV D (partialV D f)) p| ≤ C ∧
      |partialV D (partialV D (partialV D f)) p| ≤ C) :
    ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D, |wordPartial D w f p| ≤ max B C := by
  have hn : Inv.fieldCkNorm 3 D f ≤ max B C := by
    apply bnc0903_c3Norm_bound hu hcl hf (hB.trans (le_max_left _ _))
    intro p hp
    have lo (w : List Bool) (hw : w.length ≤ 2) := (hlow p hp w hw).trans (le_max_left B C)
    obtain ⟨a,b,c,d⟩ := hhigh p hp
    exact ⟨lo [] (by decide),lo [true] (by decide),lo [false] (by decide),
      lo [true,true] (by decide),lo [true,false] (by decide),lo [false,false] (by decide),
      a.trans (le_max_right _ _),b.trans (le_max_right _ _),c.trans (le_max_right _ _),d.trans (le_max_right _ _)⟩
  intro w hw p hp
  exact (bnc0903_word_le_ckNorm hc hu hcl hf w hw hp).trans hn

/-- Graph node BNC09-05: differentiated Raychaudhuri
controls every fourth radius word, using only third-order jets of the fields.
The canonical reordering is justified by the source C⁴ radius regularity. -/
theorem bnc0905_fourth_radius_words {Λ C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hC : 0 ≤ C)
    (br : JetDist 3 D r (fun _ => 0) C)
    (bw : JetDist 3 D (fun p => Real.log (Ω p)) (fun _ => 0) C)
    (bp : JetDist 3 D φ (fun _ => 0) C) :
    ∀ w : List Bool, w.length ≤ 4 → ∀ p ∈ D,
      |wordPartial D w r p| ≤ max C (4*C*C+16*C*C*C) := by
  have cr := hs.2.2.2.1
  have cw := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have cp := hs.2.2.2.2.1
  obtain ⟨bU,bV⟩ := gt22_rayJets_uniform 2 C hC hs (cr.of_le (by norm_num)) cw cp br bw bp
  norm_num only [pow_succ,pow_zero,one_mul] at bU bV
  rw [show 4*C*C+4*C*(4*C*C)=4*C*C+16*C*C*C by ring] at bU bV
  intro w hw p hp
  by_cases hw3 : w.length ≤ 3
  · exact (gt22_words_of_jetDist w br hw3 p hp).trans (le_max_left _ _)
  have h00 := gt22_words_of_jetDist [false,false] bV (by decide) p hp
  have h10 := gt22_words_of_jetDist [true,false] bV (by decide) p hp
  have h20 := gt22_words_of_jetDist [true,true] bV (by decide) p hp
  have h30 := gt22_words_of_jetDist [true,false] bU (by decide) p hp
  have h40 := gt22_words_of_jetDist [true,true] bU (by decide) p hp
  have h30' : |wordPartial D [true,false,true,true] r p| ≤ 4*C*C+16*C*C*C := by
    simpa only [wordPartial] using h30
  rw [wordPartial_eq_canonical hs.2.1 hcl [true,false,true,true] cr (by decide) hp] at h30'
  simp only [wordPartial] at h00 h10 h20 h40
  norm_num [Function.iterate_succ_apply',Function.iterate_zero] at h30'
  cases w with
  | nil => simp at hw3
  | cons a w =>
    cases w with
    | nil => simp at hw3
    | cons b w =>
      cases w with
      | nil => simp at hw3
      | cons d w =>
        cases w with
        | nil => simp at hw3
        | cons e w =>
          have hw0 : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
          subst w
          rw [wordPartial_eq_canonical hs.2.1 hcl [a,b,d,e] cr (by simp) hp]
          cases a <;> cases b <;> cases d <;> cases e <;>
            norm_num [Function.iterate_succ_apply',Function.iterate_zero]
          all_goals apply Or.inr
          all_goals first
            | exact h00
            | exact h10
            | exact h20
            | exact h30'
            | exact h40

end CriticalCollapse.B05274
