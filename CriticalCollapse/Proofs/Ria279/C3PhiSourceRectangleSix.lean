module

public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix
public import CriticalCollapse.Proofs.Ria279.C3PhiWaveRegularSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Rij276

/-- Graph node RIB-C3PHI, equation 2.5.1 (RI-GAPS-B L306–308):
the exact twice-differentiated weighted transport on every rectangle
off Gamma, under source C3 scalar/C3 radius/C2 lapse regularity.
All derivatives in the conclusion are within the original D. -/
theorem ribC3phi_source_rectangle6 {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    (hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q)
    {a b l h t : ℝ} (hab : a ≤ b) (hbl : b < l) (hlt : l < t) (hth : t < h)
    (hrect : Icc a b ×ˢ Icc l h ⊆ D) :
    let w := fun q => Real.sqrt (r q)*(φ q-phi c q)
    partialV D (partialV D (partialV D w)) (b,t)-
      partialV D (partialV D (partialV D w)) (a,t) =
      ∫ s in a..b, partialV D (partialV D (partialU D (partialV D w))) (s,t) := by
  intro w
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hED : E ⊆ D := inter_subset_left
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hO
  have hse := Model2.isDoubleNullSolution_mono hs hED hE
  have hE0 := hED.trans hD0
  have hRE : ∀ q ∈ E, 0 < r q := fun q hq => hpos q hq.1 hq.2
  have hCE := closureInterior_inter_open6 hO hcl
  have hw3 : ContDiffOn ℝ 3 w E :=
    ((hs.2.2.2.1.mono hED).sqrt (fun q hq => (hRE q hq).ne')).mul
      ((hφ3.mono hED).sub (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hE0))
  have hG2 := ribC3phi_waveRegular6 (c := c) hse hE0 (fun _ hq => hq.2) hRE
  have hrectE : Icc a b ×ˢ Icc l h ⊆ E := by
    intro q hq
    exact ⟨hrect hq,lt_of_le_of_lt hq.1.2 (hbl.trans_le hq.2.1)⟩
  have he : EqOn (partialU E (partialV E w)) (partialU D (partialV D w)) E := by
    intro q hq
    have heV : EqOn (partialV E w) (partialV D w) E :=
      fun z hz => (partials_inter_open6 hO hz.2 w).2
    rw [partialU_congr heV hq,(partials_inter_open6 hO hq.2 (partialV D w)).1]
  have heV : EqOn (partialV E (partialU E (partialV E w)))
      (partialV D (partialU D (partialV D w))) E := by
    intro q hq
    rw [partialV_congr he hq,(partials_inter_open6 hO hq.2 _).2]
  have heVV : EqOn (partialV E (partialV E (partialU E (partialV E w))))
      (partialV D (partialV D (partialU D (partialV D w)))) E := by
    intro q hq
    rw [partialV_congr heV hq,(partials_inter_open6 hO hq.2 _).2]
  have hh := ribC3phi_rectangle_third6 hab hlt hth hE hw3 hG2 hCE hrectE (fun _ _ => rfl)
  have eV3 := iteratedV_inter_open6 (D := D) hO w 3
  have hbt : (b,t) ∈ E := hrectE ⟨⟨hab,le_rfl⟩,⟨hlt.le,hth.le⟩⟩
  have hat : (a,t) ∈ E := hrectE ⟨⟨le_rfl,hab⟩,⟨hlt.le,hth.le⟩⟩
  have eb := eV3 hbt
  have ea := eV3 hat
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at eb ea
  rw [eb,ea] at hh
  refine hh.trans ?_
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le hab] at hs'
  exact heVV (hrectE ⟨hs',⟨hlt.le,hth.le⟩⟩)

end CriticalCollapse.Ria279
