module

public import CriticalCollapse.Proofs.GtCore148.HigherBase
public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Filter Topology DoubleNull GGGou2 CtxHol

/-- Graph node GT-22#higher-order-induction:
restricting to a relatively open part of the domain preserves every derivative
word, with no regularity assumption beyond the frozen operators themselves. -/
theorem gt22_word_open_restrict {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (w : List Bool) (f : ℝ × ℝ → ℝ) :
    EqOn (wordPartial (D ∩ U) w f) (wordPartial D w f) (D ∩ U) := by
  induction w with
  | nil => intro _ _; rfl
  | cons b w ih =>
    intro p hp
    cases b
    · change partialV (D ∩ U) (wordPartial (D ∩ U) w f) p = partialV D (wordPartial D w f) p
      rw [partialV_congr ih hp]
      simp only [partialV,fderivWithin_inter (hU.mem_nhds hp.2)]
    · change partialU (D ∩ U) (wordPartial (D ∩ U) w f) p = partialU D (wordPartial D w f) p
      rw [partialU_congr ih hp]
      simp only [partialU,fderivWithin_inter (hU.mem_nhds hp.2)]

/-- Graph node GT-22#higher-order-induction:
canonical iterates of the forcing also preserve their original within-domain
meaning on a relatively open region, even if the forcing is singular elsewhere. -/
theorem gt22_iterates_open_restrict {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f g : ℝ × ℝ → ℝ} (he : EqOn f g (D ∩ U)) (a b : ℕ) :
    EqOn ((partialU (D ∩ U))^[a] ((partialV (D ∩ U))^[b] f))
      ((partialU D)^[a] ((partialV D)^[b] g)) (D ∩ U) := by
  have hv : ∀ n : ℕ, EqOn ((partialV (D ∩ U))^[n] f) ((partialV D)^[n] g) (D ∩ U) := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih =>
      intro p hp
      simp only [Function.iterate_succ_apply']
      rw [partialV_congr ih hp]
      simp only [partialV,fderivWithin_inter (hU.mem_nhds hp.2)]
  induction a with
  | zero => exact hv b
  | succ a ih =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    rw [partialU_congr ih hp]
    simp only [partialU,fderivWithin_inter (hU.mem_nhds hp.2)]

/-- Graph node GT-22#higher-order-induction:
at every positive-radius point, all mixed words through order k (k+1 for r)
are the appropriate lower derivatives of the three wave forcings. Every
operator in the conclusion is within the ORIGINAL development domain D.
The argument localizes to the relatively open positive-radius region, so no
regularity of 1/r at the regular centre is assumed. -/
theorem gt22_mixedWord_formulas {k : ℕ} {Λ rIn r₀ : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    (∀ w : List Bool, 0 < w.count true → 0 < w.count false → w.length ≤ k →
      ∀ p ∈ S,
        wordPartial D w φ p = ((partialU D)^[w.count true-1]
          ((partialV D)^[w.count false-1] (phiForcing D r φ))) p ∧
        wordPartial D w (fun q => Real.log (Ω q)) p = ((partialU D)^[w.count true-1]
          ((partialV D)^[w.count false-1] (omegaForcing Λ D Ω φ))) p) ∧
    (∀ w : List Bool, 0 < w.count true → 0 < w.count false → w.length ≤ k+1 →
      ∀ p ∈ S, wordPartial D w r p = ((partialU D)^[w.count true-1]
        ((partialV D)^[w.count false-1] (radiusForcing Λ Ω r))) p) := by
  have hs := hdev.2.2.2.2.2.1
  obtain ⟨U,hU,heU⟩ := continuousOn_iff'.mp hs.2.2.2.1.continuousOn (Ioi (0:ℝ)) isOpen_Ioi
  let E := D ∩ U
  have hED : E ⊆ D := inter_subset_left
  have hEU : E=U ∩ D := inter_comm _ _
  have hpos : ∀ p ∈ E, 0 < r p := by
    intro p hp
    have he : p ∈ U ∩ D := hEU ▸ hp
    rw [← heU] at he
    exact he.1
  have hSE : S ⊆ E := by
    intro p hp
    have he : p ∈ (r ⁻¹' Ioi (0:ℝ)) ∩ D := ⟨hr₀.trans_le (hr p hp),hsub hp⟩
    rw [heU] at he
    exact ⟨he.2,he.1⟩
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hU
  have hsol := Model2.isDoubleNullSolution_mono hs hED hE
  obtain ⟨V,hV,hDV⟩ := hdev.2.2.1
  have hEqE : E=(V ∩ U) ∩ domainOfDependence rIn := by
    dsimp [E]
    rw [hDV]
    ext p
    simp only [mem_inter_iff]
    tauto
  have hcl : E ⊆ closure (interior E) := by
    intro p hp
    rw [hEqE] at hp ⊢
    exact mem_closure_interior_of_relOpen hdev.1 (hV.inter hU) hp
  have hfirst : ∀ f : ℝ × ℝ → ℝ, ∀ p ∈ E,
      partialU E f p=partialU D f p ∧ partialV E f p=partialV D f p := by
    intro f p hp
    simp [E,partialU,partialV,fderivWithin_inter (hU.mem_nhds hp.2)]
  have hfφ : EqOn (phiForcing E r φ) (phiForcing D r φ) E := by
    intro p hp
    unfold phiForcing
    rw [(hfirst r p hp).1,(hfirst r p hp).2,(hfirst φ p hp).1,(hfirst φ p hp).2]
  have hfω : EqOn (omegaForcing Λ E Ω φ) (omegaForcing Λ D Ω φ) E := by
    intro p hp
    unfold omegaForcing
    rw [(hfirst φ p hp).1,(hfirst φ p hp).2]
  have hφbase : EqOn (partialU E (partialV E φ)) (phiForcing E r φ) E := by
    intro p hp
    have he := (hsol.2.2.2.2.2.2 p hp).1
    unfold phiForcing
    apply (eq_div_iff (by have hh := hpos p hp; positivity : 2*r p ≠ 0)).2
    linear_combination he
  have hωbase : EqOn (partialU E (partialV E (fun q => Real.log (Ω q)))) (omegaForcing Λ E Ω φ) E := by
    intro p hp
    unfold omegaForcing
    linear_combination (hsol.2.2.2.2.2.2 p hp).2.2.1/2
  have hrbase : EqOn (partialU E (partialV E r)) (radiusForcing Λ Ω r) E := by
    intro p hp
    unfold radiusForcing
    linear_combination (hsol.2.2.2.2.2.2 p hp).2.1/2
  constructor
  · intro w hu hv hw p hp
    have hpE := hSE hp
    have hφ := formal_word_relation hE hcl hsol.2.2.2.2.1 hφbase w hu hv hw hpE
    have hωC := hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
    have hω := formal_word_relation hE hcl hωC hωbase w hu hv hw hpE
    rw [gt22_word_open_restrict hU w φ hpE] at hφ
    rw [gt22_word_open_restrict hU w (fun q => Real.log (Ω q)) hpE] at hω
    exact ⟨hφ.trans (gt22_iterates_open_restrict hU hfφ _ _ hpE),
      hω.trans (gt22_iterates_open_restrict hU hfω _ _ hpE)⟩
  · intro w hu hv hw p hp
    have hpE := hSE hp
    have he := formal_word_relation hE hcl hsol.2.2.2.1 hrbase w hu hv hw hpE
    rw [gt22_word_open_restrict hU w r hpE] at he
    exact he.trans (gt22_iterates_open_restrict hU (fun _ _ => rfl) _ _ hpE)

end CriticalCollapse.GtCore148
