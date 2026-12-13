module

public import CriticalCollapse.Proofs.B03265.CornerJetNorm
public import CriticalCollapse.Proofs.GtMisc.LocalCentre
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.B03265.CornerContinuity
public import CriticalCollapse.Proofs.Bnc04c.Localization

@[expose] public section
namespace CriticalCollapse.B03265
open Set GtMisc GGGou2

/-- The pointwise radius C³ size in. The maximum
includes exactly all within-domain coordinate jets through order three. -/
noncomputable def cornerThirdJetSize (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  max (localJetSize D r p) (max (localJetSize D (partialU D r) p) (localJetSize D (partialV D r) p))

/-- The source pointwise size whose supremum defines N(lambda),
: scalar/lapse C² sizes plus radius C³ size. -/
noncomputable def cornerJetProfile (D : Set (ℝ × ℝ)) (r ω φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  localJetSize D φ p+localJetSize D ω p+cornerThirdJetSize D r p

/-- Graph node BNC09-03, jet-word norm comparison:
every ordered within-domain coordinate word is bounded by the landed C^k norm. -/
theorem bnc0903_word_le_ckNorm {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    (w : List Bool) (hw : w.length ≤ n) {p : ℝ × ℝ} (hp : p ∈ D) :
    |wordPartial D w f p| ≤ Inv.fieldCkNorm n D f := by
  have hs : w.count true+w.count false ≤ n := by rw [word_counts]; exact hw
  have hreg : ContDiffOn ℝ (w.count true+w.count false : ℕ) f D :=
    hf.of_le (by exact_mod_cast hs)
  rw [wordPartial_eq_canonical hD hcl w hf hw hp]
  exact (Loc4Tame157.mixed_le_orderNorm hc hD hreg hp).trans
    (Loc4Tame157.orderNorm_le_ckNorm hc hD hf hs)

/-- Graph node BNC09-03, pointwise C² size:
the actual seven coordinate jets are bounded by their source C² norm. -/
theorem bnc0903_localJet_le_norm {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    localJetSize D f p ≤ Inv.fieldCkNorm 2 D f := by
  have h (w : List Bool) (hw : w.length ≤ 2) := bnc0903_word_le_ckNorm hc hD hcl hf w hw hp
  simpa only [localJetSize,max_le_iff,wordPartial] using
    And.intro (h [] (by decide))
      ⟨h [true] (by decide),h [false] (by decide),h [true,true] (by decide),
        h [true,false] (by decide),h [false,true] (by decide),h [false,false] (by decide)⟩

/-- Graph node BNC09-03, pointwise radius C³ size:
the source C³ radius norm bounds every word in the exact radius profile. -/
theorem bnc0903_thirdJet_le_norm {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    cornerThirdJetSize D r p ≤ Inv.fieldCkNorm 3 D r := by
  have h (w : List Bool) (hw : w.length ≤ 3) := bnc0903_word_le_ckNorm hc hD hcl hr w hw hp
  have h0 : localJetSize D r p ≤ Inv.fieldCkNorm 3 D r := by
    simpa only [localJetSize,max_le_iff,wordPartial] using
      And.intro (h [] (by decide))
        ⟨h [true] (by decide),h [false] (by decide),h [true,true] (by decide),
          h [true,false] (by decide),h [false,true] (by decide),h [false,false] (by decide)⟩
  have hU : localJetSize D (partialU D r) p ≤ Inv.fieldCkNorm 3 D r := by
    simpa only [localJetSize,max_le_iff,wordPartial] using
      And.intro (h [true] (by decide))
        ⟨h [true,true] (by decide),h [false,true] (by decide),h [true,true,true] (by decide),
          h [true,false,true] (by decide),h [false,true,true] (by decide),h [false,false,true] (by decide)⟩
  have hV : localJetSize D (partialV D r) p ≤ Inv.fieldCkNorm 3 D r := by
    simpa only [localJetSize,max_le_iff,wordPartial] using
      And.intro (h [false] (by decide))
        ⟨h [true,false] (by decide),h [false,false] (by decide),h [true,true,false] (by decide),
          h [true,false,false] (by decide),h [false,true,false] (by decide),h [false,false,false] (by decide)⟩
  exact max_le h0 (max_le hU hV)

/-- Graph node BNC09-03, full pointwise size comparison: the three source norms control the bootstrap profile. -/
theorem bnc0903_profile_le_norms {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {r ω φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D)
    (hω : ContDiffOn ℝ 2 ω D) (hφ : ContDiffOn ℝ 2 φ D) {p : ℝ × ℝ} (hp : p ∈ D) :
    cornerJetProfile D r ω φ p ≤
      Inv.fieldCkNorm 2 D φ+Inv.fieldCkNorm 2 D ω+Inv.fieldCkNorm 3 D r := by
  exact add_le_add (add_le_add (bnc0903_localJet_le_norm hc hD hcl hφ hp)
    (bnc0903_localJet_le_norm hc hD hcl hω hp)) (bnc0903_thirdJet_le_norm hc hD hcl hr hp)

/-- Graph node BNC09-03, continuity input:
the actual jet profile is continuous on its closed domain at exactly
the source C² scalar/lapse and C³ radius regularity. -/
theorem bnc0903_profile_continuous {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r ω φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D)
    (hω : ContDiffOn ℝ 2 ω D) (hφ : ContDiffOn ℝ 2 φ D) :
    ContinuousOn (cornerJetProfile D r ω φ) D := by
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hU : ContDiffOn ℝ 2 (partialU D r) D := DoubleNull.contDiffOn_partialU (n := 2) hr hD
  have hV : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV (n := 2) hr hD
  exact ((gt19_jetSize_continuous hφ hD).add (gt19_jetSize_continuous hω hD)).add
    ((gt19_jetSize_continuous hr2 hD).sup
      ((gt19_jetSize_continuous hU hD).sup (gt19_jetSize_continuous hV hD)))

/-- Graph node BNC09-03, nonnegative source size:
all three pointwise jet sizes are nonnegative. -/
theorem bnc0903_profile_nonneg (D : Set (ℝ × ℝ)) (r ω φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ cornerJetProfile D r ω φ p := by
  have h (f : ℝ × ℝ → ℝ) : 0 ≤ localJetSize D f p :=
    (abs_nonneg _).trans (le_max_left _ _)
  exact add_nonneg (add_nonneg (h φ) (h ω)) ((h r).trans (le_max_left _ _))

/-- Graph node BNC09-03, continuity-bootstrap inputs: the source size bounds the first metric and second radius
jets used in the improving estimate. -/
theorem bnc0903_profile_bootstrap {D : Set (ℝ × ℝ)} {r ω φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {N : ℝ} (hN : cornerJetProfile D r ω φ p ≤ N) :
    (|partialU D ω p| ≤ N ∧ |partialV D ω p| ≤ N) ∧
    (|partialU D (partialU D r) p| ≤ N ∧ |partialU D (partialV D r) p| ≤ N ∧
      |partialV D (partialU D r) p| ≤ N ∧ |partialV D (partialV D r) p| ≤ N) := by
  have h (f : ℝ × ℝ → ℝ) : 0 ≤ localJetSize D f p :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hr0 : 0 ≤ cornerThirdJetSize D r p := (h r).trans (le_max_left _ _)
  have hw : localJetSize D ω p ≤ N := by dsimp only [cornerJetProfile] at hN; linarith [h φ]
  have hr : localJetSize D r p ≤ N := by
    have hle : localJetSize D r p ≤ cornerThirdJetSize D r p := le_max_left _ _
    dsimp only [cornerJetProfile] at hN
    linarith [h φ,h ω]
  simp only [localJetSize,max_le_iff] at hw hr
  exact ⟨⟨hw.2.1,hw.2.2.1⟩,⟨hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2⟩⟩

/-- Graph node BNC09-03, restriction of the source size: closed-domain jets through the available orders agree on
every full-dimensional smaller domain, including its boundary. -/
theorem bnc0903_profile_restrict {S D : Set (ℝ × ℝ)} (hsub : S ⊆ D)
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D) {r ω φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r D) (hω : ContDiffOn ℝ 2 ω D) (hφ : ContDiffOn ℝ 2 φ D) :
    EqOn (cornerJetProfile S r ω φ) (cornerJetProfile D r ω φ) S := by
  have h1r := Bnc04c.bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num))
  have h2r := Bnc04c.bnc0904_second_subset hsub hS hD (hr.of_le (by norm_num))
  have h3r := Bnc04c.bnc0904_third_subset hsub hS hD hr
  have h1ω := Bnc04c.bnc0904_first_subset hsub hS (hω.differentiableOn (by norm_num))
  have h2ω := Bnc04c.bnc0904_second_subset hsub hS hD hω
  have h1φ := Bnc04c.bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num))
  have h2φ := Bnc04c.bnc0904_second_subset hsub hS hD hφ
  have eU (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialU E f=Ode4.jetPartial E (1,0) f := rfl
  have eV (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialV E f=Ode4.jetPartial E (0,1) f := rfl
  intro p hp
  simp only [cornerJetProfile,cornerThirdJetSize,localJetSize,eU,eV,
h1r (1,0) hp,
    h1r (0,1) hp,
    h2r (1,0) (1,0) hp,
    h2r (1,0) (0,1) hp,
    h2r (0,1) (1,0) hp,
    h2r (0,1) (0,1) hp,
    h1ω (1,0) hp,
    h1ω (0,1) hp,
    h2ω (1,0) (1,0) hp,
    h2ω (1,0) (0,1) hp,
    h2ω (0,1) (1,0) hp,
    h2ω (0,1) (0,1) hp,
    h1φ (1,0) hp,
    h1φ (0,1) hp,
    h2φ (1,0) (1,0) hp,
    h2φ (1,0) (0,1) hp,
    h2φ (0,1) (1,0) hp,
    h2φ (0,1) (0,1) hp,
    h3r (1,0) (1,0) (1,0) hp,
    h3r (1,0) (1,0) (0,1) hp,
    h3r (1,0) (0,1) (1,0) hp,
    h3r (1,0) (0,1) (0,1) hp,
    h3r (0,1) (1,0) (1,0) hp,
    h3r (0,1) (1,0) (0,1) hp,
    h3r (0,1) (0,1) (1,0) hp,
    h3r (0,1) (0,1) (0,1) hp]

end CriticalCollapse.B03265
