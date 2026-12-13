module

public import CriticalCollapse.Proofs.LocRi191.StepGlue

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set DoubleNull GGGou2

/-- Graph node GT-23#stepping-bootstrap: a continuous quantity bounded in the open
rectangle has the same bound on every edge of the closed rectangle. -/
theorem bound_on_closed_rectangle {u₁ u₂ v₁ v₂ C : ℝ} (hu : u₁ < u₂) (hv : v₁ < v₂)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc u₁ u₂ ×ˢ Icc v₁ v₂))
    (hb : ∀ p ∈ Ioo u₁ u₂ ×ˢ Ioo v₁ v₂, |f p| ≤ C) :
    ∀ p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂, |f p| ≤ C := by
  let S := Icc u₁ u₂ ×ˢ Icc v₁ v₂
  let F : C(S,ℝ) := ⟨fun p => f p,hf.domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
  have he : ∀ p ∈ S, G p = f p := fun p hp =>
    congrArg (fun F : C(S,ℝ) => F ⟨p,hp⟩) hG
  have hQS : Ioo u₁ u₂ ×ˢ Ioo v₁ v₂ ⊆ S := fun p hp =>
    ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
  have hclosed : IsClosed {p : ℝ × ℝ | |G p| ≤ C} := isClosed_le G.continuous.abs continuous_const
  have hsubset : (Ioo u₁ u₂ ×ˢ Ioo v₁ v₂) ⊆ {p : ℝ × ℝ | |G p| ≤ C} := by
    intro p hp
    change |G p| ≤ C
    rw [he p (hQS hp)]
    exact hb p hp
  have hcl := closure_minimal hsubset hclosed
  rw [closure_prod_eq,closure_Ioo hu.ne,closure_Ioo hv.ne] at hcl
  intro p hp
  rw [← he p hp]
  exact hcl hp

/-- Graph node GT-23#stepping-bootstrap: zero- and first-order words of a C² field
are continuous with the frozen within-domain derivative convention. -/
theorem continuousOn_word_le_one {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) {w : List Bool}
    (hw : w.length ≤ 1) : ContinuousOn (wordPartial D w f) D := by
  cases w with
  | nil => exact hf.continuousOn
  | cons b w =>
    have he : w = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
    subst w
    cases b
    · exact (contDiffOn_partialV (n := 1) hf hD).continuousOn
    · exact (contDiffOn_partialU (n := 1) hf hD).continuousOn

/-- Graph node GT-23#stepping-bootstrap: first-order jets of agreeing fields agree on
an open overlap, even when the two solution derivative domains differ. -/
theorem wordPartial_agree_on_open {D S Q : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hQ : IsOpen Q) (hQD : Q ⊆ D) (hQS : Q ⊆ S)
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g S) (he : EqOn f g Q)
    {w : List Bool} (hw : w.length ≤ 1) {p : ℝ × ℝ} (hp : p ∈ Q) :
    wordPartial S w g p = wordPartial D w f p := by
  cases w with
  | nil => exact (he hp).symm
  | cons b w =>
    have hew : w = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
    subst w
    have hUQ : UniqueDiffOn ℝ Q := hQ.uniqueDiffOn
    have hfd := hf.differentiableOn (by norm_num) p (hQD hp)
    have hgd := hg.differentiableOn (by norm_num) p (hQS hp)
    cases b
    · change partialV S g p = partialV D f p
      exact (Model2.partialV_subset hQS hUQ hp hgd).symm.trans
        ((partialV_congr he.symm hp).trans (Model2.partialV_subset hQD hUQ hp hfd))
    · change partialU S g p = partialU D f p
      exact (Model2.partialU_subset hQS hUQ hp hgd).symm.trans
        ((partialU_congr he.symm hp).trans (Model2.partialU_subset hQD hUQ hp hfd))

/-- Graph node GT-23#stepping-bootstrap:
one C bounds every field and first null derivative on every closed admissible
step. C is chosen before the stepping time and the stepped fields. This is
the uniform first-order control used to choose the common GT-11 strip width. -/
theorem gt23_stepping_uniform_firstOrder {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    ∃ C > 0, ∀ s : ℝ, u₁ < s → s ≤ u₂ →
    ∀ X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ,
    ∀ w : List Bool, w.length ≤ 1 → ∀ p ∈ Icc u₁ s ×ˢ Icc v₁ v₂,
      |wordPartial (Icc u₁ s ×ˢ Icc v₁ v₂) w X.scalar p| ≤ C ∧
      |wordPartial (Icc u₁ s ×ˢ Icc v₁ v₂) w (fun q => Real.log (X.lapse q)) p| ≤ C ∧
      |wordPartial (Icc u₁ s ×ˢ Icc v₁ v₂) w X.radius p| ≤ C := by
  obtain ⟨C,hC,hφ,hω,hr,-⟩ := gt23_stepping_apriori hmax hΛ hu.le hv.le hRT hL hB hgap
  refine ⟨C,hC,?_⟩
  intro s hus hsu X w hw
  let S := Icc u₁ s ×ˢ Icc v₁ v₂
  let Q := Ioo u₁ s ×ˢ Ioo v₁ v₂
  have hQopen : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQS : Q ⊆ S := fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
  have hQD := (gt23_step_interior_in_maximal hmax hu.le hv.le hsu hRT hL hB hgap X).1
  have hQR : Q ⊆ Icc u₁ u₂ ×ˢ Icc v₁ v₂ := fun p hp =>
    ⟨⟨hp.1.1.le,hp.1.2.le.trans hsu⟩,hp.2.1.le,hp.2.2.le⟩
  have he := gt23_step_overlap hmax.1 hsu hRT hgap X
  have heφ : EqOn φ X.scalar Q := fun p hp => he.2.2 ⟨hQD hp,hQS hp⟩
  have her : EqOn r X.radius Q := fun p hp => he.2.1 ⟨hQD hp,hQS hp⟩
  have heω : EqOn (fun p => Real.log (Ω p)) (fun p => Real.log (X.lapse p)) Q :=
    fun p hp => congrArg Real.log (he.1 ⟨hQD hp,hQS hp⟩)
  have hsol := hmax.1.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hsol.1
  have hkr2 : (2 : WithTop ℕ∞) ≤ (k+1 : ℕ) := by exact_mod_cast (show 2 ≤ k+1 by have := hsol.1; omega)
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le hk2
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    (hsol.2.2.1.of_le hk2).log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le hkr2
  have hXφ2 : ContDiffOn ℝ 2 X.scalar S := X.solution.2.2.2.2.1.of_le hk2
  have hXω2 : ContDiffOn ℝ 2 (fun p => Real.log (X.lapse p)) S :=
    (X.solution.2.2.1.of_le hk2).log (fun p hp => (X.solution.2.2.2.2.2.1 p hp).ne')
  have hXr2 : ContDiffOn ℝ 2 X.radius S := X.solution.2.2.2.1.of_le hkr2
  have hpφ := bound_on_closed_rectangle hus hv
    (continuousOn_word_le_one X.solution.2.1 hXφ2 hw) (fun p hp => by
      rw [wordPartial_agree_on_open hQopen hQD hQS hφ2 hXφ2 heφ hw hp]
      exact hφ w (by have := hsol.1; omega) p ⟨hQR hp,hQD hp⟩)
  have hpω := bound_on_closed_rectangle hus hv
    (continuousOn_word_le_one X.solution.2.1 hXω2 hw) (fun p hp => by
      rw [wordPartial_agree_on_open hQopen hQD hQS hω2 hXω2 heω hw hp]
      exact hω w (by have := hsol.1; omega) p ⟨hQR hp,hQD hp⟩)
  have hpr := bound_on_closed_rectangle hus hv
    (continuousOn_word_le_one X.solution.2.1 hXr2 hw) (fun p hp => by
      rw [wordPartial_agree_on_open hQopen hQD hQS hr2 hXr2 her hw hp]
      exact hr w (by have := hsol.1; omega) p ⟨hQR hp,hQD hp⟩)
  exact fun p hp => ⟨hpφ p hp,hpω p hp,hpr p hp⟩

end CriticalCollapse.LocRi191
