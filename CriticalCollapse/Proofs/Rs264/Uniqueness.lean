module

public import CriticalCollapse.Proofs.Rs264.Gauge
public import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull CentreExt GAb1 GtCore148 GtMisc

/-- Graph node GT-CT-RS: a C2 RC
solution in the inherited chart with its prescribed radius and scalar cone
traces becomes a full frozen development of that same area-radius datum. -/
theorem gtCtRs_triangleDevelopment {Λ a b c : ℝ} {h hi f : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hI : IsIncrDiffeoOn 3 h hi (Icc a c) (h '' Icc a c))
    (hab : a < b) (hbc : b ≤ c) (ha : h a = 0)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r)
    (hrc : ∀ v ∈ Icc a b, r (a,v) = h v/2)
    (hφc : ∀ v ∈ Icc a b, φ (a,v) = f (h v/2)) :
    let Ωm := fun p : ℝ × ℝ => Ω (hi p.1,hi p.2) /
      (derivWithin h (Icc a c) (hi p.1) * derivWithin h (Icc a c) (hi p.2))
    let rm := fun p : ℝ × ℝ => r (hi p.1,hi p.2)
    let φm := fun p : ℝ × ℝ => φ (hi p.1,hi p.2)
    IsDevelopment 2 Λ (h b/2) f (centreTriangle 0 (h b)) Ωm rm φm := by
  dsimp only
  let Q := centreTriangle a b
  let Qm := centreTriangle 0 (h b)
  let Ωm := fun p : ℝ × ℝ => Ω (hi p.1,hi p.2) /
    (derivWithin h (Icc a c) (hi p.1) * derivWithin h (Icc a c) (hi p.2))
  let rm := fun p : ℝ × ℝ => r (hi p.1,hi p.2)
  let φm := fun p : ℝ × ℝ => φ (hi p.1,hi p.2)
  change IsDevelopment 2 Λ (h b/2) f Qm Ωm rm φm
  have hbox : Q ⊆ Icc a c ×ˢ Icc a c := fun p hp =>
    ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbc⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2.trans hbc⟩⟩
  have him := gtCtRs_chartTriangle hI hab hbc ha
  have G : IsNullReparam 3 h hi h hi (Icc a c) (h '' Icc a c)
      (Icc a c) (h '' Icc a c) Q Qm := ⟨hI,hI,hbox,him.symm⟩
  have hr : ∀ p ∈ Q, rm (h p.1,h p.2) = r p := by
    intro p hp
    change r (hi (h p.1),hi (h p.2)) = r p
    rw [hI.leftInvOn (hbox hp).1,hI.leftInvOn (hbox hp).2]
  have hφ : ∀ p ∈ Q, φm (h p.1,h p.2) = φ p := by
    intro p hp
    change φ (hi (h p.1),hi (h p.2)) = φ p
    rw [hI.leftInvOn (hbox hp).1,hI.leftInvOn (hbox hp).2]
  have hΩ : ∀ p ∈ Q, Ωm (h p.1,h p.2) = Ω p /
      (derivWithin h (Icc a c) p.1 * derivWithin h (Icc a c) p.2) := by
    intro p hp
    change Ω (hi (h p.1),hi (h p.2)) / _ = _
    rw [hI.leftInvOn (hbox hp).1,hI.leftInvOn (hbox hp).2]
  have hs' := (isDoubleNullSolution_reparam_iff G hr hφ hΩ).mpr hs
  have hc' := diagonal_regularCentre G hr hφ hΩ hs hc
  have haI : a ∈ Icc a c := ⟨le_rfl,hab.le.trans hbc⟩
  have hbp : 0 < h b := by
    have hh := hI.strictMonoOn haI ⟨hab.le,hbc⟩ hab
    linarith
  have hDom : Qm = domainOfDependence (h b/2) := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ h b) ↔
      0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2*(h b/2)
    rw [show 2*(h b/2) = h b by ring]
  refine ⟨by positivity,by rw [hDom],⟨univ,isOpen_univ,by simp [hDom]⟩,
    ?_,?_,hs',?_,?_,?_⟩
  · intro p hp q hq _ _
    rwa [hDom]
  · intro p hp
    rw [hDom]
    exact ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩
  · intro p hp
    by_cases he : p ∈ centerLine
    · exact ⟨(hc'.1 p ⟨hp,he⟩).ge,⟨fun _ => he,fun _ => hc'.1 p ⟨hp,he⟩⟩⟩
    · have hrp := hc'.2.1 p ⟨hp,he⟩
      exact ⟨hrp.le,⟨fun hz => False.elim (hrp.ne' hz),fun hh => False.elim (he hh)⟩⟩
  · intro p hp he
    exact hc'.2.2 p ⟨hp,he⟩
  · intro p hp
    have hpQ : p ∈ Qm := by
      rw [hDom]
      exact ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩
    change p ∈ centreTriangle 0 (h b) at hpQ
    obtain ⟨q,hq,he⟩ := him.symm ▸ hpQ
    have hqa : q.1 = a := hI.strictMonoOn.injOn (hbox hq).1 haI
      (by rw [ha]; exact (congrArg Prod.fst he).trans hp.1)
    have hqv : q.2 ∈ Icc a b := ⟨hq.1.trans hq.2.1,hq.2.2⟩
    rw [← he]
    change rm (h q.1,h q.2) = h q.2/2 ∧ φm (h q.1,h q.2) = f (h q.2/2)
    rw [hr q hq,hφ q hq,show q = (a,q.2) from Prod.ext hqa rfl]
    exact ⟨hrc q.2 hqv,hφc q.2 hqv⟩

/-- Graph node GT-CT-RS (602): uniqueness
in the fixed inherited chart among all C2 regular-centre solutions with the
prescribed radius and scalar cone data; no lapse data premise is needed. -/
theorem gtCtRs_triangleUnique {Λ a b c : ℝ} {h hi f : ℝ → ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hI : IsIncrDiffeoOn 3 h hi (Icc a c) (h '' Icc a c))
    (hab : a < b) (hbc : b ≤ c) (ha : h a = 0)
    (hs₁ : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω₁ r₁ φ₁)
    (hc₁ : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω₁ r₁)
    (hr₁ : ∀ v ∈ Icc a b, r₁ (a,v) = h v/2)
    (hφ₁ : ∀ v ∈ Icc a b, φ₁ (a,v) = f (h v/2))
    (hs₂ : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω₂ r₂ φ₂)
    (hc₂ : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω₂ r₂)
    (hr₂ : ∀ v ∈ Icc a b, r₂ (a,v) = h v/2)
    (hφ₂ : ∀ v ∈ Icc a b, φ₂ (a,v) = f (h v/2)) :
    EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) (centreTriangle a b) := by
  have hd₁ := gtCtRs_triangleDevelopment hI hab hbc ha hs₁ hc₁ hr₁ hφ₁
  have hd₂ := gtCtRs_triangleDevelopment hI hab hbc ha hs₂ hc₂ hr₂ hφ₂
  dsimp only at hd₁ hd₂
  intro p hp
  have hu : p.1 ∈ Icc a c := ⟨hp.1,(hp.2.1.trans hp.2.2).trans hbc⟩
  have hv : p.2 ∈ Icc a c := ⟨hp.1.trans hp.2.1,hp.2.2.trans hbc⟩
  have hpM : (h p.1,h p.2) ∈ centreTriangle 0 (h b) := by
    rw [← gtCtRs_chartTriangle hI hab hbc ha]
    exact mem_image_of_mem _ hp
  have he := gt19_sameData hd₁ hd₂ ⟨hpM,hpM⟩
  change
    (r₁ (hi (h p.1),hi (h p.2)),
      Ω₁ (hi (h p.1),hi (h p.2)) /
      (derivWithin h (Icc a c) (hi (h p.1)) * derivWithin h (Icc a c) (hi (h p.2))),
      φ₁ (hi (h p.1),hi (h p.2))) =
    (r₂ (hi (h p.1),hi (h p.2)),
      Ω₂ (hi (h p.1),hi (h p.2)) /
      (derivWithin h (Icc a c) (hi (h p.1)) * derivWithin h (Icc a c) (hi (h p.2))),
      φ₂ (hi (h p.1),hi (h p.2))) at he
  rw [hI.leftInvOn hu,hI.leftInvOn hv] at he
  simp only [Prod.mk.injEq] at he
  have hden := mul_ne_zero (hI.derivWithin_pos (by norm_num) hu).ne'
    (hI.derivWithin_pos (by norm_num) hv).ne'
  change (r₁ p,Ω₁ p,φ₁ p) = (r₂ p,Ω₂ p,φ₂ p)
  have heΩ := congrArg (fun z : ℝ => z *
    (derivWithin h (Icc a c) p.1 * derivWithin h (Icc a c) p.2)) he.2.1
  simp only [div_mul_cancel₀ _ hden] at heΩ
  exact Prod.ext he.1 (Prod.ext heΩ he.2.2)

end CriticalCollapse.Rs264
