module

public import CriticalCollapse.Proofs.B0ChainA.CurveGeometry
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393-398): solved
wave equations on a source domain away from zero radius follow from the full
frozen solution predicate, without a separate differentiated-equation premise. -/
theorem glue_solved_waves {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω r φ) (hr : ∀ p ∈ D, r p ≠ 0) :
    EqOn (partialU D (partialV D φ)) (reg41G D r φ) D ∧
    EqOn (partialU D (partialV D (fun p => Real.log (Ω p))))
      (reg41HL D Λ (fun p => Real.log (Ω p)) φ) D ∧
    EqOn (partialU D (partialV D r))
      (reg41HR Λ (fun p => Real.log (Ω p)) r) D := by
  refine ⟨?_,?_,?_⟩ <;> intro p hp
  · have he := (h.2.2.2.2.2.2 p hp).1
    dsimp [reg41G]
    field_simp [hr p hp]
    nlinarith [he]
  · have he := (h.2.2.2.2.2.2 p hp).2.2.1
    simp only [reg41HL,Real.exp_log (h.2.2.2.2.2.1 p hp)]
    linarith
  · have he := (h.2.2.2.2.2.2 p hp).2.1
    simp only [reg41HR,Real.exp_log (h.2.2.2.2.2.1 p hp)]
    linarith

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393-398), physical
source-domain step: all jets match on the actual curve, and the actual
piecewise fields are smooth on the ENTIRE D, including the centre and initial
edge. The wave equations and positive radius are needed only off the centre.
This lemma exposes source data, not a truncated named predecessor contract. -/
theorem glue_physical_fields {n : ℕ} {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (hcurve : ∀ u ∈ Ico uIn 0, u < b0vC n Λ u)
    {X1 X2 : Fin 3 → ℝ × ℝ → ℝ}
    (hX1 : ∀ i, Reg41Smooth (B0.regionI n Λ uIn) (X1 i))
    (hX2 : ∀ i, Reg41Smooth (B0.regionII n Λ uIn) (X2 i))
    (hr1 : ∀ p ∈ B0.regionI n Λ uIn, p.1 < p.2 → X1 2 p ≠ 0)
    (hr2 : ∀ p ∈ B0.regionII n Λ uIn, X2 2 p ≠ 0)
    (hmatch : ∀ i, ∀ u ∈ Ico uIn 0,
      X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
      partialU (B0.regionI n Λ uIn) (X1 i) (u,b0vC n Λ u) =
        partialU (B0.regionII n Λ uIn) (X2 i) (u,b0vC n Λ u) ∧
      partialV (B0.regionI n Λ uIn) (X1 i) (u,b0vC n Λ u) =
        partialV (B0.regionII n Λ uIn) (X2 i) (u,b0vC n Λ u))
    (hwave1 :
      let A := B0.regionI n Λ uIn ∩ {p | p.1 < p.2}
      EqOn (partialU A (partialV A (X1 0))) (reg41G A (X1 2) (X1 0)) A ∧
      EqOn (partialU A (partialV A (X1 1))) (reg41HL A Λ (X1 1) (X1 0)) A ∧
      EqOn (partialU A (partialV A (X1 2))) (reg41HR Λ (X1 1) (X1 2)) A)
    (hwave2 :
      let A := B0.regionII n Λ uIn
      EqOn (partialU A (partialV A (X2 0))) (reg41G A (X2 2) (X2 0)) A ∧
      EqOn (partialU A (partialV A (X2 1))) (reg41HL A Λ (X2 1) (X2 0)) A ∧
      EqOn (partialU A (partialV A (X2 2))) (reg41HR Λ (X2 1) (X2 2)) A) :
    (∀ i, ∀ u ∈ Ico uIn 0, ∀ j : ℕ,
      iteratedFDerivWithin ℝ j (X1 i) (B0.regionI n Λ uIn) (u,b0vC n Λ u) =
        iteratedFDerivWithin ℝ j (X2 i) (B0.regionII n Λ uIn) (u,b0vC n Λ u)) ∧
    ∃ X : Fin 3 → ℝ × ℝ → ℝ,
      (∀ i, EqOn (X i) (X1 i) (B0.regionI n Λ uIn) ∧
        EqOn (X i) (X2 i) (B0.regionII n Λ uIn)) ∧
      ∀ i, Reg41Smooth (b0D uIn) (X i) := by
  classical
  let RI := B0.regionI n Λ uIn
  let RII := B0.regionII n Λ uIn
  let A := RI ∩ {p | p.1 < p.2}
  obtain ⟨hd1,hd2,hdA⟩ := glue_physical_domains hΛ huIn hP1
  have hmapA : MapsTo (fun u => (u,b0vC n Λ u)) (Ico uIn 0) A :=
    fun u hu => ⟨⟨hu.1,hu.2,(hcurve u hu).le,le_rfl⟩,hcurve u hu⟩
  have hmap2 : MapsTo (fun u => (u,b0vC n Λ u)) (Ico uIn 0) RII :=
    fun u hu => ⟨hu.1,hu.2,le_rfl,b0vC_neg n hΛ hu.2⟩
  have hmatchA : ∀ i, EqOn (fun u => X1 i (u,b0vC n Λ u))
      (fun u => X2 i (u,b0vC n Λ u)) (Ico uIn 0) ∧
      EqOn (fun u => partialU A (X1 i) (u,b0vC n Λ u))
        (fun u => partialU RII (X2 i) (u,b0vC n Λ u)) (Ico uIn 0) ∧
      EqOn (fun u => partialV A (X1 i) (u,b0vC n Λ u))
        (fun u => partialV RII (X2 i) (u,b0vC n Λ u)) (Ico uIn 0) := by
    intro i
    refine ⟨fun u hu => (hmatch i u hu).1,?_,?_⟩
    · intro u hu
      exact (Model2.partialU_subset inter_subset_left hdA.unique (hmapA hu)
        ((hX1 i 1).differentiableOn one_ne_zero _ (hmapA hu).1)).trans (hmatch i u hu).2.1
    · intro u hu
      exact (Model2.partialV_subset inter_subset_left hdA.unique (hmapA hu)
        ((hX1 i 1).differentiableOn one_ne_zero _ (hmapA hu).1)).trans (hmatch i u hu).2.2
  have hXA : ∀ i, Reg41Smooth A (X1 i) := fun i k => (hX1 i k).mono inter_subset_left
  have hspeed := fun u (hu : u ∈ Ico uIn 0) => glue_curve_speed n hΛ hu.2
  have hcommon : ∀ p ∈ A, p ∈ RII → ∃ u ∈ Ico uIn 0, p = (u,b0vC n Λ u) := by
    intro p hp hp2
    exact ⟨p.1,⟨hp.1.1,hp.1.2.1⟩,Prod.ext rfl (le_antisymm hp.1.2.2.2 hp2.2.2.1)⟩
  have hvc : Continuous (b0vC n Λ) := by
    unfold b0vC
    exact continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)
  have hclosed1 : IsClosed {p : ℝ × ℝ | p.2 ≤ b0vC n Λ p.1} :=
    isClosed_le continuous_snd (hvc.comp continuous_fst)
  have hclosed2 : IsClosed {p : ℝ × ℝ | b0vC n Λ p.1 ≤ p.2} :=
    isClosed_le (hvc.comp continuous_fst) continuous_snd
  have hsep1 : ∀ p ∈ A, p ∉ RII → p ∉ closure RII := by
    intro p hp hnot hcl
    have hlo := closure_minimal (fun q (hq : q ∈ RII) => hq.2.2.1) hclosed2 hcl
    exact hnot ⟨hp.1.1,hp.1.2.1,hlo,
      hp.1.2.2.2.trans_lt (b0vC_neg n hΛ hp.1.2.1)⟩
  have hsep2 : ∀ p ∈ RII, p ∉ A → p ∉ closure A := by
    intro p hp hnot hcl
    have hup := closure_minimal (fun q (hq : q ∈ A) => hq.1.2.2.2) hclosed1 hcl
    have hlt := (hcurve p.1 ⟨hp.1,hp.2.1⟩).trans_le hp.2.2.1
    exact hnot ⟨⟨hp.1,hp.2.1,hlt.le,hup⟩,hlt⟩
  obtain ⟨Y,hY,hYs⟩ := b0Sol_smoothGlue_of_waveData (uniqueDiffOn_Ico uIn 0)
    hdA hd2 hXA hX2 (fun p hp => hr1 p hp.1 hp.2) hr2
    hmapA hmap2 (fun u hu => (hspeed u hu).1.hasDerivWithinAt)
    (fun u hu => (hspeed u hu).2.ne') hmatchA hwave1 hwave2 hcommon hsep1 hsep2
  obtain ⟨_,hjets⟩ := b0Sol_allJets_of_waveData (uniqueDiffOn_Ico uIn 0)
    hdA hd2 hXA hX2 (fun p hp => hr1 p hp.1 hp.2) hr2
    hmapA hmap2 (fun u hu => (hspeed u hu).1.hasDerivWithinAt)
    (fun u hu => (hspeed u hu).2.ne') hmatchA hwave1 hwave2
  let X : Fin 3 → ℝ × ℝ → ℝ := fun i => RI.piecewise (X1 i) (X2 i)
  have he1 : ∀ i, EqOn (X i) (X1 i) RI := fun i p hp => piecewise_eq_of_mem _ _ _ hp
  have he2 : ∀ i, EqOn (X i) (X2 i) RII := by
    intro i p hp
    by_cases hp1 : p ∈ RI
    · have hu : p.1 ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
      have heP : p = (p.1,b0vC n Λ p.1) :=
        Prod.ext rfl (le_antisymm hp1.2.2.2 hp.2.2.1)
      rw [he1 i hp1,heP]
      exact (hmatch i p.1 hu).1
    · exact piecewise_eq_of_notMem _ _ _ hp1
  have hD : RI ∪ RII = b0D uIn := regionI_union_regionII hΛ hcurve
  have hXY : ∀ i, EqOn (X i) (Y i) (A ∪ RII) := by
    intro i p hp
    rcases hp with hp | hp
    · exact (he1 i hp.1).trans ((hY i).1 hp).symm
    · exact (he2 i hp).trans ((hY i).2 hp).symm
  refine ⟨?_,X,fun i => ⟨he1 i,he2 i⟩,?_⟩
  · intro i u hu j
    rw [← iteratedFDerivWithin_subset inter_subset_left hdA.unique hd1.unique
      (hX1 i j) (hmapA hu)]
    exact hjets i u hu j
  · intro i k p hp
    by_cases hoff : p.1 < p.2
    · have hn : A ∪ RII ∈ 𝓝[b0D uIn] p := by
        filter_upwards [self_mem_nhdsWithin,
          (show ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < q.2 from
            (isOpen_lt continuous_fst continuous_snd).mem_nhds hoff).filter_mono
            nhdsWithin_le_nhds] with q hq hqOff
        rw [← hD] at hq
        rcases hq with hq | hq
        · exact Or.inl ⟨hq,hqOff⟩
        · exact Or.inr hq
      have hp' : p ∈ A ∪ RII := by
        have hh := hp
        rw [← hD] at hh
        rcases hh with hh | hh
        · exact Or.inl ⟨hh,hoff⟩
        · exact Or.inr hh
      exact (((hYs i k).congr (hXY i)) p hp').mono_of_mem_nhdsWithin hn
    · have he : p.1 = p.2 := le_antisymm hp.2.1 (not_lt.mp hoff)
      have hgap : p.2 < b0vC n Λ p.1 := by rw [← he]; exact hcurve p.1 ⟨hp.1,he ▸ hp.2.2⟩
      have hn : RI ∈ 𝓝[b0D uIn] p := by
        filter_upwards [self_mem_nhdsWithin,
          (show ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < b0vC n Λ q.1 from
            (isOpen_lt continuous_snd (hvc.comp continuous_fst)).mem_nhds hgap).filter_mono
            nhdsWithin_le_nhds] with q hq hqC
        exact ⟨hq.1,hq.2.1.trans_lt hq.2.2,hq.2.1,hqC.le⟩
      have hpI : p ∈ RI := ⟨hp.1,hp.2.1.trans_lt hp.2.2,hp.2.1,hgap.le⟩
      exact (((hX1 i k).congr (he1 i)) p hpI).mono_of_mem_nhdsWithin hn

end CriticalCollapse.B0ChainA
