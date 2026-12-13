module

public import CriticalCollapse.Proofs.BnChainC.CompactBounds
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC

open Set

/-- Graph nodes BNCD-THM and BNC-D (BNCD-CLOSE §3.2, §3.6):
the positive separation of the first/second-strip interface from the
corner has a positive common minimum on compact J. A near-centre
width no larger than this minimum leaves both later pieces entirely
within the range of the off-centre estimates. -/
theorem bncdThm_late_piece_width {J : Set ℝ} {c s : ℝ → ℝ}
    {P : Fin 6 → ℝ → Set (ℝ × ℝ)} (hJ : IsCompact J)
    (hc : ContinuousOn c J) (hs : ContinuousOn s J)
    (hsc : ∀ ε ∈ J, c ε < s ε)
    (hLate : ∀ i : Fin 6, 4 ≤ i.val → ∀ ε ∈ J, ∀ p ∈ P i ε,
      p.1 ≤ c ε ∧ s ε ≤ p.2) :
    ∃ δ > 0, ∀ i : Fin 6, 4 ≤ i.val → ∀ ε ∈ J, ∀ p ∈ P i ε,
      δ ≤ p.2 - p.1 := by
  rcases J.eq_empty_or_nonempty with hEmpty | hNonempty
  · subst J
    exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨ε₀,hε₀,hMin⟩ := hJ.exists_isMinOn hNonempty (hs.sub hc)
  refine ⟨s ε₀-c ε₀,sub_pos.mpr (hsc ε₀ hε₀),?_⟩
  intro i hi ε hε p hp
  obtain ⟨hu,hv⟩ := hLate i hi ε hε p hp
  exact (hMin hε).trans (sub_le_sub hv hu)

/-- Graph nodes BNCD-THM and BNC-D (BNCD-CLOSE §1.3 and §3.8):
assemble bounds separately under the two source qualifications. The
first four bounds depend only on the Region I/first-strip rows. The
global constant may depend on H5 and H6. The selected width gives the
third-log-lapse repair on the entire second-strip and exterior pieces,
including their boundaries. This is the finite assembly from
already-transferred analytic rows on the closed pieces. -/
theorem bncdThm_qualified_piece_assembly
    {J : Set ℝ} {c s : ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {P : Fin 6 → ℝ → Set (ℝ × ℝ)} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    {H5 H6 : Prop}
    (hJ : IsCompact J) (hc : ContinuousOn c J) (hs : ContinuousOn s J)
    (hsc : ∀ ε ∈ J, c ε < s ε)
    (hLate : ∀ i : Fin 6, 4 ≤ i.val → ∀ ε ∈ J, ∀ p ∈ P i ε,
      p.1 ≤ c ε ∧ s ε ≤ p.2)
    (hRadius : ∃ m > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p)
    (hFirst : ∀ i : Fin 6, i.val < 4 → ∀ δ > 0, ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ P i ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧ |φ ε p| ≤ M ∧
      (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ M) ∧
      (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ M) ∧
        (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ M)))
    (hLast : H5 → H6 → ∀ i : Fin 6, 4 ≤ i.val → ∀ δ > 0, ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ P i ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧ |φ ε p| ≤ M ∧
      (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ M) ∧
      (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ M) ∧
        (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ M))) :
    ∃ δ > 0, (∃ m > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        (δ ≤ p.2-p.1 → m*δ ≤ r ε p)) ∧
    (∃ C > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ J, ∀ p ∈ P i ε,
      C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
      (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) ∧
      (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
        (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ C))) ∧
    (H5 → H6 → ∃ C > 0, ∀ i : Fin 6, ∀ ε ∈ J, ∀ p ∈ P i ε,
      C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
      (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) ∧
      (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
        (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ C)) ∧
      (4 ≤ i.val → |((partialV (P i ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ C)) := by
  classical
  obtain ⟨δ,hδ,hδLate⟩ := bncdThm_late_piece_width hJ hc hs hsc hLate
  obtain ⟨m,hm,radial⟩ := hRadius
  have hradius : ∀ ε ∈ J, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        (δ ≤ p.2-p.1 → m*δ ≤ r ε p) := by
    intro ε hε p hp
    obtain ⟨hv,hr⟩ := radial ε hε p hp
    exact ⟨hv,hr,fun hd => (mul_le_mul_of_nonneg_left hd hm.le).trans hr⟩
  let rows (i : Fin 6) (M : ℝ) := ∀ ε ∈ J, ∀ p ∈ P i ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧ |φ ε p| ≤ M ∧
      (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ M) ∧
      (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ M) ∧
        (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ M))
  have increase (i : Fin 6) {M C : ℝ} (hM : 0 < M) (hC : 0 < C) (hMC : M ≤ C)
      (h : rows i M) : rows i C := by
    intro ε hε p hp
    obtain ⟨hΩlo,hΩhi,hr0,hrhi,hφ,hfirst,hhigh⟩ := h ε hε p hp
    refine ⟨((inv_le_inv₀ hC hM).mpr hMC).trans hΩlo,hΩhi.trans hMC,
      hr0,hrhi.trans hMC,hφ.trans hMC,fun f hf => (hfirst f hf).trans hMC,?_⟩
    intro haway f hf
    obtain ⟨hv,hu⟩ := hhigh haway f hf
    exact ⟨fun k hk => (hv k hk).trans hMC,fun k hk => (hu k hk).trans hMC⟩
  have collect (I : Finset (Fin 6)) (suppliers : ∀ i ∈ I, ∃ M > 0, rows i M) :
      ∃ C > 0, ∀ i ∈ I, rows i C := by
    have extend (i : Fin 6) : ∃ M > 0, i ∈ I → rows i M := by
      by_cases hi : i ∈ I
      · obtain ⟨M,hM,h⟩ := suppliers i hi
        exact ⟨M,hM,fun _ => h⟩
      · exact ⟨1,zero_lt_one,fun h => (hi h).elim⟩
    choose M hM bounds using extend
    let C := 1 + ∑ i ∈ I, M i
    have hC : 0 < C := by
      dsimp [C]
      linarith [Finset.sum_nonneg (fun i (_ : i ∈ I) => (hM i).le)]
    refine ⟨C,hC,?_⟩
    intro i hi
    have hMC : M i ≤ C := by
      dsimp [C]
      linarith [Finset.single_le_sum (fun j (_ : j ∈ I) => (hM j).le) hi]
    exact increase i (hM i) hC hMC (bounds i hi)
  let first := Finset.univ.filter (fun i : Fin 6 => i.val < 4)
  obtain ⟨C,hC,firstRows⟩ := collect first (fun i hi => hFirst i (Finset.mem_filter.mp hi).2 δ hδ)
  refine ⟨δ,hδ,⟨m,hm,hradius⟩,⟨C,hC,?_⟩,?_⟩
  · exact fun i hi => firstRows i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
  · intro h5 h6
    obtain ⟨K,hK,allRows⟩ := collect Finset.univ (fun i _ => by
      by_cases hi : i.val < 4
      · exact ⟨C,hC,firstRows i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)⟩
      · exact hLast h5 h6 i (Nat.le_of_not_gt hi) δ hδ)
    refine ⟨K,hK,?_⟩
    intro i ε hε p hp
    obtain ⟨hΩlo,hΩhi,hr0,hrhi,hφ,hfirst,hhigh⟩ :=
      allRows i (Finset.mem_univ i) ε hε p hp
    refine ⟨hΩlo,hΩhi,hr0,hrhi,hφ,hfirst,hhigh,?_⟩
    intro hi
    exact (hhigh (hδLate i hi ε hε p hp) _ (by simp)).1 3 le_rfl


private theorem first_lapse_bound {Λ C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hΩ : Ω p ≤ C)
    (hw : |partialU D (fun q => Real.log (Ω q)) p| +
      |partialV D (fun q => Real.log (Ω q)) p| ≤ C) :
    |partialU D Ω p| + |partialV D Ω p| ≤ C ^ 2 := by
  have hpos := hs.2.2.2.2.2.1 p hp
  have hdiff := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hu := GT03.partialU_log (hs.2.1 p hp) hdiff hpos.ne'
  have hv := GT03.partialV_log (hs.2.1 p hp) hdiff hpos.ne'
  calc
    _ = Ω p * (|partialU D (fun q => Real.log (Ω q)) p| +
      |partialV D (fun q => Real.log (Ω q)) p|) := by
      simp only [hu,hv,abs_mul,abs_inv,abs_of_pos hpos,← mul_add,← mul_assoc,
        mul_inv_cancel₀ hpos.ne',one_mul]
    _ ≤ C * C := mul_le_mul hΩ hw (by positivity) hC
    _ = C ^ 2 := (pow_two C).symm

/-- Graph node BNC-D (BNCD-CLOSE §3.8): the full qualified six-piece conclusion
supplies the early-region display, the later third-log-lapse repair
and the global pure and mixed estimates. The squared-lapse first
derivatives on the whole closed pieces follow from the log-lapse
bounds, and BN-01 gives the compact-parameter weights. -/
theorem bncD_of_bncdThm
    {Λ εa εb : ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {P : Fin 6 → ℝ → Set (ℝ × ℝ)} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    {H5 H6 : Prop}
    (hεa : 0 < εa)
    (hS : ∀ i ε, ε ∈ Icc εa εb → IsDoubleNullSolution 3 Λ (P i ε) (Ω ε) (r ε) (φ ε))
    (hBncdThm :
      ∃ δ > 0, (∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
        m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
          (δ ≤ p.2-p.1 → m*δ ≤ r ε p)) ∧
      (∃ C > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb, ∀ p ∈ P i ε,
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
          |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) ∧
        (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
          (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ C))) ∧
      (H5 → H6 → ∃ C > 0, ∀ i : Fin 6, ∀ ε ∈ Icc εa εb, ∀ p ∈ P i ε,
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
          |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) ∧
        (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
          (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ C)) ∧
        (4 ≤ i.val → |((partialV (P i ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ C))) :
    (∃ δ > 0,
      (∃ C > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb, ∀ p ∈ P i ε,
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) ∧
        (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
          (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ C))) ∧
      (H5 → H6 → ∃ C > 0, ∀ i : Fin 6, ∀ ε ∈ Icc εa εb, ∀ p ∈ P i ε,
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        (∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) ∧
        (δ ≤ p.2-p.1 → ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
          (∀ k ≤ 2, |partialU (P i ε) ((partialV (P i ε))^[k] f) p| ≤ C)) ∧
        (4 ≤ i.val → |((partialV (P i ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ C))) ∧
    AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
    (∀ ε ∈ Icc εa εb, |Elem.uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
      ∀ U, |Elem.uEps ε| ≤ U →
        U⁻¹ ≤ (2 : ℝ)^(1/εa) ∧ U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa))) := by
  obtain ⟨δ,hδ,_,first,global⟩ := hBncdThm
  have firstRow {C : ℝ} (hC : 0 < C) (i : Fin 6) (ε : ℝ) (hε : ε ∈ Icc εa εb)
      (p : ℝ × ℝ) (hp : p ∈ P i ε) (hΩ : Ω ε p ≤ C)
      (hb : ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ C) :
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        |partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ max C (C^2) := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hb _ (by simp)).trans (le_max_left _ _)
    · exact (hb _ (by simp)).trans (le_max_left _ _)
    · exact (hb _ (by simp)).trans (le_max_left _ _)
    · exact (first_lapse_bound hC.le (hS i ε hε) hp hΩ (hb _ (by simp))).trans
        (le_max_right _ _)
  refine ⟨⟨δ,hδ,?_,?_⟩,(bncD_fixed_factors (εb := εb) hεa).1,?_⟩
  · obtain ⟨C,hC,rows⟩ := first
    refine ⟨max C (C^2),lt_max_of_lt_left hC,?_⟩
    intro i hi ε hε p hp
    obtain ⟨hlo,hΩ,hr0,hr,hφ,hfirst,hhigh⟩ := rows i hi ε hε p hp
    have hle : C ≤ max C (C ^ 2) := le_max_left _ _
    refine ⟨((inv_le_inv₀ (hC.trans_le hle) hC).mpr hle).trans hlo,
      hΩ.trans hle,hr0,hr.trans hle,hφ.trans hle,firstRow hC i ε hε p hp hΩ hfirst,?_⟩
    intro haway f hf
    obtain ⟨hv,hu⟩ := hhigh haway f hf
    exact ⟨fun k hk => (hv k hk).trans (le_max_left _ _),
      fun k hk => (hu k hk).trans (le_max_left _ _)⟩
  · intro h5 h6
    obtain ⟨C,hC,rows⟩ := global h5 h6
    refine ⟨max C (C^2),lt_max_of_lt_left hC,?_⟩
    intro i ε hε p hp
    obtain ⟨hlo,hΩ,hr0,hr,hφ,hfirst,hhigh,hrepair⟩ := rows i ε hε p hp
    have hle : C ≤ max C (C ^ 2) := le_max_left _ _
    refine ⟨((inv_le_inv₀ (hC.trans_le hle) hC).mpr hle).trans hlo,
      hΩ.trans hle,hr0,hr.trans hle,hφ.trans hle,firstRow hC i ε hε p hp hΩ hfirst,
      ?_,fun hi => (hrepair hi).trans hle⟩
    intro haway f hf
    obtain ⟨hv,hu⟩ := hhigh haway f hf
    exact ⟨fun k hk => (hv k hk).trans (le_max_left _ _),
      fun k hk => (hu k hk).trans (le_max_left _ _)⟩
  · intro ε hε
    obtain ⟨h20,hhalf⟩ := (bncD_fixed_factors hεa).2 ε hε
    refine ⟨h20,fun U hU => ⟨?_,hhalf U hU⟩⟩
    obtain ⟨hpositive,hcutoff⟩ := Elem.bn01_lower_bound (e2 := εb) hεa
    have hL := (hcutoff ε hε).trans hU
    calc
      U⁻¹ ≤ ((2 : ℝ)^(-(1/εa)))⁻¹ := (inv_le_inv₀ (hpositive.trans_le hL) hpositive).mpr hL
      _ = (2 : ℝ)^(1/εa) := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),inv_inv]

end CriticalCollapse.BnChainC
