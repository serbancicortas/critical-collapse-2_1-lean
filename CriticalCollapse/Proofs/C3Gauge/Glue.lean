module

public import CriticalCollapse.Proofs.ZClass.Basic

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set

/-- Graph node GT-CT-GLUE: two overlapping
intervals have a common point between any point of the first and any point of the second. -/
lemma gtCtGlue_bridge {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hov : (I ∩ J).Nonempty) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) (hxy : x ≤ y) :
    ∃ z ∈ I ∩ J, x ≤ z ∧ z ≤ y := by
  obtain ⟨t, htI, htJ⟩ := hov
  by_cases htx : t ≤ x
  · exact ⟨x, ⟨hx, hJ.out htJ hy ⟨htx, hxy⟩⟩, le_rfl, hxy⟩
  by_cases hyt : y ≤ t
  · exact ⟨y, ⟨hI.out hx htI ⟨hxy, hyt⟩, hy⟩, hxy, le_rfl⟩
  exact ⟨t, ⟨htI, htJ⟩, le_of_not_ge htx, le_of_not_ge hyt⟩

/-- Graph node GT-CT-GLUE, cross-piece estimate:
the sum of the two Hölder constants bounds every cross pair, with coefficient one. -/
lemma gtCtGlue_cross {β A B : ℝ} (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hov : (I ∩ J).Nonempty) {F : ℝ → ℝ}
    (hFI : ∀ x ∈ I, ∀ y ∈ I, |F x - F y| ≤ A * |x-y| ^ β)
    (hFJ : ∀ x ∈ J, ∀ y ∈ J, |F x - F y| ≤ B * |x-y| ^ β)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    |F x - F y| ≤ (A+B) * |x-y| ^ β := by
  have ordered : ∀ {I J : Set ℝ} {A B x y : ℝ}, I.OrdConnected → J.OrdConnected →
      (I ∩ J).Nonempty → 0 ≤ A → 0 ≤ B → x ∈ I → y ∈ J → x ≤ y →
      (∀ x ∈ I, ∀ y ∈ I, |F x - F y| ≤ A * |x-y| ^ β) →
      (∀ x ∈ J, ∀ y ∈ J, |F x - F y| ≤ B * |x-y| ^ β) →
      |F x - F y| ≤ (A+B) * |x-y| ^ β := by
    intro I J A B x y hI hJ hov hA hB hx hy hxy hFI hFJ
    obtain ⟨z, hz, hxz, hzy⟩ := gtCtGlue_bridge hI hJ hov hx hy hxy
    have hxzy : |x-z| ≤ |x-y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hzyx : |z-y| ≤ |x-y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    calc
      |F x - F y| ≤ |F x - F z| + |F z - F y| := abs_sub_le _ _ _
      _ ≤ A * |x-z| ^ β + B * |z-y| ^ β := add_le_add (hFI x hx z hz.1) (hFJ z hz.2 y hy)
      _ ≤ A * |x-y| ^ β + B * |x-y| ^ β := add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxzy hβ) hA)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzyx hβ) hB)
      _ = (A+B) * |x-y| ^ β := by ring
  rcases le_total x y with hxy | hyx
  · exact ordered hI hJ hov hA hB hx hy hxy hFI hFJ
  · have hov' : (J ∩ I).Nonempty := by simpa [inter_comm] using hov
    simpa [abs_sub_comm, add_comm] using ordered hJ hI hov' hB hA hy hx hyx hFJ hFI

/-- Graph node GT-CT-GLUE, clause B: the
Hölder seminorm on a union of overlapping intervals is at most the sum of
the piece seminorms, with constant one. This applies in particular to F″. -/
theorem gtCtGlue_holderSemi1 {β : ℝ} (hβ : 0 ≤ β) {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hov : (I ∩ J).Nonempty)
    {F : ℝ → ℝ} (hFI : ZClass.holderSemi1 β I F < ⊤)
    (hFJ : ZClass.holderSemi1 β J F < ⊤) :
    ZClass.holderSemi1 β (I ∪ J) F ≤
      ZClass.holderSemi1 β I F + ZClass.holderSemi1 β J F := by
  let A := (ZClass.holderSemi1 β I F).toReal
  let B := (ZClass.holderSemi1 β J F).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hi : ∀ {x y : ℝ}, x ∈ I → y ∈ I → |F x - F y| ≤ A * |x-y| ^ β :=
    fun hx hy => ZClass.abs_sub_le_holderSemi1 hFI.ne hx hy
  have hj : ∀ {x y : ℝ}, x ∈ J → y ∈ J → |F x - F y| ≤ B * |x-y| ^ β :=
    fun hx hy => ZClass.abs_sub_le_holderSemi1 hFJ.ne hx hy
  have hb : ∀ x ∈ I ∪ J, ∀ y ∈ I ∪ J,
      |F x - F y| ≤ (A+B) * |x-y| ^ β := by
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hi hx hy).trans (mul_le_mul_of_nonneg_right (show A ≤ A+B from le_add_of_nonneg_right hB) (Real.rpow_nonneg (abs_nonneg _) _))
    · exact gtCtGlue_cross hβ hA hB hI hJ hov (fun _ hx _ hy => hi hx hy)
        (fun _ hx _ hy => hj hx hy) hx hy
    · have hov' : (J ∩ I).Nonempty := by simpa [inter_comm] using hov
      simpa [add_comm] using gtCtGlue_cross hβ hB hA hJ hI hov'
        (fun _ hx _ hy => hj hx hy) (fun _ hx _ hy => hi hx hy) hx hy
    · exact (hj hx hy).trans (mul_le_mul_of_nonneg_right (show B ≤ A+B from le_add_of_nonneg_left hA) (Real.rpow_nonneg (abs_nonneg _) _))
  have he : ENNReal.ofReal (A+B) = ZClass.holderSemi1 β I F + ZClass.holderSemi1 β J F :=
    ZClass.ofReal_toReal_add_le hFI.ne hFJ.ne
  rw [← he]
  unfold ZClass.holderSemi1
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) β)).mpr (hb x hx y hy)

/-- Graph node GT-CT-GLUE, clause B: finite
piece seminorms give a finite seminorm on their overlapping union. -/
theorem gtCtGlue_finite {β : ℝ} (hβ : 0 ≤ β) {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hov : (I ∩ J).Nonempty)
    {F : ℝ → ℝ} (hFI : ZClass.holderSemi1 β I F < ⊤)
    (hFJ : ZClass.holderSemi1 β J F < ⊤) :
    ZClass.holderSemi1 β (I ∪ J) F < ⊤ :=
  (gtCtGlue_holderSemi1 hβ hI hJ hov hFI hFJ).trans_lt (ENNReal.add_lt_top.mpr ⟨hFI, hFJ⟩)

/-- Graph node GT-CT-GLUE, interval geometry:
the union of two overlapping intervals is again an interval. -/
lemma gtCtGlue_intervalUnion {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hov : (I ∩ J).Nonempty) : (I ∪ J).OrdConnected := by
  obtain ⟨t,htI,htJ⟩ := hov
  refine ⟨?_⟩
  intro x hx y hy z hz
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (hI.out hx hy hz)
  · by_cases hzt : z ≤ t
    · exact Or.inl (hI.out hx htI ⟨hz.1,hzt⟩)
    · exact Or.inr (hJ.out htJ hy ⟨le_of_not_ge hzt,hz.2⟩)
  · by_cases hzt : z ≤ t
    · exact Or.inr (hJ.out hx htJ ⟨hz.1,hzt⟩)
    · exact Or.inl (hI.out htI hy ⟨le_of_not_ge hzt,hz.2⟩)
  · exact Or.inr (hJ.out hx hy hz)

/-- Graph node GT-CT-GLUE, clause B: for
three successively overlapping intervals the sum of the piece seminorms
bounds the union seminorm, still with coefficient one. -/
theorem gtCtGlue_three {β : ℝ} (hβ : 0 ≤ β) {I J K : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hK : K.OrdConnected)
    (hov : (I ∩ J).Nonempty) (hovK : ((I ∪ J) ∩ K).Nonempty)
    {F : ℝ → ℝ} (hFI : ZClass.holderSemi1 β I F < ⊤)
    (hFJ : ZClass.holderSemi1 β J F < ⊤) (hFK : ZClass.holderSemi1 β K F < ⊤) :
    ZClass.holderSemi1 β (I ∪ J ∪ K) F ≤
      ZClass.holderSemi1 β I F + ZClass.holderSemi1 β J F + ZClass.holderSemi1 β K F := by
  exact (gtCtGlue_holderSemi1 hβ (gtCtGlue_intervalUnion hI hJ hov) hK hovK
    (gtCtGlue_finite hβ hI hJ hov hFI hFJ) hFK).trans
      (add_le_add (gtCtGlue_holderSemi1 hβ hI hJ hov hFI hFJ) le_rfl)

end CriticalCollapse.C3Gauge
