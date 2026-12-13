module

public import CriticalCollapse.Proofs.Rho260.Trace
public import CriticalCollapse.Proofs.C3xH2_198.Root
public import CriticalCollapse.Proofs.Loc4Thm171.Main

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Core239 GtCt14 Loc4 Loc4b ReadyD179 Znorm186 ZClass Flat Loc4Tame157
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-MAIN#rho-extension, C3X-H2 clause (510): every solution with trace in the K ball
has the exact X_alpha norm bounded by L_2(K)+Z_2^*(K,K). -/
theorem scalarX_bound {Λ α δ K c : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hδ : 0 < δ) (hK : 1 ≤ K)
    (hF : F ∈ traceBall (α-1/2) δ K c)
    (hwidth : δ ≤ deltaH2 Λ α K) (hX : X ∈ classUJ Λ F 0 δ) :
    MemXAlpha α δ X.2.2 ∧
      xAlphaNorm α δ X.2.2 ≤ bigL2 Λ K + z2Star Λ α K K := by
  have hF2 : ContDiffOn ℝ 2 F (Icc 0 (0+δ)) := by simpa using hF.1.1
  have hFH : holderSemi1 (α-1/2) (Icc 0 (0+δ))
      (iteratedDerivWithin 2 F (Icc 0 (0+δ))) < ⊤ := by
    simpa only [zero_add] using Inv216.holderSemi1_lt_top hF.1.2
  have hκ := (traceBall_admissible (Λ := Λ) (by linarith : 0 ≤ K) hF).1
  have hη : etaJ 0 δ α 2 F ≤ K :=
    (Inv216.etaJ_le_holderSemi hF.1.2).trans
      ((le_add_of_nonneg_left ckNorm_nonneg).trans hF.2.2)
  have hC0 : 0 ≤ z2Star Λ α K K := by
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    have hα1 : 0 < 1-α := by linarith [hα.2]
    have hCA : 0 ≤ cA α := by unfold cA; positivity
    have hl := (smallL2_pos Λ K).le
    unfold z2Star
    positivity
  obtain ⟨Y,hYb,hY,hZ,huniq⟩ := C3xH2_198.c3xH2_exists_bounded
    hΛ hα.1 hα.2 hδ hF2 hFH hK hκ hη hwidth
  have hclass := C3xH2_198.c3xH2_classes
    hΛ hα.1 hα.2 hδ hF2 hFH hK hκ hη hwidth hX
  have htop := C3xH2_198.c3xH2_solutionBound
    hΛ hα.1 hα.2 hδ hF2 hFH hK hκ hη hwidth hX
  have hM := (traceBall_admissible (Λ := Λ) (by linarith : 0 ≤ K) hF).2
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ K))⁻¹ := by
    unfold deltaH2 at hwidth
    exact le_min (hwidth.trans (min_le_left _ _))
      (hwidth.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hlow := Loc4Inv163.lowOrder_of_ball hδ hΛ hF2 hM hdB hYb
  have hCKY : fieldCkNorm 2 (deltaJ 0 δ) Y.2.2 ≤ bigL2 Λ K := by
    apply Loc4Inv163.ckNorm_le (k := 2) (isCompact_deltaJ 0 δ)
      (uniqueDiffOn_deltaJ 0 hδ) hY.2.2.1 (by unfold bigL2 bigM2; positivity)
    intro n hn
    exact (hlow.2.2 n hn).trans (by unfold bigL2; linarith)
  have he := (huniq X hX).2.2
  have hCK : fieldCkNorm 2 (deltaJ 0 δ) X.2.2 ≤ bigL2 Λ K := by
    rw [Loc4Thm171.fieldCkNorm_congr he 2]
    exact hCKY
  have hsemi : fieldCombinedSemi 2 (α-1/2) α (deltaJ 0 δ) X.2.2 ≤ z2Star Λ α K K :=
    (fieldSemis_le_zTop (uniqueDiffOn_deltaJ 0 hδ) hX.2.2.1 hC0
      ((le_add_self : zTop 2 α (deltaJ 0 δ) X.2.2 ≤ zTwo α (deltaJ 0 δ) X).trans htop)).2.2
  refine ⟨?_,add_le_add hCK hsemi⟩
  exact ⟨hα.1,hα.2,hδ,hclass.2.2.1,hclass.2.2.2.1,hclass.2.2.2.2.1,hclass.2.2.2.2.2⟩

/-- Graph node GT-CT-MAIN#rho-extension: on every
positive initial centre subtriangle the trace and scalar retain the same uniform bounds. -/
theorem scalarX_restrict {Λ α a δ K c : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (haδ : a ≤ δ) (hK : 1 ≤ K)
    (hF : F ∈ traceBall (α-1/2) δ K c)
    (hwidth : δ ≤ deltaH2 Λ α K) (hX : X ∈ classUJ Λ F 0 δ) :
    F ∈ traceBall (α-1/2) a K c ∧ MemXAlpha α a X.2.2 ∧
      xAlphaNorm α a X.2.2 ≤ bigL2 Λ K + z2Star Λ α K K := by
  have hδ : 0 < δ := ha.trans_le haδ
  have hFa := traceBall_restrict ha haδ hF
  have hXa := SmallSet2.Unique.gtCt14Uniqueness_restrictClass hδ ha
    (show deltaJ 0 a ⊆ deltaJ 0 δ from fun p hp =>
      ⟨hp.1,by linarith [hp.2.1],hp.2.2.1,by linarith [hp.2.2.2]⟩) hX
  exact ⟨hFa,scalarX_bound hΛ hα ha hK hFa (haδ.trans hwidth) hXa⟩

end CriticalCollapse.Rho260
