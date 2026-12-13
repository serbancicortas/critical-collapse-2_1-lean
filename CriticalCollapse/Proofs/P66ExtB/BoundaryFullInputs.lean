module

public import CriticalCollapse.Proofs.P66ExtB.BoundaryUniform
public import CriticalCollapse.Proofs.P66ExtB.Coordinates
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Model.HasTrappedCircle

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-B (P66-CLOSE §5.2): agreement of values along the
seam identifies the tangential frozen derivatives, even when the two
closed transverse intervals and the two fields differ. -/
theorem seam_partialU_eq {a b lo W : ℝ} (hab : a < b) (hb : b < 0)
    (hlo : lo < 0) (hW : 0 < W) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc lo 0))
    (hg : ContDiffOn ℝ 1 g (Ico a 0 ×ˢ Icc 0 W))
    (hfg : ∀ u ∈ Icc a b, g (u,0) = f (u,0)) :
    ∀ u ∈ Icc a b,
      partialU (Icc a b ×ˢ Icc lo 0) f (u,0) =
        partialU (Ico a 0 ×ˢ Icc 0 W) g (u,0) := by
  intro u hu
  have hsub : Icc a b ⊆ Ico a (0 : ℝ) :=
    fun v hv => ⟨hv.1,hv.2.trans_lt hb⟩
  have hdF := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
    (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)
    (hf.differentiableOn (by norm_num) (u,0) ⟨hu,hlo.le,le_rfl⟩)
  have hdG := (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
    (show (0 : ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.le⟩)
    (hg.differentiableOn (by norm_num) (u,0) ⟨hsub hu,le_rfl,hW.le⟩)).mono hsub
  have hdG' : HasDerivWithinAt (fun v => f (v,0))
      (partialU (Ico a 0 ×ˢ Icc 0 W) g (u,0)) (Icc a b) u :=
    hdG.congr_of_mem (fun v hv => (hfg v hv).symm) hu
  exact (hdF.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
    (hdG'.derivWithin (uniqueDiffOn_Icc hab u hu))

/-- Graph node P66-B (P66-CLOSE §5.2; TeX L.2748-2754): derive every
B1/B3 asymptotic and comparison from the complete background exterior
conclusion E1-E4 and the complete six-family C0-minus conclusion.
Both solutions use their own frozen domains. The source outgoing data
are retained for all three fields, and the chart sends zero to zero.
The uniform threshold is chosen before every cone, epsilon and field.
This is a conditional actual-data reduction: the predecessor exports
and the coordinate/data identification must still be instantiated. -/
theorem p66B_from_full_background_and_c0 {CH CD q α κ η : ℝ}
    (hCD : 0 ≤ CD) (hq : -1 < q) (hηq : η ≤ 1-q) (hηα : η ≤ 2-α) :
    ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ a b lo loε W ε Λ : ℝ, a < b → b < 0 → |a| ≤ U →
      lo < 0 → loε < 0 → 0 < W → 0 < ε → ε ≤ 1 →
    ∀ (Sminus : Set (ℝ × ℝ)) (Ω2 r φ Ω2E rE φE Ωε rε φε : ℝ × ℝ → ℝ)
      (V : ℝ → ℝ) (shift : ℝ),
    let Q := Icc a b ×ˢ Icc lo 0
    let Qε := Icc a b ×ˢ Icc loε 0
    let RExt := Ico a 0 ×ˢ Icc 0 W
    let lΩ := fun p => Real.log (Ω2 p)
    let lΩE := fun p => Real.log (Ω2E p)
    Q ⊆ Sminus → IsDoubleNullSolution 3 Λ Sminus Ω2 r φ →
    IsDoubleNullSolution 3 Λ Qε Ωε rε φε → V 0 = 0 →
    (∀ w ∈ Icc loε 0,
      φε (b,w) = (1-ε)*φ (b,V w) ∧
      Real.log (Ωε (b,w)) = shift+Real.log (Ω2 (b,V w)) ∧
      rε (b,w) = r (b,V w)) →
    ∀ (_hMainExterior :
IsDoubleNullSolution 3 Λ RExt Ω2E rE φE ∧
ContDiffOn ℝ (3 - 1 : ℕ) (partialU RExt (partialV RExt φE)) RExt ∧
ContDiffOn ℝ (3 - 1 : ℕ) (partialU RExt (partialV RExt lΩE)) RExt ∧
ContDiffOn ℝ 3 (partialU RExt (partialV RExt rE)) RExt ∧
(∀ u ∈ Ico a 0,
  Ω2E (u, 0) = Ω2 (u, 0) ∧ rE (u, 0) = r (u, 0) ∧ φE (u, 0) = φ (u, 0) ∧
  (∀ j : ℕ, j ≤ 3 →
    ((partialV RExt)^[j] φE) (u, 0) = ((partialV Sminus)^[j] φ) (u, 0)) ∧
  (∀ j : ℕ, j ≤ 3 →
    ((partialV RExt)^[j] lΩE) (u, 0) = ((partialV Sminus)^[j] lΩ) (u, 0)) ∧
  (∀ i : ℕ, i ≤ 3 + 1 →
    ((partialV RExt)^[i] rE) (u, 0) = ((partialV Sminus)^[i] r) (u, 0))) ∧
(∀ p ∈ RExt,
  CH⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ CH * |Real.log (-p.1)| ∧
  CH⁻¹ * |p.1|⁻¹ ≤ |partialU RExt φE p| ∧ |partialU RExt φE p| ≤ CH * |p.1|⁻¹ ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    |((partialV RExt)^[j] φE) p| ≤ CH * |p.1| ^ ((j : ℝ) * (q + 1))) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt φE))) p| ≤
      CH * |p.1| ^ ((j : ℝ) * (q + 1) - 1)) ∧
  |rE p - -p.1 / 2| ≤ CH * |p.1| ^ (q + 2) ∧
  |partialU RExt rE p + 1 / 2| ≤ CH * |p.1| ^ (q + 1) ∧
  |partialV RExt rE p - κ / 2 * |p.1| ^ (q + 2)| ≤
    CH * (|κ / 2 * |p.1| ^ (q + 2)| * |p.1| ^ (2 - α)) ∧
  (∀ i : ℕ, i ≤ 3 + 1 →
    |((partialV RExt)^[i] rE) p| ≤ CH * |p.1| ^ ((i : ℝ) * (q + 1) + 1)) ∧
  |partialU RExt rE p| ≤ CH ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
    |((partialV RExt)^[i - 1] (partialU RExt (partialV RExt rE))) p| ≤
      CH * |p.1| ^ ((i : ℝ) * (q + 1))) ∧
  CH⁻¹ * |p.1| ^ (q) ≤ Ω2E p ∧ Ω2E p ≤ CH * |p.1| ^ (q) ∧
  |partialU RExt Ω2E p| ≤ CH * |p.1| ^ (q - 1) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    |((partialV RExt)^[j] lΩE) p| ≤ CH * |p.1| ^ ((j : ℝ) * (q + 1))) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt lΩE))) p| ≤
      CH * |p.1| ^ ((j : ℝ) * (q + 1) - 1))) ∧
(∀ p ∈ RExt, 0 < partialV RExt rE p) ∧
¬ HasTrappedCircle RExt rE),
    ∀ (_hC0Minus : ∀ u ∈ Icc a b,
      (∀ i ≤ 2,
        |((radialV Qε rε)^[i] (Gt36.bondiGamma Qε Ωε rε)) (u,0)-
          ((radialV Q r)^[i] (Gt36.bondiGamma Q Ω2 r)) (u,0)| ≤
          CD*ε*|u|^(-2-(i : ℝ)-η)) ∧
      |Gt36.bondiGammabar Qε rε (u,0)-Gt36.bondiGammabar Q r (u,0)| ≤
        CD*ε*|u|^(2-η) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((radialV Qε rε)^[j] (Gt36.bondiGammabar Qε rε)) (u,0)-
          ((radialV Q r)^[j] (Gt36.bondiGammabar Q r)) (u,0)| ≤
          CD*ε*|u|^(-(j : ℝ)-η)) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((radialV Qε rε)^[j] φε) (u,0)-(1-ε)*((radialV Q r)^[j] φ) (u,0)| ≤
          CD*ε*|u|^(-(j : ℝ)-η)) ∧
      |partialU Qε φε (u,0)-(1-ε)*partialU Q φ (u,0)| ≤
        CD*ε*|u|^(1-α-η) ∧
      |radialV Qε rε (partialU Qε φε) (u,0)-
        (1-ε)*radialV Q r (partialU Q φ) (u,0)| ≤ CD*ε*|u|^(-2-η)),
    ∀ u ∈ Icc a b,
      |partialU Qε φε (u,0)| ≤ (CH+CD)*|u|^(-1 : ℝ) ∧
      |rε (u,0)+u/2| ≤ (CH+CD)*|u|^(q+2) ∧
      |partialU Qε rε (u,0)+1/2| ≤ (CH+CD)*|u|^(q+1) ∧
      |u|/4 ≤ rε (u,0) ∧ rε (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU Qε rε (u,0) ∧ -partialU Qε rε (u,0) ≤ 3/4 := by
  obtain ⟨U,hU,hRadius⟩ := p66B_uniformRadius_from_traces (C := CH) hCD hq hηq
  refine ⟨U,hU,?_⟩
  intro a b lo loε W ε Λ hab hb haU hlo hloε hW he he1
    Sminus Ω2 r φ Ω2E rE φE Ωε rε φε V shift
  dsimp only
  intro hSub hBg hEps hV0 hOutgoing hMain hC0
  let Q := Icc a b ×ˢ Icc lo (0 : ℝ)
  let Qε := Icc a b ×ˢ Icc loε (0 : ℝ)
  let RExt := Ico a (0 : ℝ) ×ˢ Icc (0 : ℝ) W
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hlo)
  have hBgQ := Model2.isDoubleNullSolution_mono hBg hSub hQ
  obtain ⟨hExt,_,_,_,hMatch,hRows,_,_⟩ := hMain
  have hSubU : Icc a b ⊆ Ico a (0 : ℝ) := fun u hu => ⟨hu.1,hu.2.trans_lt hb⟩
  have hφeq := seam_partialU_eq hab hb hlo hW
    (hBgQ.2.2.2.2.1.of_le (by norm_num)) (hExt.2.2.2.2.1.of_le (by norm_num))
    (fun u hu => (hMatch u (hSubU hu)).2.2.1)
  have hreq := seam_partialU_eq hab hb hlo hW
    (hBgQ.2.2.2.1.of_le (by norm_num)) (hExt.2.2.2.1.of_le (by norm_num))
    (fun u hu => (hMatch u (hSubU hu)).2.1)
  have hTrace (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Q φ (u,0)| ≤ CH*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CH*|u|^(q+2) ∧
      |partialU Q r (u,0)+1/2| ≤ CH*|u|^(q+1) := by
    obtain ⟨_,_,_,hφ,_,_,hr,hru,_⟩ := hRows (u,0) ⟨hSubU hu,le_rfl,hW.le⟩
    refine ⟨?_,?_,?_⟩
    · rw [show partialU Q φ (u,0) = partialU RExt φE (u,0) from hφeq u hu,
        Real.rpow_neg_one]
      exact hφ
    · rw [← (hMatch u (hSubU hu)).2.1]
      simpa only [neg_div,sub_neg_eq_add] using hr
    · rw [hreq u hu]
      exact hru
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun u => rε (u,0)-r (u,0))
        (partialU Qε rε (u,0)-partialU Q r (u,0)) (Icc a b) u :=
    (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc loε 0 from ⟨hloε.le,le_rfl⟩)
      (hEps.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hloε.le,le_rfl⟩)).sub
    (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)
      (hBgQ.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hlo.le,le_rfl⟩))
  have hDiff (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Qε rε (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) := by
    have ht := (hC0 u hu).2.1
    simp only [Gt36.bondiGammabar] at ht
    have heq : -2*partialU Qε rε (u,0)-(-2*partialU Q r (u,0)) =
        -2*(partialU Qε rε (u,0)-partialU Q r (u,0)) := by ring
    rw [heq,abs_mul] at ht
    norm_num at ht
    nlinarith [abs_nonneg (partialU Qε rε (u,0)-partialU Q r (u,0))]
  have hEnd : rε (b,0) = r (b,0) := by
    simpa only [hV0] using (hOutgoing 0 ⟨hloε.le,le_rfl⟩).2.2
  have hRad := hRadius a b ε hb haU he.le he1
    (fun u => r (u,0)) (fun u => rε (u,0))
    (fun u => partialU Q r (u,0)) (fun u => partialU Qε rε (u,0))
    hd hEnd hDiff (fun u hu => (hTrace u hu).2)
  intro u hu
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    rw [abs_of_neg (hab.trans hb)] at haU
    linarith [hu.1,haU.trans hU.2]
  have hpower : |u|^(1-α-η) ≤ |u|^(-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hu1 (by linarith)
  have hDiffφ : |partialU Qε φε (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*|u|^(-1 : ℝ) := by
    calc
      _ ≤ CD*ε*|u|^(1-α-η) := (hC0 u hu).2.2.2.2.1
      _ ≤ CD*1*|u|^(-1 : ℝ) := by gcongr
      _ = _ := by ring
  have hBase : |(1-ε)*partialU Q φ (u,0)| ≤ CH*|u|^(-1 : ℝ) := by
    rw [abs_mul]
    have hεabs : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc
      _ ≤ 1*(CH*|u|^(-1 : ℝ)) := by gcongr; exact (hTrace u hu).1
      _ = _ := one_mul _
  have hTriangle := abs_add_le
    (partialU Qε φε (u,0)-(1-ε)*partialU Q φ (u,0)) ((1-ε)*partialU Q φ (u,0))
  rw [sub_add_cancel] at hTriangle
  exact ⟨by nlinarith,hRad u hu⟩

end CriticalCollapse.P66ExtB
