module

public import CriticalCollapse.Proofs.Ctr220.Defs
public import CriticalCollapse.Proofs.Inv216.Main

/-!
# GT-CT-MAIN#contraction: per-solution facts

For one `𝒰_J` solution `X = Σ(F)` of GT-CT-14 with `F ∈ 𝔅_F`: ball membership, the lower-order
bound `κ(X) ≤ 𝔨_K l_1 ≤ 2 C_A K + 1` (CTX-L1) and the
cone-radius facts of step 4'(2).
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set YClass GtCt14 Loc4 Loc4b ReadyD179 ZClass Znorm186 CtxSmall CtxSmall3
open scoped ENNReal

theorem holderSemi1_deriv_le {α δ K : ℝ} {F : ℝ → ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc 0 δ)) (hFK : ckNorm 2 δ F ≤ K) :
    holderSemi1 (α - 1 / 2) (Icc 0 (0 + δ)) (iteratedDerivWithin 1 F (Icc 0 (0 + δ))) ≤
      ENNReal.ofReal K := by
  unfold holderSemi1
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv =>
    iSup_le fun huv => ?_
  simp only [zero_add] at hu hv ⊢
  refine ENNReal.ofReal_le_ofReal ?_
  have hB : ∀ t ∈ Icc (0 : ℝ) δ, |iteratedDerivWithin (1 + 1) F (Icc 0 δ) t| ≤ K := fun t ht =>
    (abs_le_ckNorm hF le_rfl ht).trans hFK
  have h1 := abs_sub_iter_le hF hδ (j := 1) (B := K) (by norm_num) hB hu hv
  have hpos : 0 < |u - v| := abs_pos.2 (sub_ne_zero.2 huv)
  have hd1 : |u - v| ≤ 1 := by
    have : |u - v| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    linarith
  have hβ : 0 < α - 1 / 2 := by linarith [hα.1]
  have hle : |u - v| ≤ |u - v| ^ (α - 1 / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge hpos hd1 (by linarith [hα.2] : α - 1 / 2 ≤ 1)
    simpa using this
  have hpw : 0 < |u - v| ^ (α - 1 / 2) := Real.rpow_pos_of_pos hpos _
  rw [div_le_iff₀ hpw]
  have hK0 : 0 ≤ K := (ckNorm_nonneg).trans hFK
  calc _ ≤ K * |u - v| := h1
    _ ≤ K * |u - v| ^ (α - 1 / 2) := mul_le_mul_of_nonneg_left hle hK0

/-- Per-solution facts for step 4' of GT-CT-MAIN (see the file header). -/
theorem centre_facts {Λ α δ K : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ14 : δ ≤ delta14 (bigM2 Λ K))
    (hδM : δ ≤ 1 / bigM2 Λ K) (hK : 1 ≤ K)
    (hδL1 : δ ≤ deltaL1 α (max 4 (max |Λ| (K + 1))))
    (hF : MemC2Holder (α - 1 / 2) δ F)
    (hFK : ckNorm 2 δ F + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) ≤ K)
    {X : Triple} (hX : X ∈ classUJ Λ F 0 δ) :
    X ∈ gtCt14Ball Λ 0 δ F (bigM2 Λ K) ∧
    LowerOrderSizeBound Λ (max 4 (max |Λ| (K + 1))) (deltaJ 0 δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R 0 δ X.1) ∧
    (levelOneSize α (deltaJ 0 δ) X).toReal ≤ 2 * cA α * K + 1 ∧
    (ContDiffOn ℝ 3 (GtCore148.centreConeRadius X) (Icc 0 δ) ∧
      GtCore148.centreConeRadius X 0 = 0 ∧
      (∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ∧
        derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ≤ 17 / 32) ∧
      (∀ v ∈ Icc 0 δ,
        |iteratedDerivWithin 2 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤ 1 / 2) ∧
      GtCore148.centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) ∧
      derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) 0 = 1 / 2) := by
  classical
  set M := bigM2 Λ K with hMdef
  have hM4 : 4 ≤ M := Inv216.bigM2_ge_four Λ K
  have hM0 : 0 < M := by linarith
  have hMge : 4 * (1 + |Λ|) ≤ M := by
    have : M = 4 * (1 + |Λ| + K ^ 2) := rfl
    nlinarith [sq_nonneg K]
  have hMδ : M * δ ≤ 1 := by
    have := (le_div_iff₀ hM0).1 hδM
    linarith
  have hFc2 : ContDiffOn ℝ 2 F (Icc 0 δ) := hF.1
  have hFhol : 0 ≤ holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) :=
    Inv216.norm_two_nonneg_holder
  have hck : ckNorm 2 δ F ≤ K := by linarith
  have hfC2 : fC2Norm 0 δ F ≤ K := (Inv216.fC2Norm_le_ckNorm hFc2).trans hck
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0 + δ)) := by simpa only [zero_add] using hFc2
  have hMF : 4 * (1 + |Λ| + fC2Norm 0 δ F ^ 2) ≤ M := by
    have h0 := fC2Norm_nonneg 0 δ F
    have h2 : fC2Norm 0 δ F ^ 2 ≤ K ^ 2 := by nlinarith
    have : M = 4 * (1 + |Λ| + K ^ 2) := rfl
    linarith
  obtain ⟨S, hS, -⟩ := (GtCt14e.gtCt14 Λ hΛ M hMge).2.2 0 δ hδ hδ14
  have hSF := hS F hF' hMF
  obtain ⟨hu1, hu2, hu3⟩ := hSF.2.2.2.1 X hX
  have hXb : X ∈ gtCt14Ball Λ 0 δ F M :=
    ball_congr hSF.1 (fun p hp => (hu1 hp).symm) (fun p hp => (hu2 hp).symm)
      (fun p hp => (hu3 hp).symm)
  have hκ := kappa_of_ball hδ hM4 hMδ hfC2 hF' hXb
  refine ⟨hXb, hκ, ?_, ?_⟩
  · -- CTX-L1 (a)
    have hw : δ ≤ min 1 ((1500 * (max 4 (max |Λ| (K + 1))) ^ 5) ^
        (-(1 / (1 - (α - 1 / 2))))) := hδL1
    have hl1 := (ctxL1 hΛ hδ hα.1 hα.2 hF' hX hκ hw).1
    have hH := holderSemi1_deriv_le hα hδ hδ1 hFc2 hck
    have hb : levelOneSize α (deltaJ 0 δ) X ≤ ENNReal.ofReal (2 * cA α * K + 1) := by
      refine hl1.trans ?_
      have hcA : 0 ≤ cA α := by
        unfold cA
        have : 0 < 1 - α := by linarith [hα.2]
        positivity
      have h2c : 0 ≤ 2 * cA α := by positivity
      have e : ENNReal.ofReal (2 * cA α * K + 1) =
          ENNReal.ofReal (2 * cA α) * ENNReal.ofReal K + 1 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul h2c,
          ENNReal.ofReal_one]
      rw [e]
      exact add_le_add (mul_le_mul' le_rfl hH) le_rfl
    have hcA : 0 ≤ cA α := by
      unfold cA
      have : 0 < 1 - α := by linarith [hα.2]
      positivity
    exact ENNReal.toReal_le_of_le_ofReal
      (by nlinarith [mul_nonneg hcA (by linarith : (0:ℝ) ≤ K)]) hb
  · obtain ⟨hc3, hc0, hc1, hc2, -⟩ := Inv216.coneRadius_A0 hδ hM4 hMδ hXb
    have hr0 := hc0
    set ϱ := GtCore148.centreConeRadius X with hϱ
    have hd : DifferentiableOn ℝ ϱ (Icc 0 δ) := hc3.differentiableOn (by norm_num)
    have hup : ∀ v ∈ Icc 0 δ, ϱ v ≤ 17 / 32 * v := by
      intro v hv
      have b := sub_le_mul_sub_of_deriv_le (M := 17 / 32) hd (fun t ht => (hc1 t ht).2)
        (le_refl (0 : ℝ)) hv.1 hv.2
      rw [hr0] at b
      linarith
    have hlow : ∀ v ∈ Icc 0 δ, 15 / 32 * v ≤ ϱ v := by
      intro v hv
      have a := mul_sub_le_sub_of_le_deriv (m := 15 / 32) hd (fun t ht => (hc1 t ht).1)
        (le_refl (0 : ℝ)) hv.1 hv.2
      rw [hr0] at a
      linarith
    refine ⟨hc3, hc0, fun v hv => ⟨by linarith [(hc1 v hv).1], by linarith [(hc1 v hv).2]⟩,
      hc2, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨by linarith [hlow v hv, hv.1], (hup v hv).trans (by linarith [hv.2])⟩
    · have h0mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
      rw [← iteratedDerivWithin_one]
      have e := Inv216.iteratedDerivWithin_cone hδ 1 (hXb.1.1.of_le (by norm_num)) h0mem
      change iteratedDerivWithin 1 (fun v : ℝ => X.1 (v / 2, v / 2)) (Icc 0 δ) 0 = _
      rw [e]
      simp only [Function.iterate_one]
      have hb := Inv216.cone_half_sub hδ hXb (Inv216.cone_mem h0mem)
      simp only [zero_div] at hb ⊢
      have : M * (0:ℝ) ^ 2 / 2 = 0 := by ring
      rw [this] at hb
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

end CriticalCollapse.Ctr220
