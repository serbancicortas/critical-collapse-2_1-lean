module

public import CriticalCollapse.Proofs.Ctr220.Facts

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 Loc4b ReadyD179 ZClass Znorm186 CtxSmall CtxSmall3
open scoped ENNReal


open Ctr220

/-- Graph node CTX-VC:
the centre facts depend on the lower C² bound K alone; the top Holder
radius does not enter any threshold or constant. -/
theorem ctxVc_centreFacts {Λ α δ K : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ14 : δ ≤ delta14 (bigM2 Λ K))
    (hδM : δ ≤ 1 / bigM2 Λ K) (hK : 1 ≤ K)
    (hδL1 : δ ≤ deltaL1 α (max 4 (max |Λ| (K + 1))))
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hFK : ckNorm 2 δ F ≤ K)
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
  have hFc2 : ContDiffOn ℝ 2 F (Icc 0 δ) := hF
  have hck : ckNorm 2 δ F ≤ K := hFK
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

end CriticalCollapse.Core239
