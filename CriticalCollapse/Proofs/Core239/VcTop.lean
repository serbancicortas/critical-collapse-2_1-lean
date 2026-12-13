module

public import CriticalCollapse.Proofs.Core239.VcCentreFacts

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 ReadyD179 Abel Flat Inv216 Ctr220

/-- Graph node CTX-VC, top-order invariance:
for independent lower and top trace bounds K and R, the true Abel map
is C²,β and has the source top estimate. The composition constant
9+M_K is a valid Y2 constant at the source C³ radius bound M_K+2. -/
theorem ctxVc_topEstimate {Λ α L Mhat δ K R : ℝ} {ψ F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hK1 : 1 ≤ K)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ14 : δ ≤ delta14 (bigM2 Λ K)) (hδM : δ ≤ 1 / bigM2 Λ K)
    (hδL1 : δ ≤ deltaL1 α (max 4 (max |Λ| (K + 1))))
    (hδH2 : δ ≤ deltaH2 Λ α K)
    (hF : MemC2Holder (α - 1 / 2) δ F) (hFK : ckNorm 2 δ F ≤ K)
    (hFR : holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) ≤ R)
    {X : Triple} (hX : X ∈ classUJ Λ F 0 δ)
    (himage : MapsTo (GtCore148.centreConeRadius X) (Icc 0 δ) (Icc 0 L)) :
    MemC2Holder (α - 1 / 2) δ (abelInverse δ (fun v =>
      ψ (GtCore148.centreConeRadius X v) - GtCore148.centreCorrection δ X v)) ∧
    holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 (abelInverse δ (fun v =>
      ψ (GtCore148.centreConeRadius X v) - GtCore148.centreCorrection δ X v)) (Icc 0 δ)) ≤
      cA2 α * ((9 + bigM2 Λ K) * Mhat + 4 * cSN2 Λ α K R * δ ^ (1 - (α - 1 / 2))) := by
  have hMhat : 0 ≤ Mhat := yNorm_nonneg.trans hψM
  set M := bigM2 Λ K with hMdef
  have hM4 : 4 ≤ M := bigM2_ge_four Λ K
  have hM0 : 0 < M := by linarith
  have hMδ : M * δ ≤ 1 := by
    have hh := (le_div_iff₀ hM0).mp hδM
    linarith
  obtain ⟨hball, _, _, _⟩ := ctxVc_centreFacts hΛ hα hδ hδ1 hδ14 hδM hK1 hδL1 hF.1 hFK hX
  obtain ⟨hr3, hr0, hr1, hr2, hr3b⟩ := coneRadius_A0 hδ hM4 hMδ hball
  set ϱ := GtCore148.centreConeRadius X with hϱ
  have hd : DifferentiableOn ℝ ϱ (Icc 0 δ) := hr3.differentiableOn (by norm_num)
  have hlow : ∀ v ∈ Icc 0 δ, 15 / 32 * v ≤ ϱ v := by
    intro v hv
    have a := mul_sub_le_sub_of_le_deriv (m := 15 / 32) hd (fun t ht => (hr1 t ht).1)
      (le_refl (0 : ℝ)) hv.1 hv.2
    rw [hr0] at a
    linarith
  have hδmem : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hϱpos : 0 < ϱ δ := by
    have := hlow δ hδmem
    linarith
  have hϱL : ϱ δ ≤ L := (himage hδmem).2
  have hrestr := memY_restrict hψ hϱpos hϱL
  have hsup2 : supNorm δ (iteratedDerivWithin 2 ϱ (Icc 0 δ)) ≤ 2 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨x, hx, rfl⟩
    have := hr2 x hx
    linarith
  have hsup3 : supNorm δ (iteratedDerivWithin 3 ϱ (Icc 0 δ)) ≤ M := by
    refine Real.sSup_le ?_ hM0.le
    rintro r ⟨x, hx, rfl⟩
    exact hr3b x hx
  have hY2 := Centre.gtCtY2s_split hα (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) hM0.le hδ hδ1 hr3 hr0
    (fun x hx => ⟨by linarith [(hr1 x hx).1], by linarith [(hr1 x hx).2]⟩) hsup2 hsup3
    hrestr.1
  have hy2s9 := Centre.gtCtY2s_S1 (α := α) hα.1.le
  have hck1 := ckNorm_one_le_yNorm hrestr.1
  have hyψ : yNorm α (ϱ δ) ψ ≤ Mhat := hrestr.2.trans hψM
  have hE0 : 0 ≤ δ ^ (1 - (α - 1 / 2)) := Real.rpow_nonneg hδ.le _
  have hcomp : yNorm α δ (fun v => ψ (ϱ v)) ≤
      9 * Mhat + δ ^ (1 - (α - 1 / 2)) * M * Mhat := by
    have h1 := hY2.2
    have t1 : Centre.y2sCY (1 / 4) 1 2 α * yNorm α (ϱ δ) ψ ≤ 9 * Mhat :=
      mul_le_mul hy2s9 hyψ yNorm_nonneg (by norm_num)
    have t2 : δ ^ (1 - (α - 1 / 2)) * M * ckNorm 1 (ϱ δ) ψ ≤
        δ ^ (1 - (α - 1 / 2)) * M * Mhat :=
      mul_le_mul_of_nonneg_left (hck1.trans hyψ) (mul_nonneg hE0 hM0.le)
    exact h1.trans (by linarith)
  have hE1 : δ ^ (1 - (α - 1 / 2)) ≤ 1 :=
    Real.rpow_le_one hδ.le hδ1 (by linarith [hα.2])
  have hcomp' : yNorm α δ (fun v => ψ (ϱ v)) ≤ (9 + M) * Mhat := by
    have hprod : δ ^ (1 - (α - 1 / 2)) * M * Mhat ≤ M * Mhat := by
      nlinarith [mul_nonneg hM0.le hMhat]
    nlinarith [hcomp]
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0 + δ)) := by simpa only [zero_add] using hF.1
  have hFH : ZClass.holderSemi1 (α - 1 / 2) (Icc 0 (0 + δ))
      (iteratedDerivWithin 2 F (Icc 0 (0 + δ))) < ⊤ := by
    simp only [zero_add]
    simpa only [zero_add] using holderSemi1_lt_top hF.2
  have hfC2 : fC2Norm 0 δ F ≤ K := (fC2Norm_le_ckNorm hF.1).trans hFK
  have hη : etaJ 0 δ α 2 F ≤ R := (etaJ_le_holderSemi hF.2).trans hFR
  have htr := cone_trace_memY hΛ hα.1 hα.2 hδ hF' hFH hK1 hfC2 hη hδH2 hX
  have hsub := memY_sub hδ hY2.1 htr.1
  let f := fun v => ψ (ϱ v) - GtCore148.centreCorrection δ X v
  have hfY : MemY α δ f := hsub.1
  have hfn : yNorm α δ f ≤ (9 + M) * Mhat + 4 * cSN2 Λ α K R * δ ^ (1 - (α - 1 / 2)) :=
    hsub.2.trans (add_le_add hcomp' htr.2)
  have hA := gtCtAb2 hα hδ hδ1 hfY
  have hH := gtCtAb2_holderBound hα hδ hδ1 hfY
  have hmem : MemC2Holder (α - 1 / 2) δ (abelInverse δ f) := by
    refine ⟨hA.1, gtCtAb2CM α * ySemi α δ f, ?_⟩
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)]
    exact hH.1 x hx y hy
  have hcm : gtCtAb2CM α ≤ cA2 α := by
    unfold cA2
    linarith [ab2Ca_nonneg hα.1]
  have hca0 : 0 ≤ cA2 α := by linarith [cA2_ge_four hα.1]
  have hys : ySemi α δ f ≤ yNorm α δ f := le_add_of_nonneg_left ckNorm_nonneg
  have hh : holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 (abelInverse δ f) (Icc 0 δ)) ≤
      cA2 α * ((9 + M) * Mhat + 4 * cSN2 Λ α K R * δ ^ (1 - (α - 1 / 2))) :=
    hH.2.trans ((mul_le_mul_of_nonneg_right hcm ySemi_nonneg).trans
      (mul_le_mul_of_nonneg_left (hys.trans hfn) hca0))
  exact ⟨hmem, hh⟩

end CriticalCollapse.Core239
