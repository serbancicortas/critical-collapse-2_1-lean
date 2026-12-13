module

public import CriticalCollapse.Proofs.Inv216.Cone
public import CriticalCollapse.Proofs.Inv216.Trace

/-!
# GT-CT-MAIN#invariance

Graph node `GT-CT-MAIN#invariance` (revised by, generic datum form and L.72-L90; dependencies GT-CT-14,
GT-CT-TR, GT-CT-AB2, GT-CT-Y2S).
-/

@[expose] public section
namespace CriticalCollapse.Inv216
open Set YClass GtCt14 Loc4 ReadyD179 Flat Abel
open scoped ENNReal

theorem bigM2_ge_four (Λ κ : ℝ) : 4 ≤ bigM2 Λ κ := by
  unfold bigM2
  nlinarith [abs_nonneg Λ, sq_nonneg κ]

theorem cA_pos {α : ℝ} (hα1 : α < 1) : 0 < cA α := by
  unfold cA
  have : 0 < 1 - α := by linarith
  exact add_pos (by norm_num) (div_pos (by norm_num) this)

theorem cSN2_pos {Λ α κ η : ℝ} (hα1 : α < 1) (hκ : 1 ≤ κ) (hη : 0 ≤ η) :
    0 < cSN2 Λ α κ η := by
  have hL : 0 < bigL2 Λ κ := by
    unfold bigL2 bigM2; nlinarith [abs_nonneg Λ, sq_nonneg κ]
  have hl : 0 < smallL2 Λ κ := by unfold smallL2; positivity
  have hz : 0 ≤ z2Star Λ α κ η := by
    unfold z2Star
    have := cA_pos hα1
    positivity
  unfold cSN2
  positivity

theorem norm_two_nonneg_holder {γ δ : ℝ} {G : ℝ → ℝ} : 0 ≤ holderSemi γ δ G :=
  Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)

/-- Graph node GT-CT-MAIN#invariance ( with; generic datum): let `Λ < 0`, `α ∈ (½,1)`, `β = α - ½`,
`0 < L ≤ 1`, `ψ ∈ 𝒴_α([0,L])` with `‖ψ‖_𝒴 ≤ M̂`, `K := 9 C_A2 M̂ + 1`, `𝐌_K = 4(1+|Λ|+K²)`,
`F ∈ 𝔅_F(ψ) = {F ∈ C^{2,β}([0,δ]) : F(0) = ψ(0), ‖F‖_{C^{2,β}} ≤ K}`, and
`δ ≤ min(1, δ₁₄(𝐌_K), 1/𝐌_K, δ_{H2}(|Λ|,K), δ₃(M̂))`, `(17/32)δ ≤ L` (`0 < δ` is the typing of
`[0,δ]`).  `Σ(F)` is the GT-CT-14 solution (it exists and is the unique class-`𝒰_J` element).
With `ϱ_F(v) = r_F(0,v)` (`= r_F(v/2,v/2)` in the `(ρ,t)` chart), `𝒦(F) = S[N_F](0,·)` and
`Θ_ψ(F) = 𝔄⁻¹[ψ∘ϱ_F - 𝒦(F)]`: `ϱ_F ∈ C³`, `ϱ_F(0) = 0`, `15/32 ≤ ϱ_F' ≤ 17/32`,
`|ϱ_F''| ≤ 1/2`, `|ϱ_F'''| ≤ 𝐌_K`, `ϱ_F([0,δ]) ⊂ [0,(17/32)δ] ⊂ [0,L]`;
`‖ψ∘ϱ_F‖_𝒴 ≤ 9M̂ + δ^{1-β}𝐌_K M̂`; `‖𝒦(F)‖_𝒴 ≤ 4C_SN2(K)δ^{1-β}`; `Θ_ψ(F) ∈ 𝔅_F(ψ)`. -/
theorem gtCtMainInvariance {Λ α L Mhat δ : ℝ} {ψ F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (_hL : 0 < L) (_hL1 : L ≤ 1)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδmin : δ ≤ min 1 (min (delta14 (bigM2 Λ (ballRadius α Mhat)))
      (min (1 / bigM2 Λ (ballRadius α Mhat))
        (min (deltaH2 Λ α (ballRadius α Mhat)) (delta3 Λ α Mhat)))))
    (hδL : 17 / 32 * δ ≤ L)
    (hF : MemC2Holder (α - 1 / 2) δ F) (_hF0 : F 0 = ψ 0)
    (hFK : ckNorm 2 δ F + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) ≤
      ballRadius α Mhat) :
    (∃ X : Triple, X ∈ classUJ Λ F 0 δ) ∧
    ∀ X : Triple, X ∈ classUJ Λ F 0 δ →
      (ContDiffOn ℝ 3 (GtCore148.centreConeRadius X) (Icc 0 δ) ∧
        GtCore148.centreConeRadius X 0 = 0 ∧
        (∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ∧
          derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ≤ 17 / 32) ∧
        (∀ v ∈ Icc 0 δ,
          |iteratedDerivWithin 2 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤ 1 / 2) ∧
        (∀ v ∈ Icc 0 δ, |iteratedDerivWithin 3 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤
          bigM2 Λ (ballRadius α Mhat)) ∧
        GtCore148.centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) ∧
        Icc 0 (17 / 32 * δ) ⊆ Icc 0 L) ∧
      (MemY α δ (fun v => ψ (GtCore148.centreConeRadius X v)) ∧
        yNorm α δ (fun v => ψ (GtCore148.centreConeRadius X v)) ≤
          9 * Mhat + δ ^ (1 - (α - 1 / 2)) * bigM2 Λ (ballRadius α Mhat) * Mhat) ∧
      (MemY α δ (GtCore148.centreCorrection δ X) ∧
        yNorm α δ (GtCore148.centreCorrection δ X) ≤
          4 * cSN2 Λ α (ballRadius α Mhat) (ballRadius α Mhat) * δ ^ (1 - (α - 1 / 2))) ∧
      (MemC2Holder (α - 1 / 2) δ (abelInverse δ (fun v =>
          ψ (GtCore148.centreConeRadius X v) - GtCore148.centreCorrection δ X v)) ∧
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X v) -
          GtCore148.centreCorrection δ X v) 0 = ψ 0 ∧
        ckNorm 2 δ (abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X v) -
            GtCore148.centreCorrection δ X v)) +
          holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 (abelInverse δ (fun v =>
            ψ (GtCore148.centreConeRadius X v) - GtCore148.centreCorrection δ X v)) (Icc 0 δ)) ≤
          ballRadius α Mhat) := by
  classical
  set K := ballRadius α Mhat with hKdef
  set M := bigM2 Λ K with hMdef
  have hMhat : 0 ≤ Mhat := yNorm_nonneg.trans hψM
  have hK1 : 1 ≤ K := ballRadius_ge_one hα.1 hMhat
  have hM4 : 4 ≤ M := bigM2_ge_four Λ K
  have hM0 : 0 < M := by linarith
  have hMge : 4 * (1 + |Λ|) ≤ M := by
    have : M = 4 * (1 + |Λ| + K ^ 2) := rfl
    nlinarith [sq_nonneg K]
  have hδ1 : δ ≤ 1 := hδmin.trans (min_le_left _ _)
  have hδ14 : δ ≤ delta14 M := hδmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ ≤ 1 / M :=
    hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδH2 : δ ≤ deltaH2 Λ α K := hδmin.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ3 : δ ≤ delta3 Λ α Mhat := hδmin.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hMδ : M * δ ≤ 1 := by
    have := (le_div_iff₀ hM0).1 hδM
    linarith
  have hFc2 : ContDiffOn ℝ 2 F (Icc 0 δ) := hF.1
  have hFhol : 0 ≤ holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) :=
    norm_two_nonneg_holder
  have hck : ckNorm 2 δ F ≤ K := by linarith
  have hfC2 : fC2Norm 0 δ F ≤ K := (fC2Norm_le_ckNorm hFc2).trans hck
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0 + δ)) := by simpa only [zero_add] using hFc2
  have hMF : 4 * (1 + |Λ| + fC2Norm 0 δ F ^ 2) ≤ M := by
    have h0 := fC2Norm_nonneg 0 δ F
    have h2 : fC2Norm 0 δ F ^ 2 ≤ K ^ 2 := by nlinarith
    have : M = 4 * (1 + |Λ| + K ^ 2) := rfl
    linarith
  obtain ⟨S, hS, -⟩ := (GtCt14e.gtCt14 Λ hΛ M hMge).2.2 0 δ hδ hδ14
  have hSF := hS F hF' hMF
  have hball : S F ∈ gtCt14Ball Λ 0 δ F M := hSF.1
  have hSmem : S F ∈ classUJ Λ F 0 δ := hSF.2.2.1
  have huniq := hSF.2.2.2.1
  refine ⟨⟨S F, hSmem⟩, ?_⟩
  intro X hX
  obtain ⟨hu1, hu2, hu3⟩ := huniq X hX
  obtain ⟨hc3, hc0, hc1, hc2, hc3b⟩ := coneRadius_A0 hδ hM4 hMδ hball
  set ϱ := GtCore148.centreConeRadius X with hϱ
  have hcongr : EqOn ϱ (GtCore148.centreConeRadius (S F)) (Icc 0 δ) :=
    fun v hv => hu1 (cone_mem hv)
  have hr3 : ContDiffOn ℝ 3 ϱ (Icc 0 δ) := hc3.congr hcongr
  have h0mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hr0 : ϱ 0 = 0 := (hcongr h0mem).trans hc0
  have hr1 : ∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin ϱ (Icc 0 δ) v ∧
      derivWithin ϱ (Icc 0 δ) v ≤ 17 / 32 := by
    intro v hv
    rw [derivWithin_congr hcongr (hcongr hv)]
    exact hc1 v hv
  have hr2 : ∀ v ∈ Icc 0 δ, |iteratedDerivWithin 2 ϱ (Icc 0 δ) v| ≤ 1 / 2 := by
    intro v hv
    have := iteratedDerivWithin_congr (n := 2) hcongr hv
    rw [this]
    exact hc2 v hv
  have hr3b : ∀ v ∈ Icc 0 δ, |iteratedDerivWithin 3 ϱ (Icc 0 δ) v| ≤ M := by
    intro v hv
    have := iteratedDerivWithin_congr (n := 3) hcongr hv
    rw [this]
    exact hc3b v hv
  have hd : DifferentiableOn ℝ ϱ (Icc 0 δ) := hr3.differentiableOn (by norm_num)
  have hlow : ∀ v ∈ Icc 0 δ, 15 / 32 * v ≤ ϱ v := by
    intro v hv
    have a := mul_sub_le_sub_of_le_deriv (m := 15 / 32) hd (fun t ht => (hr1 t ht).1)
      (le_refl (0 : ℝ)) hv.1 hv.2
    rw [hr0] at a
    linarith
  have hup : ∀ v ∈ Icc 0 δ, ϱ v ≤ 17 / 32 * v := by
    intro v hv
    have b := sub_le_mul_sub_of_deriv_le (M := 17 / 32) hd (fun t ht => (hr1 t ht).2)
      (le_refl (0 : ℝ)) hv.1 hv.2
    rw [hr0] at b
    linarith
  have hnn : ∀ v ∈ Icc 0 δ, 0 ≤ ϱ v := fun v hv => by
    have := hlow v hv
    linarith [hv.1]
  have himg : ϱ '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hnn v hv, (hup v hv).trans (by linarith [hv.2])⟩
  have hsubL : Icc 0 (17 / 32 * δ) ⊆ Icc 0 L := Icc_subset_Icc le_rfl hδL
  have hδmem : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hϱpos : 0 < ϱ δ := by
    have := hlow δ hδmem
    linarith
  have hϱL : ϱ δ ≤ L := (himg ⟨δ, hδmem, rfl⟩).2.trans (hδL)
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
  -- the cone trace
  have hFH : ZClass.holderSemi1 (α - 1 / 2) (Icc 0 (0 + δ))
      (iteratedDerivWithin 2 F (Icc 0 (0 + δ))) < ⊤ := by
    have h0 : iteratedDerivWithin 2 F (Icc 0 (0 + δ)) = iteratedDerivWithin 2 F (Icc 0 δ) := by
      rw [zero_add]
    rw [h0]
    exact holderSemi1_lt_top hF.2
  have hη : etaJ 0 δ α 2 F ≤ K :=
    (etaJ_le_holderSemi hF.2).trans (by linarith [ckNorm_nonneg (k := 2) (ℓ := δ) (f := F)])
  have htr := cone_trace_memY hΛ hα.1 hα.2 hδ hF' hFH hK1 hfC2 hη hδH2 hX
  -- Abel inversion
  set Kc := GtCore148.centreCorrection δ X with hKc
  have hsub := memY_sub hδ hY2.1 htr.1
  set f : ℝ → ℝ := fun v => ψ (ϱ v) - Kc v with hfdef
  have hfY : MemY α δ f := hsub.1
  have hfn : yNorm α δ f ≤ 9 * Mhat + δ ^ (1 - (α - 1 / 2)) * M * Mhat +
      4 * cSN2 Λ α K K * δ ^ (1 - (α - 1 / 2)) := by
    have := hsub.2
    exact this.trans (add_le_add hcomp htr.2)
  obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := gtCtAb2 hα hδ hδ1 hfY
  obtain ⟨hHold, hHsemi⟩ := gtCtAb2_holderBound hα hδ hδ1 hfY
  have hca := ab2Ca_nonneg hα.1
  have hcm := ab2CM_nonneg hα.1
  have hmemΘ : MemC2Holder (α - 1 / 2) δ (abelInverse δ f) := by
    refine ⟨hA1, gtCtAb2CM α * ySemi α δ f, ?_⟩
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    have hp : 0 < |x - y| ^ (α - 1 / 2) :=
      Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hxy)) _
    rw [div_le_iff₀ hp]
    exact hHold x hx y hy
  have hΘ0 : abelInverse δ f 0 = ψ 0 := by
    have h1 : Kc 0 = 0 := by
      simp [hKc, GtCore148.centreCorrection, Abel.sideS]
    simp [abelInverse, hfdef, hr0, h1]
  have hfck := ckNorm_nonneg (k := 2) (ℓ := δ) (f := f)
  have hfs := ySemi_nonneg (α := α) (ℓ := δ) (f := f)
  have step1 : ckNorm 2 δ (abelInverse δ f) +
      holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 (abelInverse δ f) (Icc 0 δ)) ≤
      cA2 α * yNorm α δ f := by
    unfold cA2 yNorm
    nlinarith [mul_nonneg hca hfck, mul_nonneg hcm hfck]
  -- the smallness threshold delta3
  have hcS := cSN2_pos (Λ := Λ) (η := K) hα.2 hK1 (by linarith)
  have hT : 0 < cA2 α * (M * Mhat + 4 * cSN2 Λ α K K) := by
    have := cA2_ge_four hα.1
    have h1 : 0 ≤ M * Mhat := mul_nonneg hM0.le hMhat
    positivity
  have hδT : δ ≤ (cA2 α * (M * Mhat + 4 * cSN2 Λ α K K)) ^ (-(1 / (1 - (α - 1 / 2)))) := by
    unfold delta3 at hδ3
    exact hδ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβ : 0 < 1 - (α - 1 / 2) := by linarith [hα.2]
  have hE : δ ^ (1 - (α - 1 / 2)) * (cA2 α * (M * Mhat + 4 * cSN2 Λ α K K)) ≤ 1 := by
    have h1 := Real.rpow_le_rpow hδ.le hδT hβ.le
    rw [← Real.rpow_mul hT.le] at h1
    have h2 : -(1 / (1 - (α - 1 / 2))) * (1 - (α - 1 / 2)) = -1 := by
      rw [neg_mul, one_div_mul_cancel hβ.ne']
    rw [h2, Real.rpow_neg_one] at h1
    calc _ ≤ (cA2 α * (M * Mhat + 4 * cSN2 Λ α K K))⁻¹ *
          (cA2 α * (M * Mhat + 4 * cSN2 Λ α K K)) := by gcongr
      _ = 1 := inv_mul_cancel₀ hT.ne'
  have hfinal : cA2 α * yNorm α δ f ≤ K := by
    have h4 := cA2_ge_four hα.1
    have h1 : cA2 α * yNorm α δ f ≤ cA2 α * (9 * Mhat + δ ^ (1 - (α - 1 / 2)) * M * Mhat +
        4 * cSN2 Λ α K K * δ ^ (1 - (α - 1 / 2))) :=
      mul_le_mul_of_nonneg_left hfn (by linarith)
    have h2 : cA2 α * (9 * Mhat + δ ^ (1 - (α - 1 / 2)) * M * Mhat +
        4 * cSN2 Λ α K K * δ ^ (1 - (α - 1 / 2))) =
        9 * cA2 α * Mhat + δ ^ (1 - (α - 1 / 2)) * (cA2 α * (M * Mhat + 4 * cSN2 Λ α K K)) := by
      ring
    have h3 : K = 9 * cA2 α * Mhat + 1 := rfl
    linarith
  exact ⟨⟨hr3, hr0, hr1, hr2, hr3b, himg, hsubL⟩, ⟨hY2.1, hcomp⟩, ⟨htr.1, htr.2⟩,
    ⟨hmemΘ, hΘ0, step1.trans hfinal⟩⟩

end CriticalCollapse.Inv216
