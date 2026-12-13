module

public import CriticalCollapse.Proofs.Core239.VcCentreFacts
public import CriticalCollapse.Proofs.Core239.PinnedGain
public import CriticalCollapse.Proofs.Ctr220.Main

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 Loc4b ReadyD179 Abel GAb1 CtxSmall SmallSet2 Ctr220
open _root_.CriticalCollapse.Inv

/-- The source k' from CTX-VC,, at the lower C² bound K. -/
noncomputable def vcK (Λ K : ℝ) : ℝ := max 4 (max |Λ| (K + 1))

/-- The source l' from CTX-VC,, at the lower C² bound K. -/
noncomputable def vcL (Λ α K : ℝ) : ℝ := 4 * vcK Λ K + 2 + 4 * cA α * K

/-- The source C_X1(k',l') of CTX-VC,. -/
noncomputable def vcCX (Λ α K : ℝ) : ℝ :=
  3700 * (2 * cA α + 4) * vcK Λ K ^ 4 * vcL Λ α K ^ 2

/-- Graph node CTX-VC, contraction estimate:
constants depend only on the lower C² bound K. The datum-dependent
term gains ε^β from pinning. The radius-image premises are the exact
composition typing supplied by causality and the source radius gap. -/
theorem ctxVc_contractionEstimate {Λ α L Mhat η δ ε K : ℝ} {ψ F₁ F₂ : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hK1 : 1 ≤ K)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat)
    (hη : 0 < η) (hηδ : η ≤ δ) (hδε : δ ≤ η + ε)
    (hδmin : δ ≤ min 1 (min (delta14 (bigM2 Λ K))
      (min (1 / bigM2 Λ K) (min (deltaL1 α (vcK Λ K))
        (GtMisc.deltaX1 (vcK Λ K) (vcL Λ α K) (α - 1 / 2))))))
    (hF₁ : ContDiffOn ℝ 2 F₁ (Icc 0 δ)) (hF₁K : ckNorm 2 δ F₁ ≤ K)
    (hF₂ : ContDiffOn ℝ 2 F₂ (Icc 0 δ)) (hF₂K : ckNorm 2 δ F₂ ≤ K)
    (hpin : EqOn F₁ F₂ (Icc 0 η)) {X₁ X₂ : Triple}
    (hX₁ : X₁ ∈ classUJ Λ F₁ 0 δ) (hX₂ : X₂ ∈ classUJ Λ F₂ 0 δ)
    (himage₁ : MapsTo (GtCore148.centreConeRadius X₁) (Icc 0 δ) (Icc 0 L))
    (himage₂ : MapsTo (GtCore148.centreConeRadius X₂) (Icc 0 δ) (Icc 0 L)) :
    sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) - GtCore148.centreCorrection δ X₁ v) v -
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) - GtCore148.centreCorrection δ X₂ v) v) ≤
      ctxAb1CA α * (1344 * Mhat * vcK Λ K ^ 4 * δ * ε ^ (α - 1 / 2) +
        2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2))) *
        sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) := by
  classical
  have hδ : 0 < δ := hη.trans_le hηδ
  have hε : 0 ≤ ε := by linarith
  set k := vcK Λ K with hkdef
  set l := vcL Λ α K with hldef
  have hMhat : 0 ≤ Mhat := yNorm_nonneg.trans hψM
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk0 : 0 < k := by linarith
  have hcA : 0 ≤ cA α := (Inv216.cA_pos hα.2).le
  have hl0 : 0 < l := by dsimp [l, vcL]; nlinarith [mul_nonneg hcA (by linarith : 0 ≤ K)]
  have hδ1 : δ ≤ 1 := hδmin.trans (min_le_left _ _)
  have hδ14 : δ ≤ delta14 (bigM2 Λ K) := hδmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ ≤ 1 / bigM2 Λ K := hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδL1 : δ ≤ deltaL1 α k := hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδX1 : δ ≤ GtMisc.deltaX1 k l (α - 1 / 2) := hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hβ1 : α - 1 / 2 < 1 := by linarith [hα.2]
  have hF₁c : ContDiffOn ℝ 2 F₁ (Icc 0 (0 + δ)) := by simpa only [zero_add] using hF₁
  have hF₂c : ContDiffOn ℝ 2 F₂ (Icc 0 (0 + δ)) := by simpa only [zero_add] using hF₂
  obtain ⟨hb₁, hκ₁, hZ₁, hc3₁, hc0₁, hc1₁, hc2₁, hmap₁, hd0₁⟩ :=
    ctxVc_centreFacts hΛ hα hδ hδ1 hδ14 hδM hK1 hδL1 hF₁ hF₁K hX₁
  obtain ⟨hb₂, hκ₂, hZ₂, hc3₂, hc0₂, hc1₂, hc2₂, hmap₂, hd0₂⟩ :=
    ctxVc_centreFacts hΛ hα hδ hδ1 hδ14 hδM hK1 hδL1 hF₂ hF₂K hX₂
  set N := sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) with hNdef
  have hN0 : 0 ≤ N := sourceC1HolderNorm_nonneg
  have hNc : sourceC1HolderNorm (α - 1 / 2) δ (fun x => F₁ (0 + x) - F₂ (0 + x)) = N := by
    simp only [zero_add]
    rfl
  -- the level-1 constant `l_1 ≤ l_K` (CTX-L1)
  have hl' : l = 4 * k + 2 + 4 * cA α * K := rfl
  set ell := Ctx202.ellOne k α (deltaJ 0 δ) X₁ X₂ with hell
  have hell_le : ell ≤ l := by
    have e : ell = 4 * k + (levelOneSize α (deltaJ 0 δ) X₁).toReal +
      (levelOneSize α (deltaJ 0 δ) X₂).toReal := rfl
    rw [e, hl']
    linarith only [hZ₁, hZ₂]
  have hell_pos : 0 < ell := by
    have e : ell = 4 * k + (levelOneSize α (deltaJ 0 δ) X₁).toReal +
      (levelOneSize α (deltaJ 0 δ) X₂).toReal := rfl
    rw [e]
    have := ENNReal.toReal_nonneg (a := levelOneSize α (deltaJ 0 δ) X₁)
    have := ENNReal.toReal_nonneg (a := levelOneSize α (deltaJ 0 δ) X₂)
    linarith
  have hw : δ ≤ GtMisc.deltaX1 k ell (α - 1 / 2) :=
    hδX1.trans (deltaX1_anti hk0 hell_pos hell_le hβ1)
  -- GT-CT-TR1
  have hTR := Tr215.gtCtTr1 (t₀ := 0) hΛ hδ hα.1 hα.2 hF₁c hF₂c hX₁ hX₂ hκ₁ hκ₂ hw
  have hTRmem := Tr215.gtCtTr1_mem (t₀ := 0) hδ hα.1 hα.2 hX₁ hX₂
  rw [hNc] at hTR
  have hcx : 3700 * (2 * cA α + 4) * k ^ 4 * ell ^ 2 ≤ vcCX Λ α K := by
    unfold vcCX
    have : ell ^ 2 ≤ l ^ 2 := by gcongr
    have hc : 0 ≤ 3700 * (2 * cA α + 4) * k ^ 4 := by
      have : 0 ≤ cA α := by
        unfold cA
        have : 0 < 1 - α := by linarith [hα.2]
        positivity
      positivity
    exact mul_le_mul_of_nonneg_left this hc
  have hE0 : 0 ≤ δ ^ (1 - (α - 1 / 2)) := Real.rpow_nonneg hδ.le _
  have hw_le : sourceY1Norm α δ (fun x => outgoingTraceData (sideS (scalarSource 0 δ X₁)) 0 x -
      outgoingTraceData (sideS (scalarSource 0 δ X₂)) 0 x) ≤
      2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2)) * N := by
    refine hTR.trans ?_
    have h1 : 2 * (3700 * (2 * cA α + 4) * k ^ 4 * ell ^ 2) ≤ 2 * vcCX Λ α K := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hE0) hN0
  -- cone radii and CTX-Y3'
  have hsup2 : ∀ X : Triple, (∀ v ∈ Icc 0 δ,
      |iteratedDerivWithin 2 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤ 1 / 2) →
      supNorm δ (iteratedDerivWithin 2 (GtCore148.centreConeRadius X) (Icc 0 δ)) ≤ 2 := by
    intro X h
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨x, hx, rfl⟩
    have := h x hx
    linarith
  have hρc₁ : ContDiffOn ℝ 2 (GtCore148.centreConeRadius X₁) (Icc 0 δ) := hc3₁.of_le (by norm_num)
  have hρc₂ : ContDiffOn ℝ 2 (GtCore148.centreConeRadius X₂) (Icc 0 δ) := hc3₂.of_le (by norm_num)
  have hρ' : ∀ (X : Triple), (∀ v ∈ Icc 0 δ,
      15 / 32 ≤ derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ∧
        derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ≤ 17 / 32) →
      ∀ x ∈ Icc (0 : ℝ) δ, 1 / 4 ≤ derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) x ∧
        derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) x ≤ 1 := fun X h x hx =>
    ⟨by linarith [(h x hx).1], by linarith [(h x hx).2]⟩
  have hY3 := ctxY3p_sum hα hδ hψ hψM hρc₁ hρc₂ hδ1 hc0₁ hc0₂ (hρ' X₁ hc1₁) (hρ' X₂ hc1₂)
    himage₁ himage₂ (hsup2 X₁ hc2₁)
  -- the cone difference (GT-CT-14L)
  have hcone := coneDiff_ckNorm hδ hδ1 hX₁ hX₂
  have hbX := Ctx202.lower_order_bridge hδ hX₁ hκ₁
  have hbY := Ctx202.lower_order_bridge hδ hX₂ hκ₂
  have hL14 := (GtMisc.gtCt14L (ell₁ := l) (β := α - 1 / 2) hδ hδX1 hF₁c hF₂c hX₁ hX₂ hbX hbY).2
  have hpinΔ : EqOn (fun x => F₁ x - F₂ x) (fun _ => 0) (Icc 0 η) := by
    intro x hx
    simp only [hpin hx, sub_self]
  have hTD := ctxVc_derivativeGain hη hηδ hδε hδ1
    (by linarith [hα.1] : 0 ≤ α - 1 / 2) (by linarith [hα.2] : α - 1 / 2 ≤ 1)
    (hF₁.sub hF₂) hpinΔ
  change GtMisc.traceDerivativeSize 0 δ (fun t => F₁ t - F₂ t) ≤ ε ^ (α - 1 / 2) * N at hTD
  have hD : ckNorm 2 δ (GtCore148.centreConeRadius X₁ - GtCore148.centreConeRadius X₂) ≤
      28 * k ^ 4 * δ * ε ^ (α - 1 / 2) * N := by
    have h1 : ckNorm 2 δ (GtCore148.centreConeRadius X₁ - GtCore148.centreConeRadius X₂) ≤
        fieldOrderNorm 2 (deltaJ 0 δ) (fun q => X₁.1 q - X₂.1 q) := hcone
    have h2 : 28 * k ^ 4 * δ * GtMisc.traceDerivativeSize 0 δ (fun t => F₁ t - F₂ t) ≤
        28 * k ^ 4 * δ * ε ^ (α - 1 / 2) * N := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTD (by positivity : 0 ≤ 28 * k ^ 4 * δ)
    exact h1.trans (hL14.trans h2)
  have hu_le : sourceY1Norm α δ (ψ ∘ GtCore148.centreConeRadius X₁ -
      ψ ∘ GtCore148.centreConeRadius X₂) ≤ 1344 * Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) * N := by
    have hP : 0 ≤ Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) * N := by positivity
    calc _ ≤ 16 * Mhat * ckNorm 2 δ (GtCore148.centreConeRadius X₁ -
          GtCore148.centreConeRadius X₂) := hY3.2
      _ ≤ 16 * Mhat * (28 * k ^ 4 * δ * ε ^ (α - 1 / 2) * N) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 448 * (Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) * N) := by ring
      _ ≤ 1344 * (Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) * N) := by linarith only [hP]
      _ = 1344 * Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) * N := by ring
  -- regularity of the data and Abel linearity
  have hreg₁ : ContDiffOn ℝ 2 (sideS (scalarSource 0 δ X₁)) (deltaJ 0 δ) :=
    SideS3.gtCtS0_C2 hδ (ctxRepr_scalarEquation hδ hX₁).1
  have hreg₂ : ContDiffOn ℝ 2 (sideS (scalarSource 0 δ X₂)) (deltaJ 0 δ) :=
    SideS3.gtCtS0_C2 hδ (ctxRepr_scalarEquation hδ hX₂).1
  have hK₁ : MemY1 α δ (outgoingTraceData (sideS (scalarSource 0 δ X₁)) 0) :=
    Ctx202.trace_mem_one hα.1 hα.2 hδ hreg₁
  have hK₂ : MemY1 α δ (outgoingTraceData (sideS (scalarSource 0 δ X₂)) 0) :=
    Ctx202.trace_mem_one hα.1 hα.2 hδ hreg₂
  have hf1 : ContDiffOn ℝ 1 (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
      GtCore148.centreCorrection δ X₁ v) (Icc 0 δ) := by
    have h1 : ContDiffOn ℝ 2 (ψ ∘ GtCore148.centreConeRadius X₁) (Icc 0 δ) :=
      hψ.1.comp hρc₁ himage₁
    have h2 : ContDiffOn ℝ 1 (GtCore148.centreCorrection δ X₁) (Icc 0 δ) := by
      rw [Inv216.centreCorrection_eq]; exact hK₁.1
    exact (h1.of_le (by norm_num)).sub h2
  have hf2 : ContDiffOn ℝ 1 (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
      GtCore148.centreCorrection δ X₂ v) (Icc 0 δ) := by
    have h1 : ContDiffOn ℝ 2 (ψ ∘ GtCore148.centreConeRadius X₂) (Icc 0 δ) :=
      hψ.1.comp hρc₂ himage₂
    have h2 : ContDiffOn ℝ 1 (GtCore148.centreCorrection δ X₂) (Icc 0 δ) := by
      rw [Inv216.centreCorrection_eq]; exact hK₂.1
    exact (h1.of_le (by norm_num)).sub h2
  have hEq := abelInverse_sub hδ hf1 hf2
  have hsub := memY1_sub hδ hY3.1 hTRmem
  have hAB := (ctxAb1 hα hδ hδ1 hsub.1).2.2.2.2.2.2.2
  have hfg : (fun x => (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
        GtCore148.centreCorrection δ X₁ v) x -
      (fun v => ψ (GtCore148.centreConeRadius X₂ v) - GtCore148.centreCorrection δ X₂ v) x) =
      fun x => (ψ ∘ GtCore148.centreConeRadius X₁ - ψ ∘ GtCore148.centreConeRadius X₂) x -
        (outgoingTraceData (sideS (scalarSource 0 δ X₁)) 0 x -
          outgoingTraceData (sideS (scalarSource 0 δ X₂)) 0 x) := by
    funext x
    simp only [Inv216.centreCorrection_eq, Pi.sub_apply, Function.comp_apply]
    ring
  have hmain : sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
        GtCore148.centreCorrection δ X₁ v) v -
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
        GtCore148.centreCorrection δ X₂ v) v) ≤
      ctxAb1CA α * sourceY1Norm α δ (fun x =>
        (ψ ∘ GtCore148.centreConeRadius X₁ - ψ ∘ GtCore148.centreConeRadius X₂) x -
        (outgoingTraceData (sideS (scalarSource 0 δ X₁)) 0 x -
          outgoingTraceData (sideS (scalarSource 0 δ X₂)) 0 x)) := by
    rw [← sourceC1HolderNorm_congr hEq, hfg]
    exact hAB
  have hA0 : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
  have hsum : sourceY1Norm α δ (fun x =>
        (ψ ∘ GtCore148.centreConeRadius X₁ - ψ ∘ GtCore148.centreConeRadius X₂) x -
        (outgoingTraceData (sideS (scalarSource 0 δ X₁)) 0 x -
          outgoingTraceData (sideS (scalarSource 0 δ X₂)) 0 x)) ≤
      (1344 * Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) + 2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2))) * N := by
    calc _ ≤ _ := hsub.2
      _ ≤ 1344 * Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) * N + 2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2)) * N :=
          add_le_add hu_le hw_le
      _ = _ := by ring
  have hfinal : sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
        GtCore148.centreCorrection δ X₁ v) v -
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
        GtCore148.centreCorrection δ X₂ v) v) ≤
      ctxAb1CA α * (1344 * Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) + 2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2))) * N := by
    calc _ ≤ _ := hmain
      _ ≤ ctxAb1CA α * ((1344 * Mhat * k ^ 4 * δ * ε ^ (α - 1 / 2) +
          2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2))) * N) := mul_le_mul_of_nonneg_left hsum hA0
      _ = _ := by ring
  exact hfinal

end CriticalCollapse.Core239
