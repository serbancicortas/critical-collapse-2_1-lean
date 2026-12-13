module

public import CriticalCollapse.Proofs.Ctr220.Facts
public import CriticalCollapse.Proofs.Ctr220.Delta4
public import CriticalCollapse.Proofs.Ctr220.Y3Sum
public import CriticalCollapse.Proofs.Ctr220.Y1Tools
public import CriticalCollapse.Proofs.Tr215.TraceDifference

/-!
# GT-CT-MAIN#contraction

Graph node `GT-CT-MAIN#contraction` (step 4' of GT-CT-MAIN;
dependencies GT-CT-14, CTX-L1, GT-CT-14L, CTX-Y3p, GT-CT-TR1, CTX-AB1; generic datum form
).
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set YClass GtCt14 Loc4 Loc4b ReadyD179 Abel GAb1 CtxSmall SmallSet2
open _root_.CriticalCollapse.Inv

theorem sourceC1HolderNorm_nonneg {β ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ sourceC1HolderNorm β ℓ f := by
  unfold sourceC1HolderNorm sourceC1Norm
  exact add_nonneg (add_nonneg supNorm_nonneg supNorm_nonneg) Inv216.norm_two_nonneg_holder

/-- `‖Δρ'‖`-type bridge: the trace derivative size of the centre-trace difference is bounded by
the sum `C¹` norm `‖ΔF‖_{C^{1,β}}` (`‖ΔF'‖₀ ≤ |||ΔF|||`). -/
theorem traceDerivativeSize_le {β δ : ℝ} {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 (0 + δ))) (hG : ContDiffOn ℝ 2 G (Icc 0 (0 + δ))) :
    GtMisc.traceDerivativeSize 0 δ (fun t => F t - G t) ≤
      sourceC1HolderNorm β δ (fun x => F (0 + x) - G (0 + x)) := by
  unfold GtMisc.traceDerivativeSize
  simp only [zero_add] at hF hG ⊢
  have hΔ : ContDiffOn ℝ 1 (fun t => F t - G t) (Icc 0 δ) :=
    (hF.of_le (by norm_num)).sub (hG.of_le (by norm_num))
  refine max_le sourceC1HolderNorm_nonneg ?_
  refine Real.sSup_le ?_ sourceC1HolderNorm_nonneg
  rintro _ ⟨t, ht, rfl⟩
  have h := abs_le_supNorm hΔ (j := 1) le_rfl ht
  rw [iteratedDerivWithin_one] at h
  unfold sourceC1HolderNorm sourceC1Norm
  have := supNorm_nonneg (ℓ := δ) (F := fun t => F t - G t)
  have := (Inv216.norm_two_nonneg_holder (γ := β) (δ := δ)
    (G := derivWithin (fun t => F t - G t) (Icc 0 δ)))
  linarith

/-- Graph node GT-CT-MAIN#contraction, form with the threshold `δ ≤ δ₄(M̂)`
read as its defining inequality `hδ4` (see `gtCtMainContraction` for the node statement): let `Λ < 0`, `α ∈ (½,1)`, `β = α - ½`, `0 < L ≤ 1`, `ψ ∈ 𝒴_α([0,L])`
with `‖ψ‖_𝒴 ≤ M̂`, `K := 9 C_A2 M̂ + 1`, `F₁,F₂ ∈ 𝔅_F(ψ) = {F ∈ C^{2,β}([0,δ]) : F(0) = ψ(0),
‖F‖_{C^{2,β}} ≤ K}`, `δ ≤ min(1, δ₁₄(𝐌_K), 1/𝐌_K, δ_{L1}(𝔨_K), δ_{X1}(𝔨_K,𝔩_K), δ₄(M̂))`,
`(17/32)δ ≤ L` (`0 < δ` is the typing of `[0,δ]`; `δ ≤ δ₄(M̂)` is the hypothesis
`C_{𝒜1}(1344 M̂ 𝔨_K⁴ δ + 2 C_{X1} δ^{1-β}) ≤ ½`, which is the defining property of the largest
`δ₄ ≤ 1 δ`).  `Σ(F_i)` is
the GT-CT-14 solution (it exists, and is the unique class-`𝒰_J` element).  With
`ϱ_i(v) = r_i(v/2,v/2)`, `𝒦(F_i) = S[N_i](0,·)` and `Θ(F_i) = 𝔄⁻¹[ψ∘ϱ_i - 𝒦(F_i)]`:
`|||Θ(F₁) - Θ(F₂)||| ≤ C_{𝒜1}(1344 M̂ 𝔨_K⁴ δ + 2 C_{X1} δ^{1-β}) |||F₁ - F₂||| ≤
½ |||F₁ - F₂|||`, with `|||F||| = ‖F‖_{C^{1,β}} = ‖F‖₀ + ‖F'‖₀ + [F']_β` (sum convention of
CTX-AB1(d)). -/
theorem gtCtMainContraction_of_factor {Λ α L Mhat δ : ℝ} {ψ F₁ F₂ : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (_hL : 0 < L) (_hL1 : L ≤ 1)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδmin : δ ≤ min 1 (min (delta14 (bigM2 Λ (Inv216.ballRadius α Mhat)))
      (min (1 / bigM2 Λ (Inv216.ballRadius α Mhat))
        (min (deltaL1 α (kK Λ α Mhat))
          (GtMisc.deltaX1 (kK Λ α Mhat) (lK Λ α Mhat) (α - 1 / 2))))))
    (hδ4 : ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
      2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) ≤ 1 / 2)
    (hδL : 17 / 32 * δ ≤ L)
    (hF₁ : MemC2Holder (α - 1 / 2) δ F₁) (_hF₁0 : F₁ 0 = ψ 0)
    (hF₁K : ckNorm 2 δ F₁ + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F₁ (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat)
    (hF₂ : MemC2Holder (α - 1 / 2) δ F₂) (_hF₂0 : F₂ 0 = ψ 0)
    (hF₂K : ckNorm 2 δ F₂ + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F₂ (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat) :
    (∃ X : Triple, X ∈ classUJ Λ F₁ 0 δ) ∧ (∃ X : Triple, X ∈ classUJ Λ F₂ 0 δ) ∧
    ∀ X₁ : Triple, X₁ ∈ classUJ Λ F₁ 0 δ → ∀ X₂ : Triple, X₂ ∈ classUJ Λ F₂ 0 δ →
      sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
          GtCore148.centreCorrection δ X₁ v) v -
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
          GtCore148.centreCorrection δ X₂ v) v) ≤
        ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) *
          sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) ∧
      ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) *
          sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) ≤
        1 / 2 * sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) := by
  classical
  set K := Inv216.ballRadius α Mhat with hKdef
  set M := bigM2 Λ K with hMdef
  set k := kK Λ α Mhat with hkdef
  set l := lK Λ α Mhat with hldef
  have hMhat : 0 ≤ Mhat := yNorm_nonneg.trans hψM
  have hK1 : 1 ≤ K := Inv216.ballRadius_ge_one hα.1 hMhat
  have hk4 : 4 ≤ k := kK_ge_four Λ α Mhat
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < l := lK_pos hα hMhat
  have hkdef' : k = max 4 (max |Λ| (K + 1)) := rfl
  have hδ1 : δ ≤ 1 := hδmin.trans (min_le_left _ _)
  have hδ14 : δ ≤ delta14 M := hδmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ ≤ 1 / M :=
    hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδL1 : δ ≤ deltaL1 α (max 4 (max |Λ| (K + 1))) :=
    hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδX1 : δ ≤ GtMisc.deltaX1 k l (α - 1 / 2) :=
    hδmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hβ1 : α - 1 / 2 < 1 := by linarith [hα.2]
  have hF₁c : ContDiffOn ℝ 2 F₁ (Icc 0 (0 + δ)) := by simpa only [zero_add] using hF₁.1
  have hF₂c : ContDiffOn ℝ 2 F₂ (Icc 0 (0 + δ)) := by simpa only [zero_add] using hF₂.1
  have hex : ∀ (F : ℝ → ℝ), MemC2Holder (α - 1 / 2) δ F →
      ckNorm 2 δ F + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) ≤ K →
      ∃ X : Triple, X ∈ classUJ Λ F 0 δ := by
    intro F hF hFK
    have hM4 : 4 ≤ M := Inv216.bigM2_ge_four Λ K
    have hMge : 4 * (1 + |Λ|) ≤ M := by
      have : M = 4 * (1 + |Λ| + K ^ 2) := rfl
      nlinarith [sq_nonneg K]
    have hFc2 : ContDiffOn ℝ 2 F (Icc 0 δ) := hF.1
    have hck : ckNorm 2 δ F ≤ K := by
      have := Inv216.norm_two_nonneg_holder (γ := α - 1 / 2) (δ := δ)
        (G := iteratedDerivWithin 2 F (Icc 0 δ))
      linarith
    have hfC2 : fC2Norm 0 δ F ≤ K := (Inv216.fC2Norm_le_ckNorm hFc2).trans hck
    have hMF : 4 * (1 + |Λ| + fC2Norm 0 δ F ^ 2) ≤ M := by
      have h0 := fC2Norm_nonneg 0 δ F
      have h2 : fC2Norm 0 δ F ^ 2 ≤ K ^ 2 := by nlinarith
      have : M = 4 * (1 + |Λ| + K ^ 2) := rfl
      linarith
    obtain ⟨S, hS, -⟩ := (GtCt14e.gtCt14 Λ hΛ M hMge).2.2 0 δ hδ hδ14
    have hF' : ContDiffOn ℝ 2 F (Icc 0 (0 + δ)) := by simpa only [zero_add] using hFc2
    exact ⟨S F, (hS F hF' hMF).2.2.1⟩
  refine ⟨hex F₁ hF₁ hF₁K, hex F₂ hF₂ hF₂K, ?_⟩
  intro X₁ hX₁ X₂ hX₂
  obtain ⟨hb₁, hκ₁, hZ₁, hc3₁, hc0₁, hc1₁, hc2₁, hmap₁, hd0₁⟩ :=
    centre_facts hΛ hα hδ hδ1 hδ14 hδM hK1 hδL1 hF₁ hF₁K hX₁
  obtain ⟨hb₂, hκ₂, hZ₂, hc3₂, hc0₂, hc1₂, hc2₂, hmap₂, hd0₂⟩ :=
    centre_facts hΛ hα hδ hδ1 hδ14 hδM hK1 hδL1 hF₂ hF₂K hX₂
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
  have hcx : 3700 * (2 * cA α + 4) * k ^ 4 * ell ^ 2 ≤ cX1 Λ α Mhat := by
    unfold cX1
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
      2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2)) * N := by
    refine hTR.trans ?_
    have h1 : 2 * (3700 * (2 * cA α + 4) * k ^ 4 * ell ^ 2) ≤ 2 * cX1 Λ α Mhat := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hE0) hN0
  -- cone radii and CTX-Y3'
  have hδL' : ∀ X : Triple, GtCore148.centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) →
      MapsTo (GtCore148.centreConeRadius X) (Icc 0 δ) (Icc 0 L) := fun X h v hv =>
    (Icc_subset_Icc le_rfl hδL) (h ⟨v, hv, rfl⟩)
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
    (hδL' X₁ hmap₁) (hδL' X₂ hmap₂) (hsup2 X₁ hc2₁)
  -- the cone difference (GT-CT-14L)
  have hcone := coneDiff_ckNorm hδ hδ1 hX₁ hX₂
  have hbX := Ctx202.lower_order_bridge hδ hX₁ hκ₁
  have hbY := Ctx202.lower_order_bridge hδ hX₂ hκ₂
  have hL14 := (GtMisc.gtCt14L (ell₁ := l) (β := α - 1 / 2) hδ hδX1 hF₁c hF₂c hX₁ hX₂ hbX hbY).2
  have hTD := traceDerivativeSize_le (β := α - 1 / 2) hF₁c hF₂c
  rw [hNc] at hTD
  have hD : ckNorm 2 δ (GtCore148.centreConeRadius X₁ - GtCore148.centreConeRadius X₂) ≤
      28 * k ^ 4 * δ * N := by
    have h1 : ckNorm 2 δ (GtCore148.centreConeRadius X₁ - GtCore148.centreConeRadius X₂) ≤
        fieldOrderNorm 2 (deltaJ 0 δ) (fun q => X₁.1 q - X₂.1 q) := hcone
    have h2 : 28 * k ^ 4 * δ * GtMisc.traceDerivativeSize 0 δ (fun t => F₁ t - F₂ t) ≤
        28 * k ^ 4 * δ * N := mul_le_mul_of_nonneg_left hTD (by positivity)
    exact h1.trans (hL14.trans h2)
  have hu_le : sourceY1Norm α δ (ψ ∘ GtCore148.centreConeRadius X₁ -
      ψ ∘ GtCore148.centreConeRadius X₂) ≤ 1344 * Mhat * k ^ 4 * δ * N := by
    have hP : 0 ≤ Mhat * k ^ 4 * δ * N := by positivity
    calc _ ≤ 16 * Mhat * ckNorm 2 δ (GtCore148.centreConeRadius X₁ -
          GtCore148.centreConeRadius X₂) := hY3.2
      _ ≤ 16 * Mhat * (28 * k ^ 4 * δ * N) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 448 * (Mhat * k ^ 4 * δ * N) := by ring
      _ ≤ 1344 * (Mhat * k ^ 4 * δ * N) := by linarith only [hP]
      _ = 1344 * Mhat * k ^ 4 * δ * N := by ring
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
      hψ.1.comp hρc₁ (hδL' X₁ hmap₁)
    have h2 : ContDiffOn ℝ 1 (GtCore148.centreCorrection δ X₁) (Icc 0 δ) := by
      rw [Inv216.centreCorrection_eq]; exact hK₁.1
    exact (h1.of_le (by norm_num)).sub h2
  have hf2 : ContDiffOn ℝ 1 (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
      GtCore148.centreCorrection δ X₂ v) (Icc 0 δ) := by
    have h1 : ContDiffOn ℝ 2 (ψ ∘ GtCore148.centreConeRadius X₂) (Icc 0 δ) :=
      hψ.1.comp hρc₂ (hδL' X₂ hmap₂)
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
      (1344 * Mhat * k ^ 4 * δ + 2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) * N := by
    calc _ ≤ _ := hsub.2
      _ ≤ 1344 * Mhat * k ^ 4 * δ * N + 2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2)) * N :=
          add_le_add hu_le hw_le
      _ = _ := by ring
  have hfinal : sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
        GtCore148.centreCorrection δ X₁ v) v -
      abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
        GtCore148.centreCorrection δ X₂ v) v) ≤
      ctxAb1CA α * (1344 * Mhat * k ^ 4 * δ + 2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) * N := by
    calc _ ≤ _ := hmain
      _ ≤ ctxAb1CA α * ((1344 * Mhat * k ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) * N) := mul_le_mul_of_nonneg_left hsum hA0
      _ = _ := by ring
  exact ⟨hfinal, mul_le_mul_of_nonneg_right hδ4 hN0⟩

/-- Graph node GT-CT-MAIN#contraction (step 4' of GT-CT-MAIN; generic
datum): let `Λ < 0`, `α ∈ (½,1)`, `β = α - ½`, `0 < L ≤ 1`,
`ψ ∈ 𝒴_α([0,L])` with `‖ψ‖_𝒴 ≤ M̂`, `K := 9 C_A2 M̂ + 1`, `𝔨_K := max(4,|Λ|,K+1)`,
`𝔩_K := 4𝔨_K + 2 + 4 C_A K`, `𝐌_K = 4(1+|Λ|+K²)`,
`F₁,F₂ ∈ 𝔅_F(ψ) = {F ∈ C^{2,β}([0,δ]) : F(0) = ψ(0), ‖F‖_{C^{2,β}} ≤ K}`, and
`δ ≤ min(1, δ₁₄(𝐌_K), 1/𝐌_K, δ_{L1}(𝔨_K), δ_{X1}(𝔨_K,𝔩_K), δ₄(M̂))`, `(17/32)δ ≤ L` (`0 < δ` is the
typing of `[0,δ]`).  `Σ(F_i)` is the GT-CT-14 solution (it exists and is the unique class-`𝒰_J`
element).  With `ϱ_i(v) = r_i(v/2,v/2)`, `𝒦(F_i) = S[N_i](0,·)`, `Θ(F_i) = 𝔄⁻¹[ψ∘ϱ_i - 𝒦(F_i)]`
and `|||F||| = ‖F‖_{C^{1,β}} = ‖F‖₀ + ‖F'‖₀ + [F']_β` (sum convention of CTX-AB1(d)):
`|||Θ(F₁) - Θ(F₂)||| ≤ C_{𝒜1}(1344 M̂ 𝔨_K⁴ δ + 2 C_{X1} δ^{1-β}) |||F₁ - F₂||| ≤ ½ |||F₁ - F₂|||`,
`C_{X1} = 3700(2C_A+4)𝔨_K⁴𝔩_K²`. -/
theorem gtCtMainContraction {Λ α L Mhat δ : ℝ} {ψ F₁ F₂ : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hL : 0 < L) (hL1 : L ≤ 1)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδmin : δ ≤ min 1 (min (delta14 (bigM2 Λ (Inv216.ballRadius α Mhat)))
      (min (1 / bigM2 Λ (Inv216.ballRadius α Mhat))
        (min (deltaL1 α (kK Λ α Mhat))
          (min (GtMisc.deltaX1 (kK Λ α Mhat) (lK Λ α Mhat) (α - 1 / 2))
            (delta4 Λ α Mhat))))))
    (hδL : 17 / 32 * δ ≤ L)
    (hF₁ : MemC2Holder (α - 1 / 2) δ F₁) (hF₁0 : F₁ 0 = ψ 0)
    (hF₁K : ckNorm 2 δ F₁ + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F₁ (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat)
    (hF₂ : MemC2Holder (α - 1 / 2) δ F₂) (hF₂0 : F₂ 0 = ψ 0)
    (hF₂K : ckNorm 2 δ F₂ + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F₂ (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat) :
    (∃ X : Triple, X ∈ classUJ Λ F₁ 0 δ) ∧ (∃ X : Triple, X ∈ classUJ Λ F₂ 0 δ) ∧
    ∀ X₁ : Triple, X₁ ∈ classUJ Λ F₁ 0 δ → ∀ X₂ : Triple, X₂ ∈ classUJ Λ F₂ 0 δ →
      sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
          GtCore148.centreCorrection δ X₁ v) v -
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
          GtCore148.centreCorrection δ X₂ v) v) ≤
        ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) *
          sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) ∧
      ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) *
          sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) ≤
        1 / 2 * sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) := by
  have hMhat : 0 ≤ Mhat := yNorm_nonneg.trans hψM
  have hδ4 : δ ≤ delta4 Λ α Mhat := hδmin.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))))
  have hfac := contractionFactor_le_half_of_le_delta4 (Λ := Λ) hα hMhat hδ.le hδ4
  refine gtCtMainContraction_of_factor hΛ hα hL hL1 hψ hψM hδ ?_ hfac hδL hF₁ hF₁0 hF₁K hF₂ hF₂0 hF₂K
  exact hδmin.trans (min_le_min le_rfl (min_le_min le_rfl (min_le_min le_rfl
    (min_le_min le_rfl (min_le_left _ _)))))

end CriticalCollapse.Ctr220
