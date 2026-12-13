module

public import CriticalCollapse.Proofs.Pers251.EtaChoice
public import CriticalCollapse.Proofs.Pers251.VcTrace
public import CriticalCollapse.Proofs.Core239.VcRoot
public import CriticalCollapse.Proofs.Pers251.EtaBar

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: assembly of step 5

Source: L.779-792. The proof of openness uses these definitions, with the remaining analytic obligations stated as explicit premises:
(O1) the datum on `{u₁} × [u₁, b]` lies in `𝒴` in the area-radius parametrisation (L.786);
(O2) the CTX-VC threshold `η̄` is positive and does not increase with `K₂` (L.780);
(O3) `Ψ‴ ∈ C^β` on the restart triangle once it is finite in the centre-normalised gauge (L.791);
(O4) the CTX-VC solution restricts to sub-triangles (`𝒰_J` membership and `Z₂`, L.792 "ε ≤ ε₀′").
Everything else (choice of `η₀`, the CTX-VC inputs, the identification by GT-18′/GT-19, the
return to the model gauge, the far rectangle, the cover and GLUE) is proved.
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi DoubleNull Loc4 ReadyD179
open scoped ENNReal

/--: the centre-normalised cone length is strictly increasing in the model
length (the gauge of the larger triangle is strictly increasing). -/
theorem gtCtPersL_jOpen_cnConeLength_strictMono {Λ R u₁ ℓ₁ ℓ₂ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ₁ : 0 < ℓ₁) (hℓ : ℓ₁ < ℓ₂) (hQD : centreTriangle u₁ (u₁+ℓ₂) ⊆ D) :
    cnConeLength r u₁ ℓ₁ < cnConeLength r u₁ ℓ₂ := by
  have hcb : u₁ < u₁+ℓ₂ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ₂)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif, -, -, -⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 (coneGauge r u₁ ℓ₂)
    (Function.invFunOn (coneGauge r u₁ ℓ₂) (Icc u₁ (u₁+ℓ₂))) (Icc u₁ (u₁+ℓ₂))
    (coneGauge r u₁ ℓ₂ '' Icc u₁ (u₁+ℓ₂)) at hdif
  have h₁ := gtCtPersL_jOpen_cnConeLength_nested hdev hℓ₁ hℓ.le hQD
  have h₂ : u₁ + cnConeLength r u₁ ℓ₂ = coneGauge r u₁ ℓ₂ (u₁+ℓ₂) := by
    unfold cnConeLength
    ring
  have hlt : coneGauge r u₁ ℓ₂ (u₁+ℓ₁) < coneGauge r u₁ ℓ₂ (u₁+ℓ₂) :=
    hdif.strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith

/-- GT-CT-PERS-L#J-open, assembled: `J` is open, given the four
remaining obligations (O1)-(O4) stated as premises (see the module docstring). -/
theorem gtCtPersL_jOpen_of_obligations {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hdatum : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∀ u₁ b : ℝ, 0 ≤ u₁ → u₁ < τ → τ < b → b < a →
        YClass.MemY α (r (u₁,b)) (areaRadiusDatum r φ u₁ b))
    (hpos : ∀ Kp : ℝ, 1 ≤ Kp → 0 < Core239.vcEtaBar Λ α Kp)
    (hanti : ∀ K₁ K₂ : ℝ, 1 ≤ K₁ → K₁ ≤ K₂ →
      Core239.vcEtaBar Λ α K₂ ≤ Core239.vcEtaBar Λ α K₁)
    (hG3 : ∀ u₁ ℓ : ℝ, 0 < ℓ → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      zTwoCn α Ω r φ u₁ ℓ < ⊤ →
      ZClass.holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤)
    (hUJ : ∀ (u₁ δ' δ'' : ℝ) (G : ℝ → ℝ) (Y : GtCt14.Triple), 0 < δ' → δ' ≤ δ'' →
      Y ∈ classUJ Λ G u₁ δ'' → Y ∈ classUJ Λ G u₁ δ')
    (hzmono : ∀ (u₁ δ' δ'' : ℝ) (G : ℝ → ℝ) (Y : GtCt14.Triple), 0 < δ' → δ' ≤ δ'' →
      Y ∈ classUJ Λ G u₁ δ'' → zTwo α (deltaJ u₁ δ') Y ≤ zTwo α (deltaJ u₁ δ'') Y) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ := by
  apply gtCtPersL_jOpen_of_cn_restart hdev hfill hb hd hNorm hα hM haR
  intro τ hτ hfin
  have hK : 0 < K := gtCtPersL_jOpen_K_pos ha hdev hfill hb
  -- choice of η₀ (L.780)
  have h1le : (1:ℝ) ≤ max 1 (centreTraceConstant K M a |Λ| *
      (1 + (truncatedTopTwo α τ Ω r φ).toReal)) + 1 := by
    have := le_max_left (1:ℝ) (centreTraceConstant K M a |Λ| *
      (1 + (truncatedTopTwo α τ Ω r φ).toReal))
    linarith
  obtain ⟨η₀, hη₀, hητ, hsmall⟩ := gtCtPersL_jOpen_eta_choice K M a |Λ| ha hΛ hα.1 hα.2 rfl
    hdev hd hNorm hfill hb hτ hfin (hpos _ h1le) hanti
  set u₁ := τ - η₀ with hu₁
  have hc : 0 ≤ u₁ := by linarith
  have hce : u₁ + η₀ = τ := by rw [hu₁]; ring
  -- the far endpoint b = τ + ε₀′ (L.780)
  set b := (τ + a) / 2 with hb_def
  have hτb : τ < b := by rw [hb_def]; linarith [hτ.2]
  have hba : b < a := by rw [hb_def]; linarith [hτ.2]
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hba
  have hsubB : centreTriangle u₁ b ⊆ lowerRegion a D :=
    fun p hp => hTD ⟨hc.trans hp.1, hp.2.1, hp.2.2⟩
  have hsub0 : centreTriangle u₁ (u₁+η₀) ⊆ lowerRegion a D :=
    fun p hp => hsubB ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
  have hQD0 : centreTriangle u₁ (u₁+η₀) ⊆ D := fun p hp => (hsub0 hp).2.2.2
  have hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b) :=
    gtCtPersL_jOpen_coneRadius_injOn hK hdev hb hsubB
  -- the old triangle Δ(u₁,τ) is finite (L.788)
  have hfin0 : modelTopTwo α (centreTriangle u₁ (u₁+η₀)) Ω r φ < ⊤ := by
    have h := gtCtPersL_jOpen_oldTriangle_finite hdev hfill hτ hc (by linarith) hfin
    rw [← hce] at h
    exact h
  obtain ⟨hlen, -, -, hX⟩ := ctxGc_normalizedClass hΛ hdev hη₀ hsub0
  -- CTX-VC (L.787-790)
  have hF := gtCtPersL_jOpen_vcTrace hΛ hα hdev hη₀ hsub0 hfin0
  have hcone := gtCtPersL_jOpen_vcCone hdev hη₀ hQD0 (by linarith) hinj
  have hgap := gtCtPersL_jOpen_vcGap hK hdev hb hη₀ (by linarith) hsubB
  have hψ := hdatum τ hτ hfin u₁ b hc (by linarith) hτb hba
  obtain ⟨ε, G, Y, hε, -, -, -, hY, -, hdata, -, -, hz, -, -, -, -, -, -⟩ :=
    Core239.ctxVc hΛ hα hlen hF hX hψ le_rfl hcone hgap hsmall
  -- the large triangle Δ(u₁,b) and the restricted length δ′ (L.792, ε ≤ ε₀′)
  have hLpos : 0 < b - u₁ := by linarith
  have hbL : u₁ + (b - u₁) = b := by ring
  have hsubL : centreTriangle u₁ (u₁ + (b - u₁)) ⊆ lowerRegion a D := by
    rw [hbL]; exact hsubB
  have hQDL : centreTriangle u₁ (u₁ + (b - u₁)) ⊆ D := fun p hp => (hsubL hp).2.2.2
  have hδL : 0 < cnConeLength r u₁ (b - u₁) := (ctxGc_normalizedClass hΛ hdev hLpos hsubL).1
  have hδlt : cnConeLength r u₁ η₀ < cnConeLength r u₁ (b - u₁) :=
    gtCtPersL_jOpen_cnConeLength_strictMono hdev hη₀ (by linarith) hQDL
  set δ' := min (cnConeLength r u₁ η₀ + ε) (cnConeLength r u₁ (b - u₁)) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) hδL
  have hδ'le : δ' ≤ cnConeLength r u₁ η₀ + ε := min_le_left _ _
  have hδ'L : δ' ≤ cnConeLength r u₁ (b - u₁) := min_le_right _ _
  have hδ'gt : cnConeLength r u₁ η₀ < δ' := lt_min (by linarith) hδlt
  -- the model length ℓ′ with centre-normalised image δ′
  obtain ⟨ℓ', hℓ', hℓ'L, hℓ'eq⟩ :=
    gtCtPersL_jOpen_nestedLength_exists hdev hLpos hQDL hδ'pos hδ'L
  have hℓ'b : u₁ + ℓ' ≤ b := by linarith
  have hsubℓ' : centreTriangle u₁ (u₁+ℓ') ⊆ lowerRegion a D :=
    fun p hp => hsubB ⟨hp.1, hp.2.1, hp.2.2.trans hℓ'b⟩
  have hηℓ' : η₀ < ℓ' := by
    by_contra hcon
    have hcon' : ℓ' ≤ η₀ := not_lt.mp hcon
    rcases hcon'.lt_or_eq with h | h
    · have := gtCtPersL_jOpen_cnConeLength_strictMono hdev hℓ' h hQD0
      linarith
    · rw [h] at hℓ'eq
      linarith
  -- restriction of the CTX-VC solution to Δ(u₁,u₁+δ′) and identification (L.791)
  have hY' : Y ∈ classUJ Λ G u₁ δ' := hUJ u₁ δ' _ G Y hδ'pos hδ'le hY
  have hdata' : ∀ v ∈ Icc u₁ (u₁ + δ'), Y.2.2 ((v - u₁) / 2, (u₁ + v) / 2) =
      areaRadiusDatum r φ u₁ b (C3xCont212.coneRadius u₁ Y v) :=
    fun v hv => hdata v ⟨hv.1, by linarith [hv.2]⟩
  have hz' : zTwo α (deltaJ u₁ δ') Y < ⊤ :=
    lt_of_le_of_lt (hzmono u₁ δ' _ G Y hδ'pos hδ'le hY) hz
  have huniq : ∀ (O r' φ' : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) O r' φ' →
      HasRegularCentreOn Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) centerLine O r' →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ'),
        partialV (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) r' (t, t) = 1 / 2) →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ'), O (t, t) = 1) →
      (∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ'),
        φ' (u₁, v) = areaRadiusDatum r φ u₁ b (r' (u₁, v))) →
      EqOn r' (Y.1 ∘ rhoTMap) (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) ∧
      EqOn O (fun p => Real.exp (Y.2.1 (rhoTMap p)))
        (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) ∧
      EqOn φ' (Y.2.2 ∘ rhoTMap) (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) := by
    rw [hℓ'eq]
    intro O r' φ' hs hc' hn hO hd'
    exact Core239.ctxVc_frozenUniqueness hΛ hδ'pos hY' hdata' hs hc' hn hO hd'
  have hzY : zTwo α (deltaJ u₁ (cnConeLength r u₁ ℓ')) (Y.1, Y.2.1, Y.2.2) < ⊤ := by
    rw [hℓ'eq]
    exact hz'
  have hzfin : zTwoCn α Ω r φ u₁ ℓ' < ⊤ :=
    gtCtPersL_jOpen_zTwoCn_of_vcUnique hΛ hdev hℓ' hsubℓ' hℓ'b hinj huniq hzY
  have hG3' := hG3 u₁ ℓ' hℓ' hsubℓ' hzfin
  -- the restart triangle Δ(τ-η₀, τ+ε′), ε′ := ℓ′ - η₀ (L.792)
  refine ⟨η₀, ℓ' - η₀, hη₀, hητ, by linarith, by linarith, ?_, ?_⟩
  · have e1 : η₀ + (ℓ' - η₀) = ℓ' := by ring
    rw [e1]
    exact hG3'
  · have e1 : η₀ + (ℓ' - η₀) = ℓ' := by ring
    rw [e1]
    exact hzfin

/-- GT-CT-PERS-L#J-open, with obligation (O2) discharged
(`gtCtPersL_jOpen_vcEtaBar_pos`, `gtCtPersL_jOpen_vcEtaBar_anti`): `J` is open given (O1), (O3), (O4). -/
theorem gtCtPersL_jOpen_of_obligations_O1_O3_O4 {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hdatum : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∀ u₁ b : ℝ, 0 ≤ u₁ → u₁ < τ → τ < b → b < a →
        YClass.MemY α (r (u₁,b)) (areaRadiusDatum r φ u₁ b))
    (hG3 : ∀ u₁ ℓ : ℝ, 0 < ℓ → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      zTwoCn α Ω r φ u₁ ℓ < ⊤ →
      ZClass.holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤)
    (hUJ : ∀ (u₁ δ' δ'' : ℝ) (G : ℝ → ℝ) (Y : GtCt14.Triple), 0 < δ' → δ' ≤ δ'' →
      Y ∈ classUJ Λ G u₁ δ'' → Y ∈ classUJ Λ G u₁ δ')
    (hzmono : ∀ (u₁ δ' δ'' : ℝ) (G : ℝ → ℝ) (Y : GtCt14.Triple), 0 < δ' → δ' ≤ δ'' →
      Y ∈ classUJ Λ G u₁ δ'' → zTwo α (deltaJ u₁ δ') Y ≤ zTwo α (deltaJ u₁ δ'') Y) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ :=
  gtCtPersL_jOpen_of_obligations hΛ ha hdev hfill hb hd hNorm hα hM haR hdatum
    (fun _ hKp => gtCtPersL_jOpen_vcEtaBar_pos Λ α hα hKp)
    (fun _ _ h1 h => gtCtPersL_jOpen_vcEtaBar_anti Λ α hα h1 h) hG3 hUJ hzmono

end CriticalCollapse.Pers251
