module

public import CriticalCollapse.Proofs.Pers259.RepairedAreaDatum
public import CriticalCollapse.Proofs.Pers259.RepairedCompetitor
public import CriticalCollapse.Proofs.Pers259.GaugeThird
public import CriticalCollapse.Proofs.Pers259.EtaSmall

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi DoubleNull Loc4 ReadyD179 Pers251
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open: the finite-top₂
initial segment extends strictly to the right. O1 follows from old/far datum gluing and inverse
radius composition; O3 follows from the old/far model cone jets and finite barred Z₂ through
CTX-GC(a). The CTX-VC solution is identified with the development before model-chart GLUE. -/
theorem gtCtPersL_jOpen {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R)
 :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ := by
  have hM : 0 ≤ M := YClass.yNorm_nonneg.trans hNorm
  apply gtCtPersL_jOpen_of_cn_restart hdev hfill hb hd hNorm hα hM haR
  intro τ hτ hfin
  have hK : 0 < K := gtCtPersL_jOpen_K_pos ha hdev hfill hb
  -- choice of η₀ (L.780)
  have h1le : (1:ℝ) ≤ max 1 (centreTraceConstant K M a |Λ| *
      (1 + (truncatedTopTwo α τ Ω r φ).toReal)) + 1 := by
    have := le_max_left (1:ℝ) (centreTraceConstant K M a |Λ| *
      (1 + (truncatedTopTwo α τ Ω r φ).toReal))
    linarith
  obtain ⟨η₀, hη₀, hητ, hηhalf, hsmall⟩ := gtCtPersL_jOpen_eta_choice_small K M a |Λ| ha hΛ hα.1 hα.2 rfl
    hdev hd hNorm hfill hb hτ hfin (gtCtPersL_jOpen_vcEtaBar_pos Λ α hα h1le)
    (fun _ _ h1 h => gtCtPersL_jOpen_vcEtaBar_anti Λ α hα h1 h)
  set u₁ := τ - η₀ with hu₁
  have hc : 0 ≤ u₁ := by linarith
  have hce : u₁ + η₀ = τ := by rw [hu₁]; ring
  -- the far endpoint b = τ + ε₀′ (L.780)
  set b := τ + min ((a-τ)/2) (1/2) with hb_def
  have hτb : τ < b := by rw [hb_def]; exact lt_add_of_pos_right _ (lt_min (by linarith only [hτ.2]) (by norm_num))
  have hba : b < a := by
    have hh := min_le_left ((a-τ)/2) (1/2:ℝ)
    rw [hb_def]
    linarith only [hh,hτ.2]
  have hbhalf : b-τ ≤ 1/2 := by
    have hh := min_le_right ((a-τ)/2) (1/2:ℝ)
    rw [hb_def]
    linarith only [hh]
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
  have hgap := gtCtPersL_jOpen_vcGap hK hdev hb hη₀ (by linarith) hsubB
  have himage := coneRadius_image hK hdev hb (by linarith : u₁ ≤ b) hsubB
  obtain ⟨ψ,hψ,hrep⟩ := gtCtPersL_jOpen_areaRadiusDatum_memY hdev hfill hb hd hNorm hα haR
    hτ hc (by linarith only [hce,hη₀]) hτb hba hfin hinj himage
  have hcone := representative_vcCone hdev hη₀ hQD0 (by linarith) hinj himage hrep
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
  have hY' : Y ∈ classUJ Λ G u₁ δ' := gtCtPersL_jOpen_classUJ_restrict hδ'pos hδ'le hY
  have hdata' : ∀ v ∈ Icc u₁ (u₁ + δ'), Y.2.2 ((v - u₁) / 2, (u₁ + v) / 2) =
      ψ (C3xCont212.coneRadius u₁ Y v) :=
    fun v hv => hdata v ⟨hv.1, by linarith [hv.2]⟩
  have hz' : zTwo α (deltaJ u₁ δ') Y < ⊤ :=
    lt_of_le_of_lt (gtCtPersL_jOpen_zTwo_mono_width hδ'pos hδ'le hY) hz
  have huniq : ∀ (O r' φ' : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) O r' φ' →
      HasRegularCentreOn Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) centerLine O r' →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ'),
        partialV (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ')) r' (t, t) = 1 / 2) →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ'), O (t, t) = 1) →
      (∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ'),
        φ' (u₁, v) = ψ (r' (u₁, v))) →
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
  have hQDℓ' : centreTriangle u₁ (u₁+ℓ') ⊆ D := fun p hp => (hsubℓ' hp).2.2.2
  obtain ⟨-,hsol,hRC,hn,hO⟩ := gtCtPersL_jOpen_cnSolution hdev hℓ' hQDℓ'
  obtain ⟨he1,he2,he3⟩ := huniq _ _ _ hsol hRC hn hO
    (representative_cnDatum hdev hℓ' hQDℓ' hℓ'b hinj himage hrep)
  have hzfin : zTwoCn α Ω r φ u₁ ℓ' < ⊤ :=
    gtCtPersL_jOpen_zTwoCn_of_eq hΛ hdev hℓ' hsubℓ' he1 he2 he3 hzY
  have hℓ'one : ℓ' ≤ 1 := by linarith only [hℓ'b,hbhalf,hce,hηhalf]
  have hG3' := gtCtPersL_jOpen_gauge_third_holder hΛ hdev hfill hb hd hNorm hα haR
    hτ hc (by linarith only [hce,hη₀]) hτb hba hfin hℓ' hℓ'one hℓ'b hzfin
  -- the restart triangle Δ(τ-η₀, τ+ε′), ε′ := ℓ′ - η₀ (L.792)
  refine ⟨η₀, ℓ' - η₀, hη₀, hητ, by linarith, by linarith, ?_, ?_⟩
  · have e1 : η₀ + (ℓ' - η₀) = ℓ' := by ring
    rw [e1]
    exact hG3'
  · have e1 : η₀ + (ℓ' - η₀) = ℓ' := by ring
    rw [e1]
    exact hzfin


end CriticalCollapse.Pers259.Repaired
