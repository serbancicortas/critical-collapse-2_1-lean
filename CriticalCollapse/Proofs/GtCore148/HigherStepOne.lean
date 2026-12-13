module

public import CriticalCollapse.Proofs.GtCore148.HigherTransportV
public import CriticalCollapse.Proofs.GtCore148.HigherLapseTop
public import CriticalCollapse.Proofs.GtCore148.HigherRadiusWords

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull GGGou2

/-- Graph node GT-22#higher-order-induction,
the j=1 step for every k>=2: all second scalar/lapse jets and all third radius jets
are bounded on the original past set. Both Gronwall coefficients are selected
before the development, rectangle and edge second jets, solely from Lambda,
r₀ and the first-order constant. This is a proved intermediate specialization;
it does not assert the still-required general j>=2 steps. -/
theorem gt22_induction_one_of_firstOrder (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ Mu ≥ 0, ∃ Mv ≥ 0,
      ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
        (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsDevelopment k Λ rIn φd D Ω r φ → RectanglePast D S u₁ u₂ v₁ v₂ →
        u₁ ≤ u₂ → v₁ ≤ v₂ → (∀ p ∈ S, r₀ ≤ r p) → FirstOrderBound D S C Ω r φ →
        ∀ Aφ ≥ 0, ∀ Aω ≥ 0,
          (∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D (partialU D φ) p| ≤ Aφ ∧
            |partialV D (partialV D φ) p| ≤ Aφ) →
          (∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
            |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ Aω ∧
            |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Aω) →
          let U := u₂-u₁
          let V := v₂-v₁
          let P := C/(2*r₀)*C
          let T := (Aφ+V*Mu)*Real.exp (Mu*V)+(Aφ+U*Mv)*Real.exp (Mv*U)+P
          let W := Aω+(U+V)*(T*C+C*P+|Λ|/2*C^2)+(C^2+|Λ|/2*C)
          (∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ S,
            |wordPartial D w φ p| ≤ C+T ∧
            |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C+W) ∧
          (∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ S,
            |wordPartial D w r p| ≤
              (C+|Λ|/2*C^2)+(W*C+C^2+C^3+2*C^2*T)+(|Λ|/2*C*(C^2+C))) := by
  obtain ⟨Mu,hMu,hU⟩ := gt22_scalarSecond_past Λ r₀ C hr₀ hC
  obtain ⟨Mv,hMv,hV⟩ := gt22_scalarSecond_v_past Λ r₀ C hr₀ hC
  refine ⟨Mu,hMu,Mv,hMv,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hr hb Aφ hAφ Aω hAω hedgeφ hedgeω
  dsimp only
  let U := u₂-u₁
  let V := v₂-v₁
  let P := C/(2*r₀)*C
  let Bu := (Aφ+V*Mu)*Real.exp (Mu*V)
  let Bv := (Aφ+U*Mv)*Real.exp (Mv*U)
  let T := Bu+Bv+P
  let Q := C^2+|Λ|/2*C
  let B := T*C+C*P+|Λ|/2*C^2
  let W := Aω+(U+V)*B+Q
  have hU0 : 0 ≤ U := sub_nonneg.mpr hu
  have hV0 : 0 ≤ V := sub_nonneg.mpr hv
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hBu : 0 ≤ Bu := by dsimp [Bu]; positivity
  have hBv : 0 ≤ Bv := by dsimp [Bv]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hsub : S ⊆ D := fun _ hp => (H.subset hp).2
  have hm := gt22_mixedSecond_bounds hdev hsub hr₀ hr hC hb
  have hPureU := hU k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hr hb
    Aφ hAφ (fun p hp => (hedgeφ p hp).1)
  have hPureV := hV k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hr hb
    Aφ hAφ (fun p hp => (hedgeφ p hp).2)
  have hMixed : ∀ p ∈ S, |partialU D (partialV D φ) p| ≤ P ∧ |partialV D (partialU D φ) p| ≤ P :=
    fun p hp => ⟨(hm p hp).1,(hm p hp).2.1⟩
  have hPure : ∀ p ∈ S, |partialU D (partialU D φ) p| ≤ T ∧ |partialV D (partialV D φ) p| ≤ T := by
    intro p hp
    exact ⟨(hPureU p hp).trans (by change Bu ≤ T; dsimp [T]; linarith),
      (hPureV p hp).trans (by change Bv ≤ T; dsimp [T]; linarith)⟩
  have hωPure := gt22_lapseSecond_past_top hdev H hr₀ hr hC hP hT hb hMixed hPure hedgeω
  have hωPureW : ∀ p ∈ S,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ W ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ W := by
    intro p hp
    have h0u : Aω+V*B ≤ W := by dsimp [W]; nlinarith [mul_nonneg hU0 hB]
    have h0v : Aω+U*B ≤ W := by dsimp [W]; nlinarith [mul_nonneg hV0 hB]
    exact ⟨((hωPure p hp).1).trans h0u,((hωPure p hp).2).trans h0v⟩
  have hφwords := gt22_secondWord_bound hC hT hb.scalarValue
    (fun p hp => ⟨by linarith [hb.scalarGradient p hp,abs_nonneg (partialV D φ p)],
      by linarith [hb.scalarGradient p hp,abs_nonneg (partialU D φ p)]⟩)
    (fun p hp => ⟨(hPure p hp).1,(hMixed p hp).1.trans (by dsimp [T]; linarith),
      (hMixed p hp).2.trans (by dsimp [T]; linarith),(hPure p hp).2⟩)
  have hωwords := gt22_secondWord_bound hC hW hb.logLapse
    (fun p hp => ⟨hb.incomingLogLapse p hp,hb.outgoingLogLapse p hp⟩)
    (fun p hp => ⟨(hωPureW p hp).1,(hm p hp).2.2.1.trans
      (by change Q ≤ W; dsimp [W]; linarith [mul_nonneg (add_nonneg hU0 hV0) hB]),
      (hm p hp).2.2.2.trans (by change Q ≤ W; dsimp [W]; linarith [mul_nonneg (add_nonneg hU0 hV0) hB]),(hωPureW p hp).2⟩)
  exact ⟨fun w hw p hp => ⟨hφwords w hw p hp,hωwords w hw p hp⟩,
    gt22_radiusThird_all_bounds hdev hsub hC hT hW hb hPure hωPureW⟩

end CriticalCollapse.GtCore148
