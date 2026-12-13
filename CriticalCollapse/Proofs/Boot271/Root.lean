module

public import CriticalCollapse.Proofs.Boot271.Rectangle
public import CriticalCollapse.Proofs.Boot271.Mixed
public import CriticalCollapse.Proofs.Boot271.Initial

@[expose] public section
namespace CriticalCollapse.Boot271
open Set Geom LocRi191 C3xCont212 Gcc258

/-- Graph node GT-CONT-BOOT, DR data form: bare rectangle data give their maximal union development;
for every compact backward-past known/test pair and finite continuous
family satisfying BS0–BS3, P lies in that development and every normalized
functional is at most one half on closure(P minus P0). -/
theorem gtContBoot_rectangle_of_data {k : ℕ} {Λ u₁ u₂ v₁ v₂ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hdata : RectangleData k u₁ u₂ v₁ v₂ XB XL) (hΛ : Λ < 0) :
    ∃ d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ (fun _ => 0) (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
      (fun p => (rectangleDatum u₂ XB XL p).1)
      (fun p => (rectangleDatum u₂ XB XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      d.domain = backwardUnionDomain k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
        ∅ (fun _ => 0) (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2) ∧
      ∀ (P₀ P : Set (ℝ × ℝ)) (m : ℕ) (q : Fin m → (ℝ × ℝ) → ℝ)
        (r₀ r₁ M₀ M₁ : ℝ),
        IsCompact P₀ → IsBPast (kR u₁ u₂ v₁ v₂) P₀ →
        IsCompact P → IsBPast (kR u₁ u₂ v₁ v₂) P → P₀ ⊆ P → P₀ ⊆ d.domain →
        0 < r₀ → 0 < r₁ →
        (∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ P₀))) →
        (∀ p ∈ P₀, r₀ ≤ d.radius p ∧ d.lapse p ≤ M₀) →
        (∀ i, ∀ p ∈ d.domain ∩ closure (P \ P₀),
          tauR u₂ v₁ p = 0 ∨ p ∈ P₀ → q i p ≤ 1) →
        (∀ G, IsCompact G → IsBPast (kR u₁ u₂ v₁ v₂) G →
          P₀ ⊆ G → G ⊆ d.domain ∩ P →
          (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
          ∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1/2) →
        (∀ G, IsCompact G → IsBPast (kR u₁ u₂ v₁ v₂) G →
          P₀ ⊆ G → G ⊆ d.domain ∩ P →
          (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
          ∀ p ∈ G ∩ closure (P \ P₀), r₁ ≤ d.radius p ∧ d.lapse p ≤ M₁) →
        P ⊆ d.domain ∧ ∀ i, ∀ p ∈ closure (P \ P₀), q i p ≤ 1/2 := by
  obtain ⟨d,hm,hu,_⟩ := Rm267.gtContR_of_data hdata hΛ
  refine ⟨d,hm,hu,?_⟩
  intro P₀ P m q r₀ r₁ M₀ M₁ hP₀c hP₀ hPc hP hP₀P hP₀D hr₀ hr₁ hq h0 h1 h2 h3
  exact gtContBoot_typeR d hm hΛ hr₀ hr₁ hP₀c hP₀ hPc hP hP₀P hP₀D q hq h0 h1 h2 h3

/-- Graph node GT-CONT-BOOT, DM data form: bare mixed data give their maximal union development;
BS0–BS3 imply full inclusion and the one-half bounds, with no collar
inclusion, continuation step or global smoothness premise imposed on callers. -/
theorem gtContBoot_mixed_of_data {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ) :
    ∃ d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      d.domain = backwardUnionDomain k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
        centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
        (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2) ∧
      ∀ (P₀ P : Set (ℝ × ℝ)) (m : ℕ) (q : Fin m → (ℝ × ℝ) → ℝ)
        (c₀ c₁ M₀ M₁ : ℝ),
        IsCompact P₀ → IsBPast (kM u₁ uS X₂) P₀ →
        IsCompact P → IsBPast (kM u₁ uS X₂) P → P₀ ⊆ P → P₀ ⊆ d.domain →
        0 < c₀ → 0 < c₁ →
        (∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ P₀))) →
        (∀ p ∈ P₀, c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M₀) →
        (∀ i, ∀ p ∈ d.domain ∩ closure (P \ P₀),
          tauM p = 0 ∨ p ∈ P₀ → q i p ≤ 1) →
        (∀ G, IsCompact G → IsBPast (kM u₁ uS X₂) G →
          P₀ ⊆ G → G ⊆ d.domain ∩ P →
          (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
          ∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1/2) →
        (∀ G, IsCompact G → IsBPast (kM u₁ uS X₂) G →
          P₀ ⊆ G → G ⊆ d.domain ∩ P →
          (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
          ∀ p ∈ G ∩ closure (P \ P₀),
            c₁*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M₁) →
        P ⊆ d.domain ∧ ∀ i, ∀ p ∈ closure (P \ P₀), q i p ≤ 1/2 := by
  obtain ⟨d,hm,hu,_⟩ := Rm267.gtContM_of_data hΛ hdata
  refine ⟨d,hm,hu,?_⟩
  intro P₀ P m q c₀ c₁ M₀ M₁ hP₀c hP₀ hPc hP hP₀P hP₀D hc₀ hc₁ hq h0 h1 h2 h3
  exact gtContBoot_typeM hΛ hdata d hm hc₀ hc₁ hP₀c hP₀ hPc hP hP₀P hP₀D q hq h0 h1 h2 h3

end CriticalCollapse.Boot271
