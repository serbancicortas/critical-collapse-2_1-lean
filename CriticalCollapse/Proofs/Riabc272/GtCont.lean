module

public import CriticalCollapse.Proofs.Boot271.Root

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 C3xCont212 Gcc258

/-- Graph node GT-CONT: the direct
conjunction, in source order, of U (both data forms), R0, C, R, M and
BOOT (both data forms). U uses the nonempty-family convention of;
R0 and C supply that nonemptiness from bare data. Each component retains
its own source quantifiers and constants. -/
theorem gtCont :
((∀ {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ} (_hΛ : Λ < 0)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (_d₀ : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd),

    (∀ d e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
      EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
        EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
        EqOn d.scalar e.scalar (d.domain ∩ e.domain)) ∧
    ∃ m : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
      m.domain = backwardUnionDomain k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd ∧
      IsMaximalBackwardDevelopment m ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
        d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
          EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
        IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
          EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
          EqOn d.scalar m.scalar d.domain)) ∧
(∀ {k : ℕ} {Λ u₁ uS X₂ : ℝ} (_hΛ : Λ < 0)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (_d₀ : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd),

    (∀ d e : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
      EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
        EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
        EqOn d.scalar e.scalar (d.domain ∩ e.domain)) ∧
    ∃ m : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
      m.domain = backwardUnionDomain k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd ∧
      IsMaximalBackwardDevelopment m ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
        d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
          EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
        IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
          EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
          EqOn d.scalar m.scalar d.domain))) ∧
(∀ {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ} (_h : RectangleData k u₁ u₂ ξ₁ ξ₂ XB XL),

    ∃ aL > 0, ∃ aB > 0,
      ∃ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2),
      d.domain = rectangleCollar u₁ u₂ ξ₁ ξ₂ (u₂-aL) (ξ₁+aB) ∧
      (∃ m : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2),
        IsMaximalBackwardDevelopment m ∧ d.domain ⊆ m.domain ∧
          m.domain = backwardUnionDomain k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
            (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
            (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
            (fun p => (rectangleDatum u₂ XB XL p).1)
            (fun p => (rectangleDatum u₂ XB XL p).2.2)) ∧
      (∀ m : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2),
        IsMaximalBackwardDevelopment m → d.domain ⊆ m.domain)) ∧
(∀ {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (_hΛ : Λ < 0) (_h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ),

    ∃ δc > 0, δc = mixedCentreWidth Λ u₁ uS η a ∧
      ∃ aN > 0, aN ≤ η ∧
        ∃ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
          centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
          (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2),
          d.domain = mixedCollar u₁ uS X₂ δc aN ∧
          ∃ m : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
            centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
            (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2),
            IsMaximalBackwardDevelopment m ∧ d.domain ⊆ m.domain ∧
            m.domain = backwardUnionDomain k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
              centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
              (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2) ∧
            ∃ CN > 0, ∃ rN > 0,
              (∀ p ∈ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)),
                |m.radius p| + |Real.log (m.lapse p)| + |m.scalar p| +
                |partialU m.domain m.radius p| + |partialU m.domain (fun q => Real.log (m.lapse q)) p| +
                |partialU m.domain m.scalar p| + |partialV m.domain m.radius p| +
                |partialV m.domain (fun q => Real.log (m.lapse q)) p| + |partialV m.domain m.scalar p| ≤ CN) ∧
              (∀ p ∈ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)),
                δc/4 ≤ p.2-p.1 → rN ≤ m.radius p)) ∧
(∀ {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ M : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ a₀ Ωd rd φd) (_hmax : IsMaximalBackwardDevelopment d)
    (_hΛ : Λ < 0) (_hr₀ : 0 < r₀)
    {P : Set (ℝ × ℝ)} (_hPc : IsCompact P) (_hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (_hbound : ∀ p ∈ d.domain ∩ P, r₀ ≤ d.radius p ∧ d.lapse p ≤ M),

    P ⊆ d.domain ∧ ContDiffOn ℝ k d.lapse P ∧
      ContDiffOn ℝ (k+1 : ℕ) d.radius P ∧ ContDiffOn ℝ k d.scalar P) ∧
(∀ {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (_hΛ : Λ < 0) (_hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2))
    (_hmax : IsMaximalBackwardDevelopment d),

    ∃ aN > 0, aN ≤ η ∧
      ∀ (P : Set (ℝ × ℝ)) (c₀ M : ℝ), IsCompact P →
        IsBPast (kM u₁ uS X₂) P → 0 < c₀ →
        (∀ p ∈ (d.domain ∩ P) \
          mixedCollar u₁ uS X₂ (mixedCentreWidth Λ u₁ uS η a₀ / 4) (aN / 2),
          c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M) →
        P ⊆ d.domain) ∧
((∀ {k : ℕ} {Λ u₁ u₂ v₁ v₂ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (_hdata : RectangleData k u₁ u₂ v₁ v₂ XB XL) (_hΛ : Λ < 0),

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
        P ⊆ d.domain ∧ ∀ i, ∀ p ∈ closure (P \ P₀), q i p ≤ 1/2) ∧
(∀ {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (_hΛ : Λ < 0) (_hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ),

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
        P ⊆ d.domain ∧ ∀ i, ∀ p ∈ closure (P \ P₀), q i p ≤ 1/2)) := by
  exact ⟨⟨fun {k Λ u₁ u₂ ξ₁ ξ₂} _hΛ =>
      @LocRi191.gtContU_rectangle_of_nonempty k Λ u₁ u₂ ξ₁ ξ₂,
    @LocRi191.gtContU_mixed_of_nonempty⟩,
    @C3xCont212.gtContR0, @Gcc258.gtContC,
    @Rm267.gtContR, @Rm267.gtContM,
    @Boot271.gtContBoot_rectangle_of_data, @Boot271.gtContBoot_mixed_of_data⟩

end CriticalCollapse.Riabc272
