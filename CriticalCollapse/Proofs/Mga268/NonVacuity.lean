module

public import CriticalCollapse.Proofs.Slab266.LocalExistence
public import CriticalCollapse.Proofs.Gt21Fix188.Main

@[expose] public section

namespace CriticalCollapse.Mga268
open Set GtChain176 Gt21Fix188

/-- Graph node MG-APP#non-vacuity: the given
C3 area-radius datum on the positive finite cone has a classical C2 development.
Here `Rε` and `φdε` are the source's radius and model datum at any fixed
`ε ∈ (0, ε₁)`. The positive radius is part of the nontrivial cone in
; Lambda is negative throughout MASS-GAP. -/
theorem mgApp_nonVacuity_of_posRadius {Λ Rε : ℝ} {φdε : ℝ → ℝ}
    (hΛ : Λ < 0) (hRε : 0 < Rε)
    (hφ : ContDiffOn ℝ 3 φdε (Icc 0 Rε)) :
    ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ Rε φdε D Ω r φ := by
  exact Slab266.gtLe hΛ hRε (Or.inl hφ)

/-- Graph node MG-APP#non-vacuity: under exactly
the stated C3 datum premise and the standing negative Lambda, existence
is equivalent to positivity of the source cone radius. The reverse direction
is GT-LE; the forward direction is part of the frozen development predicate.
This identifies the geometric input omitted from the literal node block. -/
theorem mgApp_nonVacuity_iff_posRadius {Λ Rε : ℝ} {φdε : ℝ → ℝ}
    (hΛ : Λ < 0) (hφ : ContDiffOn ℝ 3 φdε (Icc 0 Rε)) :
    (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ Rε φdε D Ω r φ) ↔ 0 < Rε := by
  constructor
  · rintro ⟨D, Ω, r, φ, hd⟩
    exact hd.1
  · intro hRε
    exact mgApp_nonVacuity_of_posRadius hΛ hRε hφ

/-- Graph node MG-APP#non-vacuity, contract diagnostic: at zero outer
radius even the smooth zero datum has no development in the frozen model.
The intended source cone excludes this case, but its positivity is not
an explicit premise in the node's current SOURCE_HYPOTHESES. -/
theorem mgApp_nonVacuity_zeroRadius :
    ContDiffOn ℝ 3 (fun _ : ℝ => (0 : ℝ)) (Icc 0 0) ∧
    ¬ ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 (-1) 0 (fun _ => 0) D Ω r φ := by
  refine ⟨contDiffOn_const, ?_⟩
  rintro ⟨D, Ω, r, φ, hd⟩
  exact (lt_irrefl (0 : ℝ)) hd.1

/-- Graph node GT-21: the domain-indexed
union fields have total representatives carrying the maximal development.
The total representatives are only identified on D*. Off D* the construction
uses an already supplied development's total fields, with no exported values. -/
theorem gt21_exists_union {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    (hex : ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ R φd D Ω r φ) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment k Λ R φd (unionDomain k Λ R φd) Ω r φ ∧
      IsMaximalDevelopment k Λ R φd (unionDomain k Λ R φd) Ω r φ ∧
      ∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ R φd),
        (Ω p, r p, φ p) = unionFields' k Λ R φd p hp := by
  classical
  have hU := Gt21Fix188.gt21 hex
  obtain ⟨D₀, Ω₀, r₀, φ₀, _⟩ := hex
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := Function.extend
    (Subtype.val : unionDomain k Λ R φd → ℝ × ℝ)
    (fun p => unionFields' k Λ R φd p.val p.property)
    (fun p => (Ω₀ p, r₀ p, φ₀ p))
  have hF (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ R φd) :
      F p = unionFields' k Λ R φd p hp := by
    exact Function.Injective.extend_apply Subtype.val_injective _ _ ⟨p, hp⟩
  have he : ∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ R φd),
      ((F p).1, (F p).2.1, (F p).2.2) = unionFields' k Λ R φd p hp := by
    intro p hp
    simpa only [Prod.eta] using hF p hp
  exact ⟨fun p => (F p).1, fun p => (F p).2.1, fun p => (F p).2.2,
    hU.1 _ _ _ he, hU.2.1.1 _ _ _ he, he⟩

/-- Graph node MG-APP#non-vacuity: the
non-vacuous C2 development family has a maximal member, and every maximal
member has exactly the union domain and the same fields there. This discharges
the parenthetical unique-maximal-development clause using GT-21. -/
theorem mgApp_nonVacuity_maximal_of_posRadius {Λ Rε : ℝ} {φdε : ℝ → ℝ}
    (hΛ : Λ < 0) (hRε : 0 < Rε)
    (hφ : ContDiffOn ℝ 3 φdε (Icc 0 Rε)) :
    (∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ Rε φdε (unionDomain 2 Λ Rε φdε) Ω r φ) ∧
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ Rε φdε D Ω r φ →
      D = unionDomain 2 Λ Rε φdε ∧
      ∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain 2 Λ Rε φdε),
        (Ω p, r p, φ p) = unionFields' 2 Λ Rε φdε p hp := by
  have hex := mgApp_nonVacuity_of_posRadius hΛ hRε hφ
  obtain ⟨Ω, r, φ, _, hmax, _⟩ := gt21_exists_union hex
  exact ⟨⟨Ω, r, φ, hmax⟩, (Gt21Fix188.gt21 hex).2.1.2⟩

end CriticalCollapse.Mga268
