module

public import CriticalCollapse.Proofs.Mga268.NonVacuity

@[expose] public section

namespace CriticalCollapse.Mga268
open Set GtChain176 Gt21Fix188

/-- Graph node GT-MAX2: for negative
Lambda and a positive cone with C3 datum, or C2,alpha datum for the supplied
alpha greater than one half, a classical C2 development exists; the union of
all such developments is a development; its fields give the unique maximal
development; and every maximal development equals that union and agrees
with its fields. The union fields are the landed domain-indexed fields:
their total representatives are arbitrary away from the union domain. -/
theorem gtMax2 {Λ rIn : ℝ} {φd : ℝ → ℝ}
    (hΛ : Λ < 0) (hr : 0 < rIn)
    (hφ : ContDiffOn ℝ 3 φd (Icc 0 rIn) ∨
      ∃ α : ℝ, 1 / 2 < α ∧ YClass.MemC2Holder α rIn φd) :
    (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ rIn φd D Ω r φ) ∧
    (∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 2 Λ rIn φd (unionDomain 2 Λ rIn φd) Ω r φ ∧
      IsMaximalDevelopment 2 Λ rIn φd (unionDomain 2 Λ rIn φd) Ω r φ ∧
      ∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain 2 Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' 2 Λ rIn φd p hp) ∧
    (∀ Ω r φ : ℝ × ℝ → ℝ,
      (∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain 2 Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' 2 Λ rIn φd p hp) →
      IsMaximalDevelopment 2 Λ rIn φd (unionDomain 2 Λ rIn φd) Ω r φ) ∧
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ rIn φd D Ω r φ →
      D = unionDomain 2 Λ rIn φd ∧
      ∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain 2 Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' 2 Λ rIn φd p hp := by
  have hex := Slab266.gtLe hΛ hr hφ
  have hU := Gt21Fix188.gt21 hex
  exact ⟨hex, gt21_exists_union hex, hU.2.1.1, hU.2.1.2⟩

/-- Graph node GT-MAX2: the usual
existential maximal-development interface, with equality of every maximal
domain and all three fields on that domain. This is a direct consequence
of the union statement and requires no extra premise. -/
theorem gtMax2_exists_unique {Λ rIn : ℝ} {φd : ℝ → ℝ}
    (hΛ : Λ < 0) (hr : 0 < rIn)
    (hφ : ContDiffOn ℝ 3 φd (Icc 0 rIn) ∨
      ∃ α : ℝ, 1 / 2 < α ∧ YClass.MemC2Holder α rIn φd) :
    ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ rIn φd D Ω r φ ∧
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ rIn φd D' Ω' r' φ' →
        D' = D ∧ EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
  obtain ⟨_, ⟨Ω, r, φ, _, hmax, he⟩, _, hall⟩ := gtMax2 hΛ hr hφ
  refine ⟨unionDomain 2 Λ rIn φd, Ω, r, φ, hmax, ?_⟩
  intro D' Ω' r' φ' hmax'
  obtain ⟨hD, he'⟩ := hall D' Ω' r' φ' hmax'
  have hfields (p : ℝ × ℝ) (hp : p ∈ unionDomain 2 Λ rIn φd) :
      (Ω' p, r' p, φ' p) = (Ω p, r p, φ p) := (he' p hp).trans (he p hp).symm
  exact ⟨hD, fun p hp => congrArg Prod.fst (hfields p hp),
    fun p hp => congrArg (fun x => x.2.1) (hfields p hp),
    fun p hp => congrArg (fun x => x.2.2) (hfields p hp)⟩

end CriticalCollapse.Mga268
