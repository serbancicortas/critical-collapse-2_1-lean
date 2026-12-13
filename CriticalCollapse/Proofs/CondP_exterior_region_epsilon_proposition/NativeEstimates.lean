module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.BondiFromFirstOrder
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeEnergy

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull Elem Geom P66ExtA Remainder

/-- Use a single absolute-size constant for the energy and physical Bondi
estimates. The width in this implication is the supplied common width. -/
theorem exteriorNative_estimates
    {Λ q α η CS CB CC : ℝ} (hΛ : Λ ≤ 0) (hCS : 0 < CS)
    (hCB : 0 ≤ CB) (hCC : 0 < CC) (hq : 0 ≤ q) (hα : α ≤ 2)
    (hη : η ∈ Icc 0 1) (hηq : η ≤ q) (hηα : 0 < 2-α-η) :
    ∃ C > 0, ∀ {a t W ε : ℝ}, a < t → t < 0 → -1 ≤ a →
    W ∈ Ioc (0:ℝ) 1 → ε ∈ Icc (0:ℝ) 1 → |t|^η ≤ ε →
    let Q := exteriorRectangle a t W
    ∀ {D P : Set (ℝ × ℝ)} {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ},
    Q ⊆ D → Q ⊆ P →
    IsDoubleNullSolution 3 Λ D Ωb rb φb → IsDoubleNullSolution 3 Λ P Ω r φ →
    (∀ p ∈ D, 0 < partialV D rb p) → (∀ p ∈ P, 0 < partialV P r p) →
    (∀ p ∈ Q, exteriorComparisonSizeRows q CS D Ωb rb φb p) →
    (∀ p ∈ Q, exteriorComparisonSizeRows q CS P Ω r φ p) →
    (∀ p ∈ Q, let x := |p.1|
      |r p-rb p| ≤ CC*ε*x^(q+2-η) ∧
      |partialU P r p-partialU D rb p| ≤ CC*ε*(x^(2-η)+p.2*x^(q+1-η)) ∧
      |partialU P φ p-(1-ε)*partialU D φb p| ≤ CC*ε*x^(1-α-η) ∧
      |partialV P φ p-(1-ε)*partialV D φb p| ≤ CC*ε*x^(q+1-η)) →
    (∀ p ∈ Q, let x := |p.1|
      |partialV P φ p-(1-ε)*partialV D φb p| ≤ CB*ε*x^(q+1-η) ∧
      |partialU P φ p-(1-ε)*partialU D φb p| ≤ CB*ε*x^(1-α-η) ∧
      |Real.log (Ω p)-Real.log (Ωb p)| ≤ CB*ε*x^(-η) ∧
      |partialV P r p-partialV D rb p| ≤ CB*ε*x^(q+2-η)) →
    (∀ p ∈ Q,
      let x := |p.1|
      let dV := fun z => partialV P φ z - (1-ε)*partialV D φb z
      let dU := fun z => partialU P φ z - (1-ε)*partialU D φb z
      outgoingDifferenceEnergy dV p.1 t p.2 ≤ C*ε^2*x^(2*(q+1-2*η)) ∧
      incomingDifferenceEnergy dU p.1 t p.2 ≤ C*ε^2*x^(2*(2-α-2*η)) ∧
      |Ω p-Ωb p| ≤ C*ε*x^(q-2*η) ∧
      |partialV P r p-partialV D rb p| ≤ C*ε*x^(q+2-2*η)) ∧
    (∀ p ∈ Q,
      let x := |p.1|
      let Γ := lapseGamma P Ω r
      let Γb := lapseGamma D Ωb rb
      let G := lapseGammaBar P r
      let Gb := lapseGammaBar D rb
      let N := partialU P φ
      let Nb := partialU D φb
      |Γ p-Γb p| ≤ C*ε*x^(-2-2*η) ∧
      |bondiDr1 P r Γ p-bondiDr1 D rb Γb p| ≤ C*ε*x^(-3-2*η) ∧
      |bondiDr2 P r Γ p-bondiDr2 D rb Γb p| ≤ C*ε*x^(-4-2*η) ∧
      |G p-Gb p| ≤ C*ε*(x^(2-2*η)+p.2*x^(q+1-2*η)) ∧
      |bondiDr1 P r G p-bondiDr1 D rb Gb p| ≤ C*ε*x^(-1-2*η) ∧
      |bondiDr2 P r G p-bondiDr2 D rb Gb p| ≤ C*ε*x^(-2-2*η) ∧
      |bondiDr1 P r φ p-(1-ε)*bondiDr1 D rb φb p| ≤ C*ε*x^(-1-2*η) ∧
      |bondiDr2 P r φ p-(1-ε)*bondiDr2 D rb φb p| ≤ C*ε*x^(-2-2*η) ∧
      |N p-(1-ε)*Nb p| ≤ C*ε*x^(1-α-2*η) ∧
      |bondiDr1 P r N p-(1-ε)*bondiDr1 D rb Nb p| ≤ C*ε*x^(-2-2*η)) := by
  obtain ⟨CE,hCE,hEnergy⟩ := exteriorNative_energyRows (q := q) (α := α) hη.1
    (by linarith only [hηq]) hηα hCB hCS.le
  obtain ⟨CD,hCD,hBondi⟩ := exteriorComparison_bondi_of_firstOrder hCS hCB hCC
    hq hα hη hηq hΛ
  let C := max CE CD
  refine ⟨C,hCE.trans_le (le_max_left _ _),?_⟩
  intro a t W ε hat ht ha hW hε hDecay Q D P Ωb rb φb Ω r φ hD hP
    hDB hPT hPosB hPos hSizeB hSize hFirst hPoint
  have hε₀ : 0 ≤ ε := hε.1
  have hBounds (p : ℝ × ℝ) (hp : p ∈ Q) :
      0 < Ωb p ∧ 0 < Ω p ∧ Ωb p ≤ CS*|p.1|^q ∧ Ω p ≤ CS*|p.1|^q := by
    exact ⟨hDB.2.2.2.2.2.1 p (hD hp),hPT.2.2.2.2.2.1 p (hP hp),
      (hSizeB p hp).2.2.2.2.2.2.2.1,(hSize p hp).2.2.2.2.2.2.2.1⟩
  have hE := hEnergy hat.le ht ha ⟨hW.1.le,hW.2⟩ hε.1 hBounds hPoint
  have hB := hBondi hat ht ha hW hε hDecay hD hP hDB hPT hPosB hPos
    hSizeB hSize hFirst hPoint (2*η) (Or.inr rfl)
  have widen {z w : ℝ} (h : z ≤ CE*w) (hw : 0 ≤ w) : z ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  have widenB {z w : ℝ} (h : z ≤ CD*w) (hw : 0 ≤ w) : z ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨e₁,e₂,e₃,e₄⟩ := hE p hp
    rw [mul_assoc] at e₁ e₂ e₃ e₄
    simp only [mul_assoc]
    exact ⟨widen e₁ (by positivity),widen e₂ (by positivity),
      widen e₃ (by positivity),widen e₄ (by positivity)⟩
  · intro p hp
    have hv := hp.2.1
    obtain ⟨b₀,b₁,b₂,g₀,g₁,g₂,f₁,f₂,n₀,n₁⟩ := hB p hp
    simp only [mul_assoc]
    exact ⟨widenB b₀ (by positivity),widenB b₁ (by positivity),widenB b₂ (by positivity),
      widenB g₀ (by positivity),widenB g₁ (by positivity),widenB g₂ (by positivity),
      widenB f₁ (by positivity),widenB f₂ (by positivity),widenB n₀ (by positivity),
      widenB n₁ (by positivity)⟩

end CriticalCollapse.Cond
