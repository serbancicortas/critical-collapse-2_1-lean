module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarSource
public import CriticalCollapse.Proofs.RiiOwnerB.B8Source

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): the full I2 estimate and
joint extension, together with the source B8 interpolation on the actual
matching curve. One positive coefficient works for both conclusions before
both signs and all source fields and points. The named predecessor types
are complete; their instantiation remains explicit. -/
theorem riiD2Phi_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C₀ P₀ B C₂ : ℝ) (hC₀ : 0 < C₀) (hP₀ : 0 < P₀) (hB : 0 < B) (hC₂ : 0 < C₂) :
    ∃ D > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ O R Φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ →
      let P := regionIIV n c Λ uIn
      (hRiiC0B : (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C₀ *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C₀ * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ)) →
      (hRiiDuphi :
        0 < P₀ ∧
        (∀ p ∈ P, |partialU P Φ p - c / (|p.1|)| ≤ P₀ * |p.1| ^ (1 - alphaC c)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F (partialU P Φ) P ∧
          ∀ p ∈ coneC0Minus uIn, |F p - c / (|p.1|)| ≤ P₀ * |p.1| ^ (1 - alphaC c)) →
    (hRiiC0X : ∃ R_X G₀ V₀ W₀ M₀ : ℝ × ℝ → ℝ,
      ContinuousOn R_X (P ∪ coneC0Minus uIn) ∧ EqOn R_X R P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, |p.1| / 4 ≤ R_X p ∧ R_X p ≤ |p.1| ∧ 0 < R_X p) ∧
      ContinuousOn G₀ (P ∪ coneC0Minus uIn) ∧
      EqOn G₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < G₀ p) ∧
      ContinuousOn V₀ (P ∪ coneC0Minus uIn) ∧ EqOn V₀ (partialV P R) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < V₀ p) ∧
      ContinuousOn W₀ (P ∪ coneC0Minus uIn) ∧ EqOn W₀ (fun p => Real.sqrt (O p)) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < W₀ p) ∧
      ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧ EqOn M₀ (partialU P (partialV P R)) P ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ G₀ p ∧
          G₀ p ≤ C₀ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ V₀ p ∧
          V₀ p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ W₀ p ^ 2 ∧ W₀ p ^ 2 ≤ C₀ * |p.1| ^ (c ^ 2))) →
      (hFirstScalar : (∀ p ∈ P,
        Real.sqrt (R p) * partialV P Φ p =
          Real.sqrt (R (uCurve c Λ (-|p.2| ^ (2 * n)), p.2)) *
            partialV P Φ (uCurve c Λ (-|p.2| ^ (2 * n)), p.2) -
          ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
            (1 / (2 * Real.sqrt (R (t, p.2)))) * partialV P R (t, p.2) * partialU P Φ (t, p.2)) ∧
      (∀ p ∈ P,
        |partialV P Φ p| ≤
          B * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |partialU P (partialV P Φ) p| ≤ B *
          (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2))) ∧
      ∃ B₀ H₀ : ℝ × ℝ → ℝ,
        ContinuousOn B₀ (P ∪ coneC0Minus uIn) ∧ EqOn B₀ (partialV P Φ) P ∧
        ContinuousOn H₀ (P ∪ coneC0Minus uIn) ∧ EqOn H₀ (partialU P (partialV P Φ)) P) →
      (hRadiusSecond :
        (∀ p ∈ P,
          |partialV P (partialV P R) p| ≤ C₂ *
            (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
              (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
              |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          |partialU P (partialU P R) p| ≤ C₂ * |p.1|) ∧
        ∃ VV₀ UU₀ : ℝ × ℝ → ℝ,
          ContinuousOn VV₀ (P ∪ coneC0Minus uIn) ∧ EqOn VV₀ (partialV P (partialV P R)) P ∧
          ContinuousOn UU₀ (P ∪ coneC0Minus uIn) ∧ EqOn UU₀ (partialU P (partialU P R)) P) →
      ((∀ p ∈ P,
        |∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
            (t, p.2)| ≤ D * (|p.1| ^ (2 * c ^ 2 + 5 / 2) +
              |p.2| ^ (2 * (n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 : ℝ))) ∧
      ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧
        EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
            (t, p.2)) P) ∧
      ∀ p ∈ P,
        |p.1| ^ (c ^ 2) * (|p.2| ^ ((n : ℝ) - 1) *
          |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) ≤
        D * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * c ^ 2 + 1)) := by
  obtain ⟨DI, hDI, HI⟩ := riiD2Phi_integral_of_inputs n hn Λ hΛ C₀ P₀ B C₂ hC₀ hP₀ hB hC₂
  obtain ⟨DB, hDB, HB⟩ := b8_actual_source n hn Λ hΛ
  refine ⟨max DI DB, hDI.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn huIn O R Φ hsol P hRiiC0B hRiiDuphi hRiiC0X hFirstScalar hRadiusSecond
  have H := HI c hc uIn huIn O R Φ hsol hRiiC0B hRiiDuphi hRiiC0X hFirstScalar hRadiusSecond
  refine ⟨⟨?_, H.2⟩, ?_⟩
  · intro p hp
    exact (H.1 p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro p hp
    exact (HB c hc uIn huIn p hp).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CriticalCollapse.RiiOwnerB
