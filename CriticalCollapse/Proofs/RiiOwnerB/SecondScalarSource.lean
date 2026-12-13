module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarActualBound
public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarContinuity

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): the quantitative I2 bound
and its joint continuous extension follow from the complete C0B, C0X,
DUPHI, first-scalar and second-radius predecessor conclusions. Every clause
of every named predecessor is retained. One coefficient precedes both signs,
initial times, source fields and points. -/
theorem riiD2Phi_integral_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
      (∀ p ∈ P,
        |∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
            (t, p.2)| ≤ D * (|p.1| ^ (2 * c ^ 2 + 5 / 2) +
              |p.2| ^ (2 * (n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 : ℝ))) ∧
      ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧
        EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
            (t, p.2)) P := by
  obtain ⟨D, hD, HD⟩ := secondScalar_actual_integral_bound n hn Λ hΛ
    (C₀ + C₂) (1 + P₀) B (by positivity) (by positivity) hB
  refine ⟨D, hD, ?_⟩
  intro c hc uIn huIn O R Φ hsol P hRiiC0B hRiiDuphi hRiiC0X hFirstScalar hRadiusSecond
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1
  have hrad : ∀ p ∈ P, |p.1| / 4 ≤ R p := fun p hp => (hRiiC0B.1 p hp).1.1
  have hrv : ∀ p ∈ P, |partialV P R p| ≤ (C₀ + C₂) *
      (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) := by
    intro p hp
    have H := (hRiiC0B.1 p hp).2.2.1
    have hx : 0 < |p.1| := abs_pos.mpr (hneg p hp).ne
    have hv : 0 < partialV P R p :=
      (by positivity : 0 < C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le H.1
    rw [abs_of_pos hv]
    exact H.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hvv : ∀ p ∈ P, |partialV P (partialV P R) p| ≤ (C₀ + C₂) *
      (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
        (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
        |p.2| ^ (2 * (n : ℝ) - 2)) := by
    intro p hp
    exact (hRadiusSecond.1 p hp).1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hcn : |c| ≤ 1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hh : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hα := SmallB151.two_sub_alphaC_mem n hn c hc
  have hdu : ∀ p ∈ P, |partialU P Φ p| ≤ (1 + P₀) * |p.1| ^ (-1 : ℝ) := by
    intro p hp
    have hg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    have hx : 0 < |p.1| := abs_pos.mpr hg.2.1.ne
    have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hg.2.1]; linarith [huIn.1, hg.1]
    exact duPhi_bound_of_asymptotic hx hx1 hcn (by linarith [hα.1]) hP₀.le (hRiiDuphi.2.1 p hp)
  have hduv := fun p hp => (hFirstScalar.2.1 p hp).2
  refine ⟨HD c hc uIn huIn O R Φ hsol hrad hrv hvv hdu hduv, ?_⟩
  obtain ⟨R₀, U₀, hR₀, eR₀, _, _, hbR₀⟩ := hRiiC0B.2
  obtain ⟨_, _, V₀, _, _, _, _, _, _, _, _, hV₀, eV₀, _, _, _, _, _, _, _⟩ := hRiiC0X
  obtain ⟨A₀, hA₀, eA₀, _⟩ := hRiiDuphi.2.2
  obtain ⟨_, H₀, _, _, hH₀, eH₀⟩ := hFirstScalar.2.2
  obtain ⟨VV₀, _, hVV₀, eVV₀, _, _⟩ := hRadiusSecond.2
  exact secondScalar_actual_integral_extension hn hc hΛ huIn (by positivity : 0 ≤ C₀ + C₂)
    (by positivity : 0 ≤ 1 + P₀) hB.le hsol hR₀ hV₀ hVV₀ hA₀ hH₀
    (fun p hp => (hbR₀ p hp).2.2.1) eR₀ eV₀ eVV₀ eA₀ eH₀ hrad hrv hvv hdu hduv

end CriticalCollapse.RiiOwnerB
