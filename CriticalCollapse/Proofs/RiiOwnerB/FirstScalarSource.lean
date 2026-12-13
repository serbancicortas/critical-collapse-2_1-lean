module

public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarBounds
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1752–1759): the full literal transport formula, both estimates and
both joint continuous extensions on the actual source chart. All clauses
of the named C0B, DUPHI and C0-estimates predecessors are retained; the
matching-trace vanishing and integrable majorant are proved internally.
One quantitative coefficient precedes both signs, initial times and fields. -/
theorem dVPhiFirstDerivatives_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (C₀ P₀ : ℝ) (hC₀ : 0 < C₀) (hP₀ : 0 < P₀) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ →
      HasCurveCData c Λ uIn (regionII c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (w p)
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
      (hC0EstimatesII :
        (∀ p ∈ P,
          (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1|) ∧
          (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
              O p / partialV P R p ∧
            O p / partialV P R p ≤ C₀ *
              (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
            partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2))) ∧
        ∃ rE uE gE vE oE mE : ℝ × ℝ → ℝ,
          ContinuousOn rE (P ∪ coneC0Minus uIn) ∧ EqOn rE R P ∧
          ContinuousOn uE (P ∪ coneC0Minus uIn) ∧ EqOn uE (partialU P R) P ∧
          ContinuousOn gE (P ∪ coneC0Minus uIn) ∧ EqOn gE (fun p => O p / partialV P R p) P ∧
          ContinuousOn vE (P ∪ coneC0Minus uIn) ∧ EqOn vE (partialV P R) P ∧
          ContinuousOn oE (P ∪ coneC0Minus uIn) ∧ EqOn oE (fun p => Real.sqrt (O p)) P ∧
          ContinuousOn mE (P ∪ coneC0Minus uIn) ∧ EqOn mE (partialU P (partialV P R)) P) →
      (∀ p ∈ P,
        Real.sqrt (R p) * partialV P Φ p =
          Real.sqrt (R (uCurve c Λ (-|p.2| ^ (2 * n)), p.2)) *
            partialV P Φ (uCurve c Λ (-|p.2| ^ (2 * n)), p.2) -
          ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
            (1 / (2 * Real.sqrt (R (t, p.2)))) * partialV P R (t, p.2) * partialU P Φ (t, p.2)) ∧
      (∀ p ∈ P,
        |partialV P Φ p| ≤
          C * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |partialU P (partialV P Φ) p| ≤ C *
          (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2))) ∧
      ∃ B₀ H₀ : ℝ × ℝ → ℝ,
        ContinuousOn B₀ (P ∪ coneC0Minus uIn) ∧ EqOn B₀ (partialV P Φ) P ∧
        ContinuousOn H₀ (P ∪ coneC0Minus uIn) ∧ EqOn H₀ (partialU P (partialV P Φ)) P
 := by
  obtain ⟨C, hC, HB⟩ := dVPhi_first_pointwise_of_inputs n hn Λ hΛ A hA C₀ P₀ hC₀ hP₀
  refine ⟨C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ hsol hdata P w R O Φ hRiiC0B hRiiDuphi hC0EstimatesII
  have HB' := HB c hc uIn huIn Ω2 r φ hsol hdata hRiiC0B hRiiDuphi
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hsol
  obtain ⟨R₀, U₀, hR₀, eR₀, hU₀, eU₀, hbR₀⟩ := hRiiC0B.2
  obtain ⟨A₀, hA₀, eA₀, _⟩ := hRiiDuphi.2.2
  obtain ⟨_, _, _, V₀, _, _, _, _, _, _, _, _, hV₀, eV₀, _, _, _, _⟩ := hC0EstimatesII.2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn : |c| ≤ 1 := by
    have hh : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hα := SmallB151.two_sub_alphaC_mem n hn c hc
  have hdu : ∀ p ∈ P, |partialU P Φ p| ≤ (1 + P₀) * |p.1| ^ (-1 : ℝ) := by
    intro p hp
    have hg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    have hx : 0 < |p.1| := abs_pos.mpr hg.2.1.ne
    have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hg.2.1]; linarith [huIn.1, hg.1]
    exact duPhi_bound_of_asymptotic hx hx1 hcn (by linarith [hα.1]) hP₀.le (hRiiDuphi.2.1 p hp)
  have hrv : ∀ p ∈ P, |partialV P R p| ≤
      C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) := by
    intro p hp
    have hh := hRiiC0B.1 p hp
    have hx : 0 < |p.1| := abs_pos.mpr
      ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1.ne
    have hpos : 0 < partialV P R p :=
      (by positivity : 0 < C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le hh.2.2.1.1
    rw [abs_of_pos hpos]
    exact hh.2.2.1.2
  obtain ⟨B₀, H₀, hB₀, eB₀, hH₀, eH₀⟩ := firstScalar_continuous_extensions hn hc hΛ huIn
    hC₀.le (by positivity : 0 ≤ 1 + P₀) hchart hR₀ hU₀ hV₀ hA₀ eR₀ eU₀ eV₀ eA₀
    (fun p hp => (hbR₀ p hp).2.2.1)
    (fun p hp => ⟨(hRiiC0B.1 p hp).1.1, (hRiiC0B.1 p hp).1.2.1⟩) hrv hdu
    (fun p hp => (HB' p hp).1)
  refine ⟨?_, HB', B₀, H₀, hB₀, eB₀, hH₀, eH₀⟩
  intro p hp
  exact (regionII_transport_formulas hn hc hΛ O R Φ hchart
    (fun p hp => (hRiiC0B.1 p hp).1.2.2) hp).1

end CriticalCollapse.RiiOwnerB
