module

public import CriticalCollapse.Proofs.BdFam.LandedBackground
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section
namespace CriticalCollapse.BdFam.Landed
open Set Gt36

/-- Graph nodes BD-R and BD-GBAR, full background C0 interface
(manuscript L.1685-1693). The landed source theorem supplies every
comparison and all six continuous extensions. On any closed source
chart carrying a classical C2 solution, the frozen derivatives and
Bondi quotient realize those extensions. The standing curve-data A
precedes the source cutoff and common comparison constant. -/
theorem backgroundC0_full_closed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S Ω2 r φ → HasCenterData S (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      ∀ (D : Set (ℝ × ℝ)) (O R F : ℝ × ℝ → ℝ),
      P ⊆ D → D ⊆ closure P → IsDoubleNullSolution 2 Λ D O R F →
      EqOn O (fun p => (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (Eiib299.chartW n p)) P →
      EqOn R (fun p => r (Eiib299.chartW n p)) P → (∀ p ∈ D, p.1 ≠ 0) →
      (∀ p ∈ D,
        C⁻¹ * |p.1| ≤ R p ∧ R p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ (2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
          bondiGamma D O R p ∧
        bondiGamma D O R p ≤ C *
          (|p.1| ^ (2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV D R p ∧
        partialV D R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
      ContinuousOn R D ∧ ContinuousOn (partialU D R) D ∧
      ContinuousOn (bondiGamma D O R) D ∧ ContinuousOn (partialV D R) D ∧
      ContinuousOn (fun p => Real.sqrt (O p)) D ∧
      ContinuousOn (partialU D (partialV D R)) D := by
  obtain ⟨U, hU, B, hB, H⟩ := RiiOwnerB.c0EstimatesII_of_centerData n hn Λ hΛ A hA
  let C := max 4 B
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hBC : B ≤ C := le_max_right _ _
  have hInv : C⁻¹ ≤ B⁻¹ := (inv_le_inv₀ hC hB).2 hBC
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ S hRaw hCenter hCurve P D O R F hPD hDense hSol eO eR hu
  have hSource := (H c hc uIn huIn Ω2 r φ hRaw hCenter hCurve).2.1
  have hR2 : ContDiffOn ℝ 2 R D := hSol.2.2.2.1.of_le (by norm_num)
  have hRestrict := scalar_derivatives_restrict hPD
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1 hSol.2.1 hR2 eR
  have hR : ContinuousOn R D := hR2.continuousOn
  have hO : ContinuousOn O D := hSol.2.2.1.continuousOn
  have hV : ContinuousOn (partialV D R) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) hR2 hSol.2.1).continuousOn
  have hX (t : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ t) D :=
    continuous_fst.continuousOn.abs.rpow_const
      (fun p hp => Or.inl (abs_ne_zero.mpr (hu p hp)))
  have hY : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (2 * (n : ℝ) - 1)) D :=
    continuous_snd.continuousOn.abs.rpow_const (fun _ _ => Or.inr (by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith))
  have hWeight : ContinuousOn (fun p : ℝ × ℝ =>
      |p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) D := (hX _).add hY
  have hVlow : ∀ p ∈ D,
      B⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV D R p :=
    le_on_closed_chart hPD hDense (continuousOn_const.mul hWeight) hV (by
      intro p hp
      rw [hRestrict.1 hp]
      exact (hSource p hp).2.2.1.1)
  have hVpos : ∀ p ∈ D, 0 < partialV D R p := by
    intro p hp
    have hx : 0 < |p.1| := abs_pos.mpr (hu p hp)
    exact (by positivity : 0 < B⁻¹ *
      (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le (hVlow p hp)
  have hG : ContinuousOn (bondiGamma D O R) D :=
    hO.div hV (fun p hp => (hVpos p hp).ne')
  have hGammaWeight : ContinuousOn (fun p : ℝ × ℝ =>
      (|p.1| ^ (2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) D :=
    ((hX 2).add (hY.mul (hX _))).inv₀ (by
      intro p hp
      have hx : 0 < |p.1| := abs_pos.mpr (hu p hp)
      exact (by positivity : 0 < |p.1| ^ (2 : ℝ) +
        |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2)).ne')
  have hGsource : ∀ p ∈ P, bondiGamma D O R p =
      ((2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (Eiib299.chartW n p)) /
        partialV P (fun q => r (Eiib299.chartW n q)) p := by
    intro p hp
    change O p / partialV D R p = _
    rw [eO hp, hRestrict.1 hp]
  have hGlow := le_on_closed_chart hPD hDense
    ((continuousOn_const (c := B⁻¹)).mul hGammaWeight) hG (by
      intro p hp
      rw [hGsource p hp]
      simpa only [Pi.mul_apply, Real.rpow_natCast, Real.rpow_two] using (hSource p hp).2.1.1)
  have hGupp := le_on_closed_chart hPD hDense hG
    ((continuousOn_const (c := B)).mul hGammaWeight) (by
      intro p hp
      rw [hGsource p hp]
      simpa only [Pi.mul_apply, Real.rpow_natCast, Real.rpow_two] using (hSource p hp).2.1.2)
  have hVupp := le_on_closed_chart hPD hDense hV
    (continuousOn_const.mul hWeight) (by
      intro p hp
      rw [hRestrict.1 hp]
      exact (hSource p hp).2.2.1.2)
  have hOlow := le_on_closed_chart hPD hDense (continuousOn_const.mul (hX (c ^ 2))) hO (by
    intro p hp
    rw [eO hp]
    exact (hSource p hp).2.2.2.1)
  have hOupp := le_on_closed_chart hPD hDense hO (continuousOn_const.mul (hX (c ^ 2))) (by
    intro p hp
    rw [eO hp]
    exact (hSource p hp).2.2.2.2)
  have hRlow := le_on_closed_chart hPD hDense
    (continuous_fst.continuousOn.abs.div_const 4) hR (by
      intro p hp
      rw [eR hp]
      exact (hSource p hp).1.1)
  have hRupp := le_on_closed_chart hPD hDense hR continuous_fst.continuousOn.abs (by
    intro p hp
    rw [eR hp]
    exact (hSource p hp).1.2)
  refine ⟨?_, hR, ?_, hG, hV, hO.sqrt, ?_⟩
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hInv4 : C⁻¹ ≤ (4 : ℝ)⁻¹ :=
        (inv_le_inv₀ hC (by norm_num)).2 (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right hInv4 (abs_nonneg _)).trans
        (by simpa only [div_eq_mul_inv, mul_comm] using hRlow p hp)
    · have h1C : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
      exact (hRupp p hp).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1C (abs_nonneg p.1))
    · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hGlow p hp)
    · exact (hGupp p hp).trans (mul_le_mul_of_nonneg_right hBC (by positivity))
    · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hVlow p hp)
    · exact (hVupp p hp).trans (mul_le_mul_of_nonneg_right hBC (by positivity))
    · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hOlow p hp)
    · exact (hOupp p hp).trans (mul_le_mul_of_nonneg_right hBC (by positivity))
  · exact (DoubleNull.contDiffOn_partialU (n := 1) hR2 hSol.2.1).continuousOn
  · exact (DoubleNull.contDiffOn_partialU (n := 0)
      (DoubleNull.contDiffOn_partialV (n := 1) hR2 hSol.2.1) hSol.2.1).continuousOn

end CriticalCollapse.BdFam.Landed
