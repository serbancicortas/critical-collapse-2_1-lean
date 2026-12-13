module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusExtensions
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): all quantitative clauses and
compatible continuous radius/incoming-radius extensions for the actual source
bootstrap fields. Standing A precedes the common U,C and both canonical signs.
The source existence/closure provider is not constructed by this theorem. -/
theorem riiC0B_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      regionII c Λ uIn ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) := by
  obtain ⟨U, hU, C, hC, H⟩ := riiC0B_source_bounds n hn Λ hΛ A hA
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn D Ω2 r φ hsub hsol hdata hboot P w R O
  have HB := H c hc uIn huIn D Ω2 r φ hsub hsol hdata hboot
  have hn1 : 1 ≤ n := by omega
  have hneg : ∀ p ∈ P, p.2 < 0 := fun p hp =>
    ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2
  have hmap : MapsTo w P D := by
    intro p hp
    apply hsub
    rcases hp with ⟨z, hz, rfl⟩
    simpa only [w, Eiib299.chartW, SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hw : ContDiffOn ℝ 2 w P := by
    have hpoly : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, -(-p.2) ^ (2 * n))) := by fun_prop
    apply hpoly.contDiffOn.congr
    intro p hp
    simp only [w, Eiib299.chartW, abs_of_neg (hneg p hp)]
  have hR : ContDiffOn ℝ 2 R P :=
    (hsol.2.2.2.1.of_le (by norm_num)).comp hw hmap
  obtain ⟨R₀, U₀, hR₀, eR₀, hU₀, eU₀⟩ := radius_continuous_extensions hn hc hΛ hC.le hR (by
    intro p hp
    have H := HB p hp
    have hx : 0 < |p.1| := abs_pos.mpr
      ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.ne
    have hrV : 0 < partialV P R p :=
      (by positivity : 0 < C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le H.2.2.1.1
    exact ⟨by rw [abs_of_pos hrV]; exact H.2.2.1.2, H.2.2.2.2.2⟩)
  refine ⟨HB, R₀, U₀, hR₀, eR₀, hU₀, eU₀, ?_⟩
  have hX : Continuous (fun p : ℝ × ℝ => |p.1|) := continuous_fst.abs
  have hlow := regionII_boundary_le hn hc hΛ (hX.div_const 4).continuousOn hR₀ (by
    intro p hp
    rw [eR₀ hp]
    exact (HB p hp).1.1)
  have hupp := regionII_boundary_le hn hc hΛ hR₀ hX.continuousOn (by
    intro p hp
    rw [eR₀ hp]
    exact (HB p hp).1.2.1)
  have hducont : ContinuousOn (fun p => |U₀ p + 1 / 2|) (P ∪ coneC0Minus uIn) :=
    (hU₀.add continuousOn_const).abs
  have hdu := regionII_boundary_le hn hc hΛ hducont
    ((hX.pow 2).const_mul C).continuousOn (by
      intro p hp
      rw [eU₀ hp]
      exact (HB p hp).2.2.2.2.1)
  intro p hp
  have hpu : p.1 < 0 := by
    rcases hp with hp | hp
    · exact ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1
    · exact hp.2.1
  exact ⟨hlow p hp, hupp p hp,
    (div_pos (abs_pos.mpr hpu.ne) (by norm_num : (0 : ℝ) < 4)).trans_le (hlow p hp), hdu p hp⟩

end CriticalCollapse.RiiOwnerB
