module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import Mathlib

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull

/-- The paper-coordinate part of the same backward domain under the
incoming chart map xi=chi(v), GT-32 and
BN-05. -/
def paperChartDomain (I J : Set ℝ) (χ : ℝ → ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (I ×ˢ J) ∩ (fun p : ℝ × ℝ => (p.1,χ p.2)) ⁻¹' D

/-- Scalar/radius pullback under xi=chi(v), GT-32 and BN-05(a).
Both paper fields are obtained from the single backward solution. -/
noncomputable def paperChartField (χ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f (p.1,χ p.2)

/-- Squared lapse pullback under xi=chi(v), GT-32 and BN-05(a).
The Jacobian has the direction appropriate to the pullback metric. -/
noncomputable def paperChartLapse (J : Set ℝ) (χ : ℝ → ℝ) (Ω : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := Ω (p.1,χ p.2)*derivWithin χ J p.2

/-- Graph node BN-05, the second chart is a derived representation of
one solution. The radius, scalar and
lapse are explicit pullbacks, not independent solution fields.
This repairs the single-solution failure in audit 21-BnChainB. -/
theorem bn05_paper_representation {Λ : ℝ} {I J J' : Set ℝ}
    {χ χi : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (R : IsNullReparam 4 id id χ χi I I J J' (paperChartDomain I J χ D) D)
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    IsDoubleNullSolution 3 Λ (paperChartDomain I J χ D)
      (paperChartLapse J χ Ω) (paperChartField χ r) (paperChartField χ φ) := by
  apply (isDoubleNullSolution_reparam_iff (k := 3) R
    (fun p hp => rfl) (fun p hp => rfl) ?_).mp hsol
  intro p hp
  have hI := (R.sub hp).1
  have hJ := (R.sub hp).2
  have hid : derivWithin (id : ℝ → ℝ) I p.1 = 1 :=
    (hasDerivWithinAt_id p.1 I).derivWithin (R.hf.uniqueDiffOn p.1 hI)
  have hχ : derivWithin χ J p.2 ≠ 0 :=
    (R.hg.derivWithin_pos (by norm_num) hJ).ne'
  change Ω (p.1,χ p.2) =
    (Ω (p.1,χ p.2)*derivWithin χ J p.2)/(derivWithin id I p.1*derivWithin χ J p.2)
  rw [hid,one_mul,mul_div_cancel_right₀ _ hχ]

/-- Graph node BN-05, assembly from the complete fixed-epsilon
BND-O1 conclusion for one solution and complete two-chart BNASM-C0
( §§2-3/A7). The native chart representation is
derived by GT-32 from that solution and the graph's incoming chart map.
The uniform constant precedes epsilon. -/
theorem bn05_of_inputs {Λ εstar κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    {a₀ : ℝ → ℝ} {I J J' : ℝ → Set ℝ} {χ χi : ℝ → ℝ → ℝ}
    {D Dmax cone centre initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hChart : ∀ ε ∈ Ioo (0 : ℝ) εstar,
      IsNullReparam 4 id id (χ ε) (χi ε) (I ε) (I ε) (J ε) (J' ε)
        (paperChartDomain (I ε) (J ε) (χ ε) (D ε)) (D ε))
    (hBndO1 : ∀ ε ∈ Ioo (0 : ℝ) εstar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ centre ε, r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (D ε) (r ε) p = 1/2 ∧ hawkingMass Λ (D ε) (Ω ε) (r ε) p = 0 ∧
          φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (r ε) p) ∧
      (∀ p ∈ D ε, p ∉ centre ε → 0 < r ε p))
    (hBnasmC0 : ∃ c > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      (∀ p ∈ initialXi ε, c ≤ partialV (D ε) (r ε) p) ∧
      (∀ p ∈ initialV ε,
        c ≤ partialV (paperChartDomain (I ε) (J ε) (χ ε) (D ε)) (paperChartField (χ ε) (r ε)) p)) :
    ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (paperChartDomain (I ε) (J ε) (χ ε) (D ε))
        (paperChartLapse (J ε) (χ ε) (Ω ε)) (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ centre ε, r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (D ε) (r ε) p = 1/2 ∧ hawkingMass Λ (D ε) (Ω ε) (r ε) p = 0 ∧
          φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (r ε) p) ∧
      (∀ p ∈ D ε, p ∉ centre ε → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (D ε) (r ε) p) ∧
      (∀ p ∈ initialV ε,
        c₀*κ₁ ≤ partialV (paperChartDomain (I ε) (J ε) (χ ε) (D ε)) (paperChartField (χ ε) (r ε)) p) := by
  obtain ⟨c,hc,hbound⟩ := hBnasmC0
  refine ⟨min c (c/κ₁),lt_min hc (div_pos hc hκ₁),?_⟩
  intro ε hε
  obtain ⟨hinc,hs,hd,hcen,hpos,hrpos⟩ := hBndO1 ε hε
  have hsV := bn05_paper_representation (hChart ε hε) hs
  refine ⟨hinc,hs,hsV,hd,hcen,hpos,hrpos,?_,?_⟩
  · intro p hp
    exact (min_le_left _ _).trans ((hbound ε hε).1 p hp)
  · intro p hp
    apply le_trans _ ((hbound ε hε).2 p hp)
    have hi := mul_le_mul_of_nonneg_right (min_le_right c (c/κ₁)) hκ₁.le
    simpa only [div_mul_cancel₀ _ hκ₁.ne'] using hi

end CriticalCollapse.BnChainB
