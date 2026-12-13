module

public import CriticalCollapse.Proofs.BnChainE.JetErrorBridge
public import CriticalCollapse.Proofs.BnChainE.NearCentreAmbient

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181

/-- Graph nodes BND-NC/BND-BULK, actual near-centre error
. Uniform convergence
of the three ambient source C2 jets gives uniform convergence
of the exact fifteen-component W error. Domain containment
and source regularity are required only eventually. -/
theorem bndNc_l1_of_ambient_jets
    {Λ : ℝ} {D : ℕ → Set (ℝ × ℝ)} {D₀ : Set (ℝ × ℝ)}
    {N : ℕ → Set (ℝ × ℝ)}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hB₀ : IsDoubleNullSolution 3 Λ D₀ Ω₀ r₀ φ₀)
    (hN : ∀ᶠ n in atTop, N n ⊆ D n ∧ N n ⊆ D₀)
    (hjets : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ N n,
      ‖bnc05Jet (D n) (r n) p-bnc05Jet D₀ r₀ p‖ < η ∧
      ‖bnc05Jet (D n) (fun p => Real.log (Ω n p)) p-
        bnc05Jet D₀ (fun p => Real.log (Ω₀ p)) p‖ < η ∧
      ‖bnc05Jet (D n) (φ n) p-bnc05Jet D₀ φ₀ p‖ < η) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ N n,
      bndJetError (bndJet (D n) (bndField (Ω n) (r n) (φ n)) p)
        (bndJet D₀ (bndField Ω₀ r₀ φ₀) p) < η := by
  intro η hη
  filter_upwards [hjets (η/30) (by positivity),hB,hN] with n hn hBn hNn p hp
  obtain ⟨hr,hw,hf⟩ := hn p hp
  have he := bndBulk_error_of_scalar_jets hBn.2.1 hB₀.2.1
    ((bndBulk_field_regular hBn).of_le (by norm_num))
    ((bndBulk_field_regular hB₀).of_le (by norm_num))
    (hNn.1 hp) (hNn.2 hp) hr.le hw.le hf.le
  exact he.trans_lt (by linarith)

/-- Graph node BND-NC, full moving near-strip join
. The lower triangle estimate
and the upper corner-window estimate cover the exact closed
source near strip, including their shared line. The errors may
be the source W l1 error or any of its scalar jet errors. -/
theorem bndNc_join_strips {a c δ d : ℝ} {s : ℕ → ℝ}
    {error : ℕ → ℝ × ℝ → ℝ}
    (hlower : ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 →
      p.2 ≤ p.1+δ → p.1 ≤ c-d → error n p < η)
    (hcorner : ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 →
      p.2 ≤ p.1+δ → c-d ≤ p.1 → error n p < η) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ → error n p < η := by
  intro η hη
  filter_upwards [hlower η hη,hcorner η hη] with n hl hc p hp₁ hp₂ hp₃ hnear
  rcases le_total p.1 (c-d) with h | h
  · exact hl p hp₁ hp₂ hp₃ hnear h
  · exact hc p hp₁ hp₂ hp₃ hnear h

end CriticalCollapse.BnChainE
