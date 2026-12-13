module

public import CriticalCollapse.Proofs.C3Fwd.JetForcingDifferences
public import CriticalCollapse.Proofs.Gt36Q.Gluing

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 CtxHol Ode4

/-- Graph node P53G-CONV, forcing errors in the actual frozen system
(P52-GAPS L261–266): the all-order polynomial/rational/exponential
telescope applies to the source's three actual wave forcings. Squared
lapse is identified with exp(log lapse) internally, using positivity
from the frozen solution, rather than by an additional hypothesis. -/
theorem p53gConv_actual_forcing_jet_difference (n : ℕ) (Λ r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ {k : ℕ} {D : Set (ℝ × ℝ)} {Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ → n+1 ≤ k →
    JetDist (n+1) D r (fun _ => 0) C → JetDist (n+1) D s (fun _ => 0) C →
    JetDist n D (fun p => Real.log (Ω p)) (fun _ => 0) C →
    JetDist n D (fun p => Real.log (Ω₀ p)) (fun _ => 0) C →
    JetDist (n+1) D φ (fun _ => 0) C → JetDist (n+1) D ψ (fun _ => 0) C →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    ∀ ρ ≥ 0, JetDist (n+1) D r s (C*ρ) →
    JetDist n D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (C*ρ) →
    JetDist (n+1) D φ ψ (C*ρ) →
    JetDist n D (bn08PhiSource D r φ) (bn08PhiSource D s ψ) (K*ρ) ∧
    JetDist n D (bn08LogSource Λ D Ω φ) (bn08LogSource Λ D Ω₀ ψ) (K*ρ) ∧
    JetDist n D (bn08RadiusSource Λ Ω r) (bn08RadiusSource Λ Ω₀ s) (K*ρ) := by
  obtain ⟨K,hK,hh⟩ := p53gConv_forcing_jet_difference n Λ r₀ C hr₀ hC
  refine ⟨K,hK,?_⟩
  intro k D Ω r φ Ω₀ s ψ hs ht hnk br bs bl bm bp bq hr hsrad ρ hρ dr dl dp
  have hD := hs.2.1
  have cr : ContDiffOn ℝ (n+1:ℕ) r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have cs : ContDiffOn ℝ (n+1:ℕ) s D := ht.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have cl : ContDiffOn ℝ n (fun p => Real.log (Ω p)) D :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le
      (by exact_mod_cast (show n ≤ k by omega))
  have cm : ContDiffOn ℝ n (fun p => Real.log (Ω₀ p)) D :=
    (ht.2.2.1.log (fun p hp => (ht.2.2.2.2.2.1 p hp).ne')).of_le
      (by exact_mod_cast (show n ≤ k by omega))
  have cp : ContDiffOn ℝ (n+1:ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cq : ContDiffOn ℝ (n+1:ℕ) ψ D := ht.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have hx := hh D hD r s (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) φ ψ
    cr cs cl cm cp cq br bs bl bm bp bq hr hsrad ρ hρ dr dl dp
  refine ⟨hx.1,?_,?_⟩
  · exact hx.2.1.congr
      (fun p hp => by
        dsimp only [omegaForcing,bn08LogSource]
        rw [Real.exp_log (hs.2.2.2.2.2.1 p hp)]
        ring)
      (fun p hp => by
        dsimp only [omegaForcing,bn08LogSource]
        rw [Real.exp_log (ht.2.2.2.2.2.1 p hp)]
        ring)
  · exact hx.2.2.congr
      (fun p hp => by
        dsimp only [radiusForcing,bn08RadiusSource]
        rw [Real.exp_log (hs.2.2.2.2.2.1 p hp)]
        ring)
      (fun p hp => by
        dsimp only [radiusForcing,bn08RadiusSource]
        rw [Real.exp_log (ht.2.2.2.2.2.1 p hp)]
        ring)

end CriticalCollapse.C3Fwd
