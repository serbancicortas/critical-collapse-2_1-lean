module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Model.CenterEndpoint

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0x287 B0ChainB FrontierBP

set_option autoImplicit false

def COV_ROOT_centre_profile : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ {Λ : ℝ}, Λ < 0 →
    ∀ {κ C C_I uIn V0 : ℝ} {Ωb rb φb : ℝ × ℝ → ℝ},
    IsB0Background n Λ κ C C_I uIn V0 Ωb rb φb →
    ∀ {Vflat : ℝ}, Vflat ∈ Ioo 0 V0 → ∀ {u1 : ℝ}, u1 ∈ Ico uIn 0 →
    let rIn := gaugeF u1 rb Vflat / 2
    let φ₀ := initialScalar n u1 V0 rb φb
    ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φ₀ D Ω2 r ψ →
      ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
        ψ (s, s) = -Real.sqrt ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
          Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))

end CriticalCollapse.Skel
