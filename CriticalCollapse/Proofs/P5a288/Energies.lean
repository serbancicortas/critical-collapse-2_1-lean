module

public import CriticalCollapse.Proofs.Bt233.Energy

@[expose] public section
namespace CriticalCollapse.P5a288

/-- Source L2050 (A3); P51-P52-IMPROVE L30: the weighted incoming
flux of the i-th renormalized scalar jet on the backward rectangle. -/
noncomputable def exteriorFluxU (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    (b : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∫ u in p.1..b, |u| * (partialU D ((partialV D)^[i] ψ) (u,p.2))^2

/-- Source L2051 (A4); P51-P52-IMPROVE L31: the outgoing flux plus
the favorable bulk term, with precisely the source's unit bulk coefficient. -/
noncomputable def exteriorEnergyV (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    (b : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  (∫ V in 0..p.2, (((partialV D)^[i+1] ψ) (p.1,V))^2) +
    ∫ u in p.1..b, ∫ V in 0..p.2, |u|⁻¹ * (((partialV D)^[i+1] ψ) (u,V))^2

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): A4 controls its outgoing flux, since its bulk term
is nonnegative in the backward integration direction. -/
theorem outgoing_flux_le_energyV (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    {b u V : ℝ} (hu : u ≤ b) (hV : 0 ≤ V) (i : ℕ) :
    (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤
      exteriorEnergyV D ψ b i (u,V) := by
  have hb : 0 ≤ ∫ s in u..b, ∫ t in 0..V,
      |s|⁻¹ * (((partialV D)^[i+1] ψ) (s,t))^2 := by
    apply intervalIntegral.integral_nonneg_of_forall hu
    intro s
    apply intervalIntegral.integral_nonneg_of_forall hV
    intro t
    positivity
  exact le_add_of_nonneg_right hb

end CriticalCollapse.P5a288
