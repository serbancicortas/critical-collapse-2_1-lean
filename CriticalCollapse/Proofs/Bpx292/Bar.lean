module

public import CriticalCollapse.Proofs.Bpx292.Gauge
public import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set

/-- The source exterior coordinate map Φ(u,v) = (f(u),v-v_*),
. -/
noncomputable def barMap (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (incomingGauge r0 vStar p.1, p.2 - vStar)

/-- The source exterior domain in bar coordinates,. -/
noncomputable def barD (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  barMap r0 vStar '' (D ∩ {p | vStar ≤ p.2})

/-- Pullback of the source radius or scalar by Φ inverse,
. -/
noncomputable def barPull (r0 : ℝ × ℝ → ℝ) (vStar : ℝ)
    (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  g (incomingInverse r0 vStar q.1, q.2 + vStar)

/-- The source transformed squared lapse Ωbar² = Ω²/f',
. -/
noncomputable def barO (r0 : ℝ × ℝ → ℝ) (vStar : ℝ)
    (Ω2 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  barPull r0 vStar Ω2 q /
    derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) (incomingInverse r0 vStar q.1)

/-- The source γ in the bar gauge,. -/
noncomputable def barG (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Model2.renormLapse (barD r0 vStar D) (barO r0 vStar Ω2) (barPull r0 vStar r)

/-- The source θ in the bar gauge,. -/
noncomputable def barTheta (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) (D : Set (ℝ × ℝ))
    (r φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Model2.renormDvPhi (barD r0 vStar D) (barPull r0 vStar r) (barPull r0 vStar φ)

/-- The source b(ū,vbar) integral,. -/
noncomputable def barB (Λ : ℝ) (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ u in (-vStar)..q.1, ((-Λ) / 2) * barPull r0 vStar r (u, q.2) * barG r0 vStar D Ω2 r (u, q.2)

/-- The source s(ū) integral,. -/
noncomputable def barS (Λ : ℝ) (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (uBar : ℝ) : ℝ :=
  ∫ u in (-vStar)..uBar, ((-Λ) / 4) * (barPull r0 vStar r (u, 0))^2 * barG r0 vStar D Ω2 r (u, 0)

/-- The source region P_lambda, with p = 5,.
It depends only on the background, the source cutoffs, and lambda. -/
noncomputable def perturbedRegion (Λ : ℝ) (r0 : ℝ × ℝ → ℝ) (vStar : ℝ)
    (D₀ : Set (ℝ × ℝ)) (Ω0 : ℝ × ℝ → ℝ) (lam epsPrime v0Prime : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ico (-vStar) 0 ∧ 0 ≤ q.2 ∧
    q.2 ≤ min v0Prime (min (lam^4) (|q.1| ^ (1 / 5 : ℝ))) ∧
    |lam| * q.2 ^ (5 + 1 / 4 : ℝ) ≤
      Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (q.1, 0)) *
        |q.1| ^ (1 / 2 + 1 / 50 : ℝ) * Real.sqrt (barG r0 vStar D₀ Ω0 r0 (q.1, 0)) ∧
    q.2 ^ (1 / 50 : ℝ) * barS Λ r0 vStar D₀ Ω0 r0 q.1 ≤ epsPrime}

/-- The source curve v_sharp for p = 5, obtained by the positive fifth
root of the defining equation,. -/
noncomputable def sourceVSharp (Λ : ℝ) (r0 : ℝ × ℝ → ℝ) (vStar : ℝ)
    (D₀ : Set (ℝ × ℝ)) (Ω0 : ℝ × ℝ → ℝ) (lam uBar : ℝ) : ℝ :=
  (Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (uBar, 0)) *
    |uBar| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (barG r0 vStar D₀ Ω0 r0 (uBar, 0)) / |lam|) ^ (1 / 5 : ℝ)

end CriticalCollapse.Bpx292
