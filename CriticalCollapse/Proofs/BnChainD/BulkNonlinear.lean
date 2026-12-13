module

public import CriticalCollapse.Proofs.BnChainD.BulkEquicontinuity
public import CriticalCollapse.Proofs.BnChainC.LapseTransport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC09-07: a continuous
expression of bounded equicontinuous lower jets is equicontinuous.
The compact set can impose the positive radius required by a quotient. -/
theorem bnc0907_compact_expression
    {E : Type*} [PseudoMetricSpace E] {K : Set E} (hK : IsCompact K)
    {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → E} {F : E → ℝ}
    (hF : ContinuousOn F K) (hv : ∀ n, MapsTo (v n) S K)
    (he : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S,
      dist p q < δ → dist (v n p) (v n q) < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S,
      dist p q < δ → |F (v n p)-F (v n q)| < ε := by
  intro ε hε
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF) ε hε
  obtain ⟨δ,hδ,hd⟩ := he η hη
  refine ⟨δ,hδ,?_⟩
  intro n p hp q hq hpq
  simpa only [Real.dist_eq] using hclose (v n p) (hv n hp) (v n q) (hv n hq)
    (hd n p hp q hq hpq)

/-- The lower fields in the scalar and lapse transport rows of
, ordered as r,r_u,r_xi,r_uu,r_uxi,phi_u,
phi_xi,G,Omega2_u. Pure second-u scalar and log-lapse jets are absent. -/
noncomputable def bnc0907LowerJet (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 9 → ℝ :=
  ![r p,partialU D r p,partialV D r p,
    partialU D (partialU D r) p,partialU D (partialV D r) p,
    partialU D φ p,partialV D φ p,partialU D (partialV D φ) p,partialU D Ω p]

/-- Graph node BNC09-07: the actual
coefficient and inhomogeneous scalar source are equicontinuous
from bounded Lipschitz lower jets and a positive radius. No
equicontinuity of phi_uu is an input. -/
theorem bnc0907_scalar_coefficients {S : Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → Fin 9 → ℝ} {ρ C L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hv : ∀ n, ∀ p ∈ S, ‖v n p‖ ≤ C ∧ ρ ≤ v n p 0)
    (hLip : ∀ n, ∀ p ∈ S, ∀ q ∈ S, dist (v n p) (v n q) ≤ L*dist p q) :
    (∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S, dist p q < δ →
      |-(v n p 2/(2*v n p 0))-(-(v n q 2/(2*v n q 0)))| < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S, dist p q < δ →
      |-(v n p 3*v n p 6+3*v n p 1*v n p 7+v n p 4*v n p 5)/(2*v n p 0)-
       (-(v n q 3*v n q 6+3*v n q 1*v n q 7+v n q 4*v n q 5)/(2*v n q 0))| < ε) := by
  let K : Set (Fin 9 → ℝ) := Metric.closedBall 0 C ∩ {z | ρ ≤ z 0}
  have hK : IsCompact K := (isCompact_closedBall (0 : Fin 9 → ℝ) C).inter_right
    (isClosed_le continuous_const (continuous_apply 0))
  have hmem : ∀ n, MapsTo (v n) S K := by
    intro n p hp
    exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (hv n p hp).1,
      (hv n p hp).2⟩
  have he : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S,
      dist p q < δ → dist (v n p) (v n q) < ε := by
    intro ε hε
    refine ⟨ε/(L+1),by positivity,?_⟩
    intro n p hp q hq hpq
    have hh := (lt_div_iff₀ (by positivity : 0 < L+1)).mp hpq
    have hn := dist_nonneg (x := p) (y := q)
    nlinarith [hLip n p hp q hq]
  have hden : ∀ z ∈ K, 2*z 0 ≠ 0 := by
    intro z hz
    exact ne_of_gt (mul_pos (by norm_num) (hρ.trans_le hz.2))
  constructor
  · apply bnc0907_compact_expression (F := fun z => -(z 2/(2*z 0))) hK _ hmem he
    exact ((continuousOn_apply 2 K).div (continuousOn_const.mul (continuousOn_apply 0 K)) hden).neg
  · apply bnc0907_compact_expression
      (F := fun z => -(z 3*z 6+3*z 1*z 7+z 4*z 5)/(2*z 0)) hK _ hmem he
    exact (((((continuousOn_apply 3 K).mul (continuousOn_apply 6 K)).add
      ((continuousOn_const.mul (continuousOn_apply 1 K)).mul (continuousOn_apply 7 K))).add
      ((continuousOn_apply 4 K).mul (continuousOn_apply 5 K))).neg).div
      (continuousOn_const.mul (continuousOn_apply 0 K)) hden

end CriticalCollapse.BnChainD
