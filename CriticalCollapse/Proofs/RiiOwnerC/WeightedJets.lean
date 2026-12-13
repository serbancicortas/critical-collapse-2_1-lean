module

public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import CriticalCollapse.Proofs.RiiOwnerC.ProductJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set DoubleNull

/-- Analytic helper for RII-D3PHI (RII-MAIN-GAPS §7.4): the chain
rule for the positive-radius powers in the differentiated weight. -/
theorem partialV_rpow {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hr : DifferentiableWithinAt ℝ r D p)
    (hpos : 0 < r p) (a : ℝ) :
    partialV D (fun q => (r q) ^ a) p = a * (r p) ^ (a - 1) * partialV D r p := by
  have hd := hr.hasFDerivWithinAt.rpow_const (p := a) (Or.inl hpos.ne')
  rw [partialV_eq_of_hasFDerivWithinAt hd hD]
  simp only [smul_apply, smul_eq_mul, partialV]

/-- Analytic helper for RII-D3PHI (RII-MAIN-GAPS §7.4): the second
chain rule for radius powers, with every derivative taken within D. -/
theorem partialV2_rpow {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D) (hpos : ∀ q ∈ D, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ D) (a : ℝ) :
    partialV D (partialV D (fun q => (r q) ^ a)) p =
      a * (a - 1) * (r p) ^ (a - 2) * (partialV D r p) ^ 2 +
        a * (r p) ^ (a - 1) * partialV D (partialV D r) p := by
  have dr := hr.differentiableOn (by norm_num) p hp
  have drv := (contDiffOn_partialV (n := 1) hr hD).differentiableOn (by norm_num) p hp
  have dpow : DifferentiableWithinAt ℝ (fun q => (r q) ^ (a - 1)) D p :=
    (dr.hasFDerivWithinAt.rpow_const (p := a - 1) (Or.inl (hpos p hp).ne')).differentiableWithinAt
  have he : EqOn (partialV D (fun q => (r q) ^ a))
      (fun q => a * ((r q) ^ (a - 1) * partialV D r q)) D := by
    intro q hq
    rw [partialV_rpow (hD q hq) (hr.differentiableOn (by norm_num) q hq) (hpos q hq)]
    ring
  rw [partialV_congr he hp, GT03.partialV_const_mul a (g := fun q => (r q) ^ (a - 1) * partialV D r q)
      (hD p hp) (dpow.mul drv),
    partialV_mul (hD p hp) dpow drv, partialV_rpow (hD p hp) dr (hpos p hp)]
  rw [show a - 1 - 1 = a - 2 by ring]
  ring

/-- Analytic helper for RII-D3PHI (RII-MAIN-GAPS §7.4): the weight
w=r^(-1/2)/2 has exactly the two derivatives displayed in the derivation.
No radius or weighted-jet bound is assumed as a replacement for this computation. -/
theorem weightedCoefficient_jets {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D) (hpos : ∀ q ∈ D, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => (1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ)) p =
      -(1 / 4 : ℝ) * (r p) ^ (-3 / 2 : ℝ) * partialV D r p ∧
    partialV D (partialV D (fun q => (1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ))) p =
      (3 / 8 : ℝ) * (r p) ^ (-5 / 2 : ℝ) * (partialV D r p) ^ 2 -
        (1 / 4 : ℝ) * (r p) ^ (-3 / 2 : ℝ) * partialV D (partialV D r) p := by
  have hpow : ContDiffOn ℝ 2 (fun q => (r q) ^ (-1 / 2 : ℝ)) D :=
    hr.rpow_const_of_ne (fun q hq => (hpos q hq).ne')
  have he : EqOn (partialV D (fun q => (1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ)))
      (fun q => (1 / 2 : ℝ) * partialV D (fun t => (r t) ^ (-1 / 2 : ℝ)) q) D := by
    intro q hq
    exact GT03.partialV_const_mul _ (hD q hq) (hpow.differentiableOn (by norm_num) q hq)
  constructor
  · rw [he hp]
    dsimp only
    rw [partialV_rpow (hD p hp) (hr.differentiableOn (by norm_num) p hp) (hpos p hp)]
    norm_num
    ring
  · rw [partialV_congr he hp, GT03.partialV_const_mul _ (hD p hp)
      ((contDiffOn_partialV (n := 1) hpow hD).differentiableOn (by norm_num) p hp),
      partialV2_rpow hD hr hpos hp]
    norm_num
    ring

end CriticalCollapse.RiiOwnerC
