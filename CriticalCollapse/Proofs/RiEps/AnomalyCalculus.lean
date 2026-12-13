module

public import CriticalCollapse.Proofs.Ria279.F2Products
public import CriticalCollapse.Proofs.Cont180.BondiTransport

/- Proof adapted from the office Eps290 development, read-only. -/
@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-A3 (formula A3.1): exact
third logarithmic outgoing derivative, entirely within the source domain. -/
theorem partialV_log_third {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {p : ℝ × ℝ → ℝ} (hp : ContDiffOn ℝ 3 p D)
    (hpne : ∀ q ∈ D, p q ≠ 0) {q : ℝ × ℝ} (hq : q ∈ D) :
    partialV D (partialV D (partialV D (fun x => Real.log (p x)))) q =
      partialV D (partialV D (partialV D p)) q * (p q)⁻¹ -
      3 * partialV D p q * partialV D (partialV D p) q * (p q)⁻¹^2 +
      2 * (partialV D p q)^3 * (p q)⁻¹^3 := by
  let p1 := partialV D p
  let p2 := partialV D p1
  let A := fun x => (p x)⁻¹
  have hp1 : ContDiffOn ℝ 2 p1 D := contDiffOn_partialV (n := 2) hp hD
  have hA : ContDiffOn ℝ 3 A D := hp.inv hpne
  have dp (x : ℝ × ℝ) (hx : x ∈ D) : DifferentiableWithinAt ℝ p D x :=
    hp.differentiableOn (by norm_num) x hx
  have dA (x : ℝ × ℝ) (hx : x ∈ D) : DifferentiableWithinAt ℝ A D x :=
    hA.differentiableOn (by norm_num) x hx
  have dp1 (x : ℝ × ℝ) (hx : x ∈ D) : DifferentiableWithinAt ℝ p1 D x :=
    hp1.differentiableOn (by norm_num) x hx
  have heA1 : EqOn (partialV D A) (fun x => (-1) * (p1 x * (A x)^2)) D := by
    intro x hx
    rw [Cont180.partialV_inv' (hD x hx) (hpne x hx) (dp x hx)]
    dsimp [A, p1]
    rw [inv_pow]
    ring
  have heA2 : partialV D (partialV D A) q =
      -(p2 q) * (A q)^2 + 2 * (p1 q)^2 * (A q)^3 := by
    rw [partialV_congr heA1 hq,
      GT03.partialV_const_mul (-1) (g := fun x => p1 x * (A x)^2) (hD q hq) ((dp1 q hq).mul ((dA q hq).pow 2)),
      partialV_mul (f := p1) (g := fun x => (A x)^2) (hD q hq) (dp1 q hq) ((dA q hq).pow 2),
      partialV_sq (hD q hq) (dA q hq), heA1 hq]
    dsimp [p2]
    ring
  have heL : EqOn (partialV D (fun x => Real.log (p x))) (fun x => p1 x * A x) D := by
    intro x hx
    rw [GT03.partialV_log (hD x hx) (dp x hx) (hpne x hx)]
    dsimp [A, p1]
    ring
  have heL2 : EqOn (partialV D (partialV D (fun x => Real.log (p x))))
      (partialV D (fun x => p1 x * A x)) D := fun x hx => partialV_congr heL hx
  rw [partialV_congr heL2 hq,
    Ria279.ribF2_secondProduct hD hp1 (hA.of_le (by norm_num)) hq,
    heA1 hq, heA2]
  dsimp [p1, p2, A]
  ring

/-- Graph node RIE-A3 (formula A3.1): the
third logarithmic derivative of the outgoing radius derivative depends on
the four source radius jets, with no ambient extension assumption. -/
theorem partialV_log_radiusDerivative_third {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 4 r D)
    (hrv : ∀ q ∈ D, 0 < partialV D r q) {q : ℝ × ℝ} (hq : q ∈ D) :
    partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q =
      partialV D (partialV D (partialV D (partialV D r))) q * (partialV D r q)⁻¹ -
      3 * partialV D (partialV D r) q * partialV D (partialV D (partialV D r)) q *
        (partialV D r q)⁻¹^2 +
      2 * (partialV D (partialV D r) q)^3 * (partialV D r q)⁻¹^3 :=
  partialV_log_third hD (contDiffOn_partialV (n := 3) hr hD) (fun x hx => (hrv x hx).ne') hq

end CriticalCollapse.RiEps
