module

public import CriticalCollapse.Proofs.Riia291.ChartError
public import CriticalCollapse.Proofs.Eiib299.Main

@[expose] public section

namespace CriticalCollapse.Riia291

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1543–1550): the source Err definition transforms exactly into the
weighted chart error, including its (2n)⁻¹ coefficient. No wave equation or
radius cancellation is used in this algebraic identity. -/
lemma chartError_scalar_identity {n : ℕ} (hn : 4 ≤ n)
    (w Fa a b phiU phiV approxU approxV : ℝ) :
    -(w * Fa) - (2 * (n : ℝ))⁻¹ * a *
        (2 * (n : ℝ) * w * (phiV - approxV) + 2 * (n : ℝ) * w * approxV) -
      (w * b) * (phiU - approxU + approxU) =
      w * (-Fa - a * phiV - b * phiU) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 2 * (n : ℝ) ≠ 0 := by linarith
  field_simp [hn0]
  ring

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550): the faithful chart error is the literal source Err
multiplied by |V|^(2n−1). The two source fields can have different within-domain
carriers, exactly as in the Region I continuation and approximate-field APIs.
The frozen within-domain chart chain rule supplies the derivative identities. -/
theorem differenceEquationPsi_chart_error_identity {n : ℕ} (hn : 4 ≤ n)
    {P S R : Set (ℝ × ℝ)} {phi approx Fa a b : ℝ × ℝ → ℝ}
    (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ q ∈ P, q.2 < 0)
    (hmapS : MapsTo (Eiib299.chartW n) P S)
    (hmapR : MapsTo (Eiib299.chartW n) P R)
    (hphi : DifferentiableOn ℝ phi S) (happrox : DifferentiableOn ℝ approx R) :
    let w := Eiib299.chartW n
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let psi : ℝ × ℝ → ℝ := fun q => phi (w q) - approx (w q)
    let eU := partialU P psi
    let eV := partialV P psi
    let F : ℝ × ℝ → ℝ := fun q => weight q * Fa (w q)
    let A : ℝ × ℝ → ℝ := fun q => a (w q)
    let B : ℝ × ℝ → ℝ := fun q => weight q * b (w q)
    let theta : ℝ × ℝ → ℝ := fun q =>
      2 * (n : ℝ) * weight q * partialV R approx (w q)
    let eta : ℝ × ℝ → ℝ := fun q => partialU R approx (w q)
    let Err : ℝ × ℝ → ℝ := fun p =>
      -Fa p - a p * partialV S phi p - b p * partialU S phi p
    ∀ q ∈ P, chartError n F A B theta eta eU eV q = weight q * Err (w q) := by
  intro w weight psi eU eV F A B theta eta Err q hq
  have hchain := Eiib299.partials_pullback_sub (hP q hq) (hneg q hq) hmapS hmapR
    (hphi (w q) (hmapS hq)) (happrox (w q) (hmapR hq))
  have hu := hchain.1
  have hv := hchain.2
  change eU q = _ at hu
  change eV q = _ at hv
  dsimp only [chartError]
  rw [hu, hv]
  exact chartError_scalar_identity hn (weight q) (Fa (w q)) (a (w q)) (b (w q))
    (partialU S phi (w q)) (partialV S phi (w q))
    (partialU R approx (w q)) (partialV R approx (w q))

end CriticalCollapse.Riia291
