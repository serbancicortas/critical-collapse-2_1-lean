module

public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section4.DvRA

@[expose] public section

namespace CriticalCollapse.Rii283

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1545): the literal source difference-wave identity in (u,v).
Only first regularity of the approximate field and its outgoing derivative is used;
these are the scalar-definition predecessor's consumed regularity clauses. -/
theorem differenceEquationPsi_uv {Λ c : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ φa : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hφa : ContDiffOn ℝ 1 φa D) (hφav : ContDiffOn ℝ 1 (partialV D φa) D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    let ψ : ℝ × ℝ → ℝ := fun q => φ q - φa q
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU D (partialV D φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV D φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU D φa q
    let Err : ℝ × ℝ → ℝ := fun q =>
      -Fa q - ((r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV D φ q -
        ((r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU D φ q
    2 * partialU D (partialV D ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV D ψ p +
      (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU D ψ p = Err p := by
  intro ψ Fa Err
  have hφ := hSol.2.2.2.2.1
  have hdφ := hφ.differentiableOn (by norm_num)
  have hdφa := hφa.differentiableOn (by norm_num)
  have hφv : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_partialV hφ hSol.2.1
  have heq : EqOn (partialV D ψ) (fun q => partialV D φ q - partialV D φa q) D := by
    intro q hq
    exact partialV_sub (hSol.2.1 q hq) (hdφ q hq) (hdφa q hq)
  have hmix : partialU D (partialV D ψ) p =
      partialU D (partialV D φ) p - partialU D (partialV D φa) p := by
    rw [partialU_congr heq hp]
    exact partialU_sub (hSol.2.1 p hp) (hφv.differentiableOn (by norm_num) p hp)
      (hφav.differentiableOn (by norm_num) p hp)
  have hu := partialU_sub (hSol.2.1 p hp) (hdφ p hp) (hdφa p hp)
  have hv := heq hp
  have hw := (hSol.2.2.2.2.2.2 p hp).1
  have hw' : 2 * partialU D (partialV D φ) p =
      -(r p)⁻¹ * partialU D r p * partialV D φ p -
        (r p)⁻¹ * partialV D r p * partialU D φ p := by
    field_simp [hr]
    nlinarith only [hw]
  change partialU D ψ p = _ at hu
  rw [hmix, hu, hv]
  dsimp [Err, Fa]
  nlinarith only [hw']

end CriticalCollapse.Rii283
