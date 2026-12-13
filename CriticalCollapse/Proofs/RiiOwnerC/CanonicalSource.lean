module

public import CriticalCollapse.Proofs.RiiOwnerC.WeightedSource
public import CriticalCollapse.Proofs.RiiOwnerC.FrozenBridge

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Source integrand adapter for RII-D3PHI (RII-MAIN-GAPS 7.4): all
scalar jets in the differentiated integral have the source uV/uVV order,
including at the initial and matching edges of the actual frozen domain.
The literal inverse-square-root coefficient is preserved. -/
theorem riiD3Phi_integrand_source {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hpos : ∀ q ∈ regionIIV n c Λ uIn, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn) :
    let R := regionIIV n c Λ uIn
    partialV R (partialV R (fun q =>
      (1 / (2 * Real.sqrt (r q))) * partialV R r q * partialU R φ q)) p =
      ((3 / 8 : ℝ) * (r p) ^ (-5 / 2 : ℝ) * (partialV R r p) ^ 2 -
        (1 / 4 : ℝ) * (r p) ^ (-3 / 2 : ℝ) * partialV R (partialV R r) p) *
        partialV R r p * partialU R φ p -
      (1 / 2 : ℝ) * (r p) ^ (-3 / 2 : ℝ) * partialV R r p *
        (partialV R (partialV R r) p * partialU R φ p +
          partialV R r p * partialU R (partialV R φ) p) +
      ((1 / 2 : ℝ) * (r p) ^ (-1 / 2 : ℝ)) *
        (partialV R (partialV R (partialV R r)) p * partialU R φ p +
          2 * partialV R (partialV R r) p * partialU R (partialV R φ) p +
          partialV R r p * partialU R (partialV R (partialV R φ)) p) := by
  intro R
  have hcl : R ⊆ closure (interior R) := by
    simpa only [b0Region_eq_regionIIV hn hc] using
      (B0.reg41_subset_closure_interior (n := n) (uIn := uIn) (by omega) hΛ)
  have h1 : partialV R (partialU R φ) p = partialU R (partialV R φ) p :=
    Calc.partialV_partialU_comm h.2.1 hcl (h.2.2.2.2.1.of_le (by norm_num)) hp
  have h2 : partialV R (partialV R (partialU R φ)) p =
      partialU R (partialV R (partialV R φ)) p := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using
      Calc.iterate_partialV_partialU_comm h.2.1 hcl 2 h.2.2.2.2.1 hp
  have hw : EqOn
      (fun q => (1 / (2 * Real.sqrt (r q))) * partialV R r q * partialU R φ q)
      (fun q => ((1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ)) * partialV R r q * partialU R φ q) R := by
    intro q hq
    dsimp only
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg (hpos q hq).le, ← Real.sqrt_eq_rpow]
    ring
  have hw1 : EqOn (partialV R
      (fun q => (1 / (2 * Real.sqrt (r q))) * partialV R r q * partialU R φ q))
      (partialV R
        (fun q => ((1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ)) * partialV R r q * partialU R φ q)) R :=
    fun q hq => Calc.partialV_congr hw hq
  rw [Calc.partialV_congr hw1 hp, riiD3Phi_integrand h hpos hp, h1, h2]

end CriticalCollapse.RiiOwnerC
