module

public import CriticalCollapse.Proofs.Fb241.Full

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/-- Source L1833–1842 and P52-GAPS L39–46: the characteristic background
used by the auxiliary construction. This minimal carrier records exactly
the H3–H10/H12 clauses consumed by the landed preliminary provider (H4 at
j=0 is H2's upper bound). Normal derivatives use the frozen partialV;
the top scalar mixed derivative uses the classical within-cone derivative.
The compact one-sided background strip is the source's local classical
representative near the compact cone, as in Data223 and Pa236. -/
structure ExteriorCharacteristicData (n k : ℕ) (Λ κ C_H uIn ε S : ℝ) where
  lapse : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  solution : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) lapse radius scalar
  scalarJets : ∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] scalar) (u,0)| ≤
      C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))
  scalarMixedJets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
    |Cm232.mixedV (Icc uIn (-ε)) (Icc uIn (-ε) ×ˢ Icc (-S) 0) j scalar (u,0)| ≤
      C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1)
  radiusValue : ∀ u ∈ Icc uIn (-ε),
    |radius (u,0)+u/2| ≤ C_H*|u|^(Elem.b0c n^2+1+1)
  radiusU : ∀ u ∈ Icc uIn (-ε),
    |partialU (Icc uIn (-ε) ×ˢ Icc (-S) 0) radius (u,0)+1/2| ≤
      C_H*|u|^(Elem.b0c n^2+1)
  radiusV : ∀ u ∈ Icc uIn (-ε),
    |partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0) radius (u,0)-
      (κ/2)*|u|^(Elem.b0c n^2+1+1)| ≤
        C_H*|u|^(Elem.b0c n^2+1+1)*|u|^(2-Elem.b0alpha n)
  radiusJets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k+1,
    |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] radius) (u,0)| ≤
      C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)+1)
  radiusMixedJets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k+1,
    |partialU (Icc uIn (-ε) ×ˢ Icc (-S) 0)
      ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] radius) (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))
  lapseValue : ∀ u ∈ Icc uIn (-ε),
    C_H⁻¹*|u|^(Elem.b0c n^2) ≤ lapse (u,0) ∧
      lapse (u,0) ≤ C_H*|u|^(Elem.b0c n^2)
  logLapseJets : ∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j]
      (fun p => Real.log (lapse p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))

end CriticalCollapse.P5a288
