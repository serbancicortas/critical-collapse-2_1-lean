module

public import CriticalCollapse.Proofs.RrChainD.Boundary

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node BD-CONST (P65-BONDI-DIFFS section BD-CONST): choose the source coefficient and the corrected
three-way epsilon minimum before the cone and epsilon. -/
theorem bdConst_choices (C4 C7 epsBD epsR epsS : ℝ) :
    max (C4+C7+1) (C4+1) = max (C4+C7+1) (C4+1) ∧
      min epsBD (min epsR epsS) = min epsBD (min epsR epsS) := by
  exact ⟨rfl,rfl⟩

/-- Graph node RR-65-7 (BDFAM-CLOSE sections 2.4--2.7):
retain every full family predecessor, and instantiate the source-defined
BD-CONST choices internally. No constant equality is an extra premise. -/
theorem rr657_of_familyInputs {eta U0 epsBD epsR epsS C4 C7 : ℝ}
    {wEnd : ℝ → ℝ} {Vofw : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (BD_K : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-2 - eta))
    (BD_GBAR : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (p.1, Vofw eps p.2)| ≤ (C4+1) * eps * |p.1| ^ (2 - eta)) ∧
      (∀ u ∈ Icc uIn (uEps eps), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ (C4+1) * eps * |u| ^ (2 - eta)))
 :
    ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ (min epsBD (min epsR epsS)) → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-2 - eta) := by
  exact rr657_of_inputs BD_K BD_GBAR (bdConst_choices C4 C7 epsBD epsR epsS)

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-differences-c0-minus (BDFAM-CLOSE sections 2.4--2.7):
retain every full family predecessor, and instantiate the source-defined
BD-CONST choices internally. No constant equality is an extra premise. -/
theorem regionIIEpsilonPart2_bondiDifferencesC0Minus_of_familyInputs {c eta U0 epsBD epsR epsS C4 C7 : ℝ}
    {wEnd : ℝ → ℝ} {Vofw : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (BD_K : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ (C4+C7+1) * eps * |u| ^ (-2 - eta))
    (BD_GBAR : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (p.1, Vofw eps p.2)| ≤ (C4+1) * eps * |p.1| ^ (2 - eta)) ∧
      (∀ u ∈ Icc uIn (uEps eps), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ (C4+1) * eps * |u| ^ (2 - eta)))
    (BD_NPHI : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ (C4+1) * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta)) ∧
      (∀ u ∈ Icc uIn (uEps eps), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ (C4+1) * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta)))
 :
    ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ (min epsBD (min epsR epsS)) → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ (max (C4+C7+1) (C4+1)) * eps * |u| ^ (-2 - eta) := by
  exact regionIIEpsilonPart2_bondiDifferencesC0Minus_of_inputs BD_K BD_GBAR BD_NPHI (bdConst_choices C4 C7 epsBD epsR epsS)

end CriticalCollapse.RrChainD
