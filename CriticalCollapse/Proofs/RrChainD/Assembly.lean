module

public import CriticalCollapse.Proofs.Rrx294.HigherPointwise
public import CriticalCollapse.Proofs.Rrx294.BondiBounds
public import CriticalCollapse.Proofs.Rrx294.StripDifferences
public import CriticalCollapse.Proofs.Rrx294.ZeroEdgeDifferences
public import CriticalCollapse.Proofs.Rrx294.InitialCone

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition, numerical assembly
(paper Steps 4-6; LAST6-CLOSE section 4.1): the six full estimate predecessors
share one cone range, one epsilon range and one positive coefficient. Compact
J keeps its independent C1; initial-cone convergence keeps its allowed
per-cone coefficient and strict minimum. Conclusions are written directly.
This helper does not assert existence or identification with Definition 6.2. -/
theorem regionIIEpsilonPart2_estimateAssembly
    {n : ℕ} {c eta : ℝ} {wEnd : ℝ → ℝ} {Vofw : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (P65_C1 : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)))
    (P65_HIGHER : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0, ∃ C1 > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (4 * c ^ 2 + 5) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) + (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) * |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ)))) ∧
      (∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| + |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            C1 * (2 : ℝ) ^ (4 / (7 * epsA))))
    (P65_BONDI : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ)))
    (P65_STRIP : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i p - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - (i : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p - (1 - eps) * sourceRadialJet Dbg rbg φbg j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))))
    (P65_ZERO : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ C * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ C * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ C * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ C * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ C * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ C * eps * |u| ^ (-2 - eta))
    (P65_CIN : ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∃ epsIn > 0, epsIn < eps1 uIn ∧ ∃ C > 0,
      ∀ eps : ℝ, 0 < eps → eps ≤ epsIn →
      ∀ ρ ∈ (fun w => r eps (uIn, w)) '' (BondiConv2.fixedUSlice (strip2 uIn (uEps eps) (wEnd eps)) uIn), ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fun t => sourceBondiField (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap (r eps) '' (strip2 uIn (uEps eps) (wEnd eps))) uIn) ρ -
          iteratedDerivWithin i (fun t => sourceBondiField Dbg rbg φbg (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap rbg '' Dbg) uIn) ρ| ≤ C * eps)
    : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0, ∃ C1 > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
        (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
          (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2))) ∧
          (ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (4 * c ^ 2 + 5) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) + (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) * |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ)))) ∧
          (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ))) ∧
          (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i p - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - (i : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p - (1 - eps) * sourceRadialJet Dbg rbg φbg j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ)))) ∧
          (∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ C * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ C * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ C * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ C * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ C * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ C * eps * |u| ^ (-2 - eta))) ∧
        (∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| + |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            C1 * (2 : ℝ) ^ (4 / (7 * epsA))) ∧
        (∃ epsIn > 0, epsIn < epsB ∧ epsIn < eps1 uIn ∧ ∃ C > 0,
      ∀ eps : ℝ, 0 < eps → eps ≤ epsIn →
      ∀ ρ ∈ (fun w => r eps (uIn, w)) '' (BondiConv2.fixedUSlice (strip2 uIn (uEps eps) (wEnd eps)) uIn), ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fun t => sourceBondiField (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap (r eps) '' (strip2 uIn (uEps eps) (wEnd eps))) uIn) ρ -
          iteratedDerivWithin i (fun t => sourceBondiField Dbg rbg φbg (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap rbg '' Dbg) uIn) ρ| ≤ C * eps) := by
  obtain ⟨UC, hUC, hUC1, eC, heC, CC, hCC, hC⟩ := P65_C1
  obtain ⟨UH, hUH, hUH1, eH, heH, CH, hCH, CK, hCK, hH⟩ := P65_HIGHER
  obtain ⟨UB, hUB, hUB1, eB, heB, CB, hCB, hB⟩ := P65_BONDI
  obtain ⟨UD, hUD, hUD1, eD, heD, CD, hCD, hD⟩ := P65_STRIP
  obtain ⟨UZ, hUZ, hUZ1, eZ, heZ, CZ, hCZ, hZ⟩ := P65_ZERO
  obtain ⟨UI, hUI, hUI1, hI⟩ := P65_CIN
  let U := min UC (min UH (min UB (min UD (min UZ UI))))
  let e := min eC (min eH (min eB (min eD eZ)))
  let C := CC + CH + CB + CD + CZ
  have hU : 0 < U := by dsimp [U]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hCo : 0 < C := by dsimp [C]; positivity
  have uC : U ≤ UC := by
    dsimp [U]
    exact (min_le_left _ _)
  have uH : U ≤ UH := by
    dsimp [U]
    exact ((min_le_right _ _).trans (min_le_left _ _))
  have uB : U ≤ UB := by
    dsimp [U]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have uD : U ≤ UD := by
    dsimp [U]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have uZ : U ≤ UZ := by
    dsimp [U]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have uI : U ≤ UI := by
    dsimp [U]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have eCle : e ≤ eC := by
    dsimp [e]
    exact (min_le_left _ _)
  have cC : CC ≤ C := by dsimp [C]; linarith
  have eHle : e ≤ eH := by
    dsimp [e]
    exact ((min_le_right _ _).trans (min_le_left _ _))
  have cH : CH ≤ C := by dsimp [C]; linarith
  have eBle : e ≤ eB := by
    dsimp [e]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cB : CB ≤ C := by dsimp [C]; linarith
  have eDle : e ≤ eD := by
    dsimp [e]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have cD : CD ≤ C := by dsimp [C]; linarith
  have eZle : e ≤ eZ := by
    dsimp [e]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have cZ : CZ ≤ C := by dsimp [C]; linarith
  have cCinv : C⁻¹ ≤ CC⁻¹ := inv_anti₀ hCC cC
  refine ⟨U, hU, uC.trans hUC1, e, he, C, hCo, CK, hCK, ?_⟩
  intro uIn hu0 hu1
  have huC : -UC ≤ uIn := (neg_le_neg uC).trans hu0
  have huH : -UH ≤ uIn := (neg_le_neg uH).trans hu0
  have huB : -UB ≤ uIn := (neg_le_neg uB).trans hu0
  have huD : -UD ≤ uIn := (neg_le_neg uD).trans hu0
  have huZ : -UZ ≤ uIn := (neg_le_neg uZ).trans hu0
  have huI : -UI ≤ uIn := (neg_le_neg uI).trans hu0
  obtain ⟨hHE, hHK⟩ := hH uIn huH hu1
  refine ⟨?_, ?_, ?_⟩
  · intro eps he0 he1 he2
    obtain ⟨hφ, hω, hr, hhigh⟩ := hHE eps he0 (he1.trans eHle) he2
    refine ⟨?_, ⟨hφ, hω, hr, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ :=
        hC uIn huC hu1 eps he0 (he1.trans eCle) he2 p hp
      refine ⟨?_, q2.trans ?_, ?_, q4.trans ?_, ?_, q6.trans ?_,
        q7.trans ?_, q8.trans ?_, q9.trans ?_⟩
      · exact (mul_le_mul_of_nonneg_right cCinv (by positivity)).trans q1
      · gcongr
      · exact (mul_le_mul_of_nonneg_right cCinv (by positivity)).trans q3
      · gcongr
      · exact (mul_le_mul_of_nonneg_right cCinv (by positivity)).trans q5
      all_goals gcongr
    · intro p hp
      obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hhigh p hp
      refine ⟨q1.trans ?_,q2.trans ?_,q3.trans ?_,q4.trans ?_,q5.trans ?_,q6.trans ?_⟩
      all_goals gcongr
    · intro p hp j hj0 hj1
      obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hB uIn huB hu1 eps he0 (he1.trans eBle) he2 p hp j hj0 hj1
      refine ⟨q1.trans ?_,q2.trans ?_,q3.trans ?_,q4.trans ?_,q5.trans ?_,q6.trans ?_⟩
      all_goals gcongr
    · intro p hp i j hi hj0 hj1
      obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hD uIn huD hu1 eps he0 (he1.trans eDle) he2 p hp i j hi hj0 hj1
      refine ⟨q1.trans ?_,q2.trans ?_,q3.trans ?_,q4.trans ?_,q5.trans ?_,q6.trans ?_⟩
      all_goals gcongr
    · intro u hu i j hi hj0 hj1
      obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hZ uIn huZ hu1 eps he0 (he1.trans eZle) he2 u hu i j hi hj0 hj1
      refine ⟨q1.trans ?_,q2.trans ?_,q3.trans ?_,q4.trans ?_,q5.trans ?_,q6.trans ?_⟩
      all_goals gcongr
  · intro epsA epsZ heA heAZ heZ heZ1 eps heps p hp
    exact hHK epsA epsZ heA heAZ (heZ.trans eHle) heZ1 eps heps p hp
  · obtain ⟨ei, hei, hei1, Cin, hCin, hcin⟩ := hI uIn huI hu1
    refine ⟨min ei (e / 2), lt_min hei (by positivity), ?_, ?_, Cin, hCin, ?_⟩
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt hei1
    · intro eps he0 he1 rho hrho i hi
      exact hcin eps he0 (he1.trans (min_le_left _ _)) rho hrho i hi

end CriticalCollapse.RrChainD
