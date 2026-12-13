module

public import CriticalCollapse.Proofs.RrChainD.PointwiseFull
public import CriticalCollapse.Proofs.RrChainD.Assembly
public import CriticalCollapse.Proofs.RrChainD.Bondi
public import CriticalCollapse.Proofs.RrChainD.Strip
public import CriticalCollapse.Proofs.RrChainD.InitialCone

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition, estimate assembly
only (arXiv v1 L.2756--2764; STRIP2-CLOSE sections 4.1--4.6 and
STRIP2J-CLOSE section 1.4): prove the pointwise and Bondi owner steps
locally from their complete predecessors before assembling every numerical
and regularity clause. The full G premise includes S1 and both lapse rows;
the full J premise keeps both T losses and all compact-interval clauses.
The final coefficient and ranges are uniform before cone and epsilon.
Actual Definition 6.2 solution construction and chart identification remain
separate obligations; this theorem asserts only the complete estimates. -/
theorem regionIIEpsilonPart2_estimateAssembly_of_fullPredecessors
    {n : ℕ} {c eta : ℝ} {wEnd : ℝ → ℝ} {Vofw : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (STRIP2_G : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          -- G0: lower radius Jacobian; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          -- G0: upper radius Jacobian; STRIP2-CLOSE sections 4.1--4.5.
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          -- G0: lower Bondi lapse; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          -- G0: upper Bondi lapse; STRIP2-CLOSE sections 4.1--4.5.
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          -- G0: lower squared lapse; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          -- G0: upper squared lapse; STRIP2-CLOSE sections 4.1--4.5.
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          -- G1: first scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          -- L.2701: first logarithmic lapse jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          -- G2: second radius jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          -- G3: second scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          -- L.2715: second logarithmic lapse jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          -- G4-r: third radius jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          -- G4-phi: third scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) ∧
          -- S1: ingoing scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * |p.1| ^ (-1 : ℝ))
    (STRIP2_J : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0, ∃ C1 > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (4 * c ^ 2 + 5) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) + (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) * |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ)))) ∧
      (∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| + |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            C1 * (2 : ℝ) ^ (4 / (7 * epsA))))
    (RIIE2_M : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ)))
    (RR_65_6 : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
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
    (RIIE2_CIN : ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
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
  exact regionIIEpsilonPart2_estimateAssembly
    (regionIIEpsilonPart2_c1Pointwise_of_fullPredecessors STRIP2_G)
    (regionIIEpsilonPart2_higherOrderPointwise_of_fullPredecessors STRIP2_G STRIP2_J)
    (regionIIEpsilonPart2_bondiC3Estimates_of_inputs (rr655_of_inputs RIIE2_M))
    (regionIIEpsilonPart2_bondiDifferencesStrip_of_inputs RR_65_6)
    P65_ZERO
    (regionIIEpsilonPart2_cInConvergence_of_inputs RIIE2_CIN)

end CriticalCollapse.RrChainD
