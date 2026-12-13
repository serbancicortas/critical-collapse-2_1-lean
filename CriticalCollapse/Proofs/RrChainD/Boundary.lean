module

public import CriticalCollapse.Proofs.Rrx294.ZeroEdgeDifferences

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node RR-65-7 (BDFAM-CLOSE section 2.4): assemble all five
reviewed boundary families from full BD-K, BD-GBAR and BD-CONST, with
the corrected minimum and a coefficient independent of cone and epsilon. -/
theorem rr657_of_inputs {eta U0 epsBD epsR epsS epsBDprime C4 C7 CBD : ℝ}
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
    (BD_CONST : CBD = max (C4+C7+1) (C4+1) ∧
      epsBDprime = min epsBD (min epsR epsS)) :
    ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBDprime → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ CBD * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ CBD * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ CBD * eps * |u| ^ (-2 - eta) := by
  exact Rrx294.rr657_of_inputs BD_K BD_GBAR BD_CONST

/-- Graph node RR-F3b (BDFAM-CLOSE section 2.4; arXiv v1 L.2803/L.2753):
the full BD-NPHI conclusion, including its P5 interior and zero-edge rows.
No transfer-only reading or endpoint-only fragment is used. -/
theorem rrF3b_of_inputs {c eta U0 epsBD C4 : ℝ}
    {wEnd : ℝ → ℝ} {Vofw : ℝ → ℝ → ℝ}
    {r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)}
    {rbg φbg : ℝ × ℝ → ℝ}
    (BD_NPHI : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ (C4+1) * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta)) ∧
      (∀ u ∈ Icc uIn (uEps eps), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ (C4+1) * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta))) :
∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ (C4+1) * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta)) ∧
      (∀ u ∈ Icc uIn (uEps eps), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ (C4+1) * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta)) := by
  exact BD_NPHI

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-differences-c0-minus
(arXiv v1 L.2808-2813): all six boundary families. RR-65-7 and RR-F3b
are proved locally from the full BD predecessors, so neither is an extra
hypothesis. BD-GBAR and BD-NPHI retain both strip and boundary clauses. -/
theorem regionIIEpsilonPart2_bondiDifferencesC0Minus_of_inputs {c eta U0 epsBD epsR epsS epsBDprime C4 C7 CBD : ℝ}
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
    (BD_CONST : CBD = max (C4+C7+1) (C4+1) ∧
      epsBDprime = min epsBD (min epsR epsS)) :
    ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBDprime → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ CBD * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ CBD * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ CBD * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ CBD * eps * |u| ^ (-2 - eta) := by
  exact Rrx294.regionIIEpsilonPart2_bondiDifferencesC0Minus_of_inputs
    BD_K BD_GBAR BD_NPHI BD_CONST
    (rr657_of_inputs BD_K BD_GBAR BD_CONST) (rrF3b_of_inputs BD_NPHI)

end CriticalCollapse.RrChainD
