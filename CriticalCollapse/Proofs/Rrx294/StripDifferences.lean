module

public import CriticalCollapse.Proofs.Rrx294.BondiJets

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-differences-strip
(arXiv v1 L.2797-2805): all six source families
under P5 pairing, using the background point (u,V(w)). The four k-families
retain the corrected epsilon sqrt-width remainder; gammabar and nphi have none.
The full open RR-65-6 conclusion is the only predecessor hypothesis. -/
theorem regionIIEpsilonPart2_bondiDifferencesStrip_of_inputs {c eta : ℝ} {wEnd : ℝ → ℝ} {Vofw : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (RR_65_6 : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i p - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - (i : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p - (1 - eps) * sourceRadialJet Dbg rbg φbg j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ)))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i p - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - (i : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p - (1 - eps) * sourceRadialJet Dbg rbg φbg j (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-(j : ℝ) - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ C * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (p.1, Vofw eps p.2)| ≤ C * eps * (|p.1| ^ (-2 - eta) + |wEnd eps| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) := by
  exact RR_65_6

end CriticalCollapse.Rrx294
