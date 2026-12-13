module

public import CriticalCollapse.Proofs.Rrx294.BondiJets

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem

/-- Graph node RR-65-7: the five
reviewed C0-minus families under the corrected epsilon_BD-prime threshold,
assembled from the full BD-K, BD-GBAR and BD-CONST predecessor conclusions. -/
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
  intro uIn hu0 hu1 eps he0 he1 he2 u hu i j hi hj0 hj1
  have heBD : eps ≤ epsBD := by
    rw [BD_CONST.2] at he1
    exact he1.trans (min_le_left _ _)
  obtain ⟨q1,q3,q4,q6⟩ := BD_K uIn hu0 hu1 eps he0 heBD he2 u hu i j hi hj0 hj1
  have q2 := (BD_GBAR uIn hu0 hu1 eps he0 heBD he2).2 u hu
  have hK : C4+C7+1 ≤ CBD := by rw [BD_CONST.1]; exact le_max_left _ _
  have hG : C4+1 ≤ CBD := by rw [BD_CONST.1]; exact le_max_right _ _
  refine ⟨q1.trans ?_,q2.trans ?_,q3.trans ?_,q4.trans ?_,q6.trans ?_⟩
  all_goals gcongr

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-differences-c0-minus
(arXiv v1 L.2808-2813): all six C0-minus
families, including the nphi row, under the reviewed epsilon_BD-prime minimum.
Every open graph predecessor is stated directly, including the source constant
and cutoff definitions. All coefficients precede uIn and epsilon. -/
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
      epsBDprime = min epsBD (min epsR epsS))
    (RR_65_7 : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBDprime → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ CBD * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ CBD * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ CBD * eps * |u| ^ (-2 - eta))
    (RR_F3b : ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBD → eps < eps1 uIn →
      (∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (p.1, Vofw eps p.2)| ≤ (C4+1) * eps * |p.1| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta)) ∧
      (∀ u ∈ Icc uIn (uEps eps), |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ (C4+1) * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta))) :
    ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsBDprime → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ i j : ℕ, i ≤ 2 → 1 ≤ j → j ≤ 2 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) i (u, 0) - sourceRadialJet Dbg rbg (fun q => Ωbg q / partialV Dbg rbg q) i (u, 0)| ≤ CBD * eps * |u| ^ (-2 - (i : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) 0 (u, 0)| ≤ CBD * eps * |u| ^ (2 - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j (u, 0) - sourceRadialJet Dbg rbg (fun q => -2 * partialU Dbg rbg q) j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg φbg j (u, 0)| ≤ CBD * eps * |u| ^ (-(j : ℝ) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 0 (u, 0)| ≤ CBD * eps * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - eta) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 1 (u, 0) - (1 - eps) * sourceRadialJet Dbg rbg (partialU Dbg φbg) 1 (u, 0)| ≤ CBD * eps * |u| ^ (-2 - eta) := by
  have _hK := BD_K
  have _hGB := BD_GBAR
  have _hF3 := RR_F3b
  intro uIn hu0 hu1 eps he0 he1 he2 u hu i j hi hj0 hj1
  have heBD : eps ≤ epsBD := by
    rw [BD_CONST.2] at he1
    exact he1.trans (min_le_left _ _)
  obtain ⟨q1,q2,q3,q4,q6⟩ := RR_65_7 uIn hu0 hu1 eps he0 he1 he2 u hu i j hi hj0 hj1
  have q5 := (BD_NPHI uIn hu0 hu1 eps he0 heBD he2).2 u hu
  have hcoef : C4+1 ≤ CBD := by rw [BD_CONST.1]; exact le_max_right _ _
  refine ⟨q1,q2,q3,q4,q5.trans ?_,q6⟩
  gcongr

end CriticalCollapse.Rrx294
