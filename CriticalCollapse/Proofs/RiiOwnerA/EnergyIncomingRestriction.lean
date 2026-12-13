module

public import CriticalCollapse.Proofs.RiiOwnerA.EnergyRestriction

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS2): pointwise incoming
improvements on smaller source rectangles give the full A2 family on one
fixed chart carrier. No ambient derivative is substituted without proving
the smaller carrier has unique derivatives. -/
theorem bootstrap_energy_fixed_incoming {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V B : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (regionIIRect n c Λ uIn u V))
    (hB : 0 ≤ B)
    (hEnergy : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)),
        |t| ^ (c ^ 2) * partialU (regionIIRect n c Λ uIn u W) ψ (t, W) ^ 2) ≤ B) :
    ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)),
        |t| ^ (c ^ 2) * partialU (regionIIRect n c Λ uIn u V) ψ (t, W) ^ 2) ≤ B := by
  have H := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  intro W hW
  have hpW : (u, W) ∈ regionIIV n c Λ uIn := by
    exact (H.2.2.2.2 u (by
      rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd).le]
      exact ⟨le_rfl, (Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd).le⟩) W
      (by rwa [uIcc_of_le hnd.le])).1
  rcases lt_or_eq_of_le hW.1 with hWnd | hWdeg
  · let Q := regionIIRect n c Λ uIn u W
    have hQ := SmallB151.regionIIRect_geometry hn hc hΛ hpW hWnd
    have hEnds := Eii303.regionIIRect_uC_bounds hn hc hΛ hp hW
    have hsub : Q ⊆ regionIIRect n c Λ uIn u V := by
      intro q hq
      exact ⟨hq.1, hq.2.1, hq.2.2.1.trans hEnds.2, hq.2.2.2.1, hq.2.2.2.2.trans hW.2⟩
    have he (q : ℝ × ℝ) (hq : q ∈ Q) :
        partialU Q ψ q = partialU (regionIIRect n c Λ uIn u V) ψ q :=
      Model2.partialU_subset hsub hQ.1 hq (hψ.differentiableOn (by norm_num) q (hsub hq))
    have hEq : (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)),
        |t| ^ (c ^ 2) * partialU (regionIIRect n c Λ uIn u V) ψ (t, W) ^ 2) =
        ∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU Q ψ (t, W) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htQ := hQ.2.2.2.1 W (by rw [uIcc_of_le hWnd.le]; exact ⟨hWnd.le, le_rfl⟩) t ht
      dsimp only
      rw [he _ htQ]
    rw [hEq]
    exact hEnergy W hW
  · have hz := (SmallB151.regionIIRect_degenerate hn hc hΛ hpW hWdeg).2
    rw [hz, intervalIntegral.integral_same]
    exact hB

end CriticalCollapse.RiiOwnerA
