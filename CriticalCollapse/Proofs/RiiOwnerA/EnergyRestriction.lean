module

public import CriticalCollapse.Proofs.Riia291.EnergyCalculus
public import CriticalCollapse.Proofs.RiiOwnerA.ChartRestriction

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riia291

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1593–1598, L.1657): the source A1 family
controls the vertical flux on one fixed chart carrier. Nested carriers have
the same within-derivatives; the collapsed endpoint is handled by its zero
integration interval. -/
theorem bootstrap_energy_fixed_flux {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V δ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (regionIIRect n c Λ uIn u V))
    (hEnergy : ∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
      let Q := regionIIRect n c Λ uIn t V
      (∫ W in coordV n (vCurve c Λ t)..V, partialV Q ψ (t, W) ^ 2) +
        regionIntegral n c Λ t V (fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2) ≤ |t| ^ δ) :
    ∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
      (∫ W in coordV n (vCurve c Λ t)..V,
        partialV (regionIIRect n c Λ uIn u V) ψ (t, W) ^ 2) ≤ |t| ^ δ := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hn1 : 1 ≤ n := by omega
  have hV : V < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp).2.2.2
  intro t ht
  have htP : (t, V) ∈ regionIIRect n c Λ uIn u V :=
    hgeom.2.2.2.1 V (by rw [uIcc_of_le hnd.le]; exact ⟨hnd.le, le_rfl⟩)
      t (by rw [uIcc_of_le (by linarith [ht.1, ht.2] : u ≤ uCurve c Λ (-|V| ^ (2 * n)))]; exact ht)
  have htVC : coordV n (vCurve c Λ t) ≤ V :=
    ((SmallB151.regionIIV_iff hn1 c Λ uIn (t, V)).1 htP.1).2.2.1
  rcases lt_or_eq_of_le htVC with htnd | htdeg
  · let Q := regionIIRect n c Λ uIn t V
    have hQ := SmallB151.regionIIRect_geometry hn hc hΛ htP.1 htnd
    have hsub : Q ⊆ regionIIRect n c Λ uIn u V := by
      intro q hq
      exact ⟨hq.1, ht.1.trans hq.2.1, hq.2.2⟩
    have hEq : EqOn (partialV Q ψ) (partialV (regionIIRect n c Λ uIn u V) ψ) Q := by
      intro q hq
      exact Model2.partialV_subset hsub hQ.1 hq
        (hψ.differentiableOn (by norm_num) q (hsub hq))
    have hbulk : 0 ≤ regionIntegral n c Λ t V (fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2) := by
      unfold regionIntegral
      have htuC : t ≤ uCurve c Λ (-|V| ^ (2 * n)) := ht.2
      apply intervalIntegral.integral_nonneg htuC
      intro s hs
      have hsP : (s, V) ∈ Q := hQ.2.2.2.1 V
        (by rw [uIcc_of_le htnd.le]; exact ⟨htnd.le, le_rfl⟩)
        s (by rwa [uIcc_of_le htuC])
      have hsVC : coordV n (vCurve c Λ s) ≤ V :=
        ((SmallB151.regionIIV_iff hn1 c Λ uIn (s, V)).1 hsP.1).2.2.1
      apply intervalIntegral.integral_nonneg hsVC
      intro W hW
      positivity
    have hflux : (∫ W in coordV n (vCurve c Λ t)..V,
        partialV (regionIIRect n c Λ uIn u V) ψ (t, W) ^ 2) =
        ∫ W in coordV n (vCurve c Λ t)..V, partialV Q ψ (t, W) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro W hW
      have htmem : (t, W) ∈ Q := hQ.2.2.2.2 t
        (by rw [uIcc_of_le ht.2]; exact ⟨le_rfl, ht.2⟩) W hW
      exact congrArg (fun x : ℝ => x ^ 2) (hEq htmem).symm
    rw [hflux]
    linarith [hEnergy t ht]
  · rw [htdeg, intervalIntegral.integral_same]
    positivity

end CriticalCollapse.RiiOwnerA
