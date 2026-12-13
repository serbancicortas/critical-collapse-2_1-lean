module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapSublevels
public import CriticalCollapse.Proofs.Riia291.ClosedChart

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300 Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS2): the actual normalized
energy sublevels give the complete source A1–A2 hypotheses, including the
incoming family, on each local chart carrier. The change from the ambient
carrier Q to the local carrier is proved for both derivatives and the bulk
integral; collapsed regions are handled separately. -/
theorem bootstrapQII_energy_sublevels {n : ℕ} (hn : 4 ≤ n) {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {D Q : Set (ℝ × ℝ)} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hQ : UniqueDiffOn ℝ Q)
    (hψ : ContDiffOn ℝ 2 (fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)) Q)
    (hmapQ : MapsTo (fun p => (p.1, coordV n p.2))
      (regionIIBootXi c Λ uIn uTilde vTilde) Q)
    (hq : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      bootstrapQII n c Λ D Q Ω2 r φ φa 0 p ≤ 1 ∧
      bootstrapQII n c Λ D Q Ω2 r φ φa 1 p ≤ 1) :
    ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      let V := coordV n p.2
      let P := regionIIRect n c Λ uIn p.1 V
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1, W) ^ 2) +
        regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2) ≤ |p.1| ^ (delta1 n)) ∧
      (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
        (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU P ψ (t, W) ^ 2) ≤
          |p.1| ^ (delta2 n)) := by
  intro p hp V P ψ
  have hn1 : 1 ≤ n := by omega
  have hpP : (p.1, V) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hpG := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1, V)).1 hpP
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have H := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    have hPQ : P ⊆ Q := by
      intro q hq
      have hmap := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp hq
      have hQraw := hmapQ hmap
      have hqneg : q.2 < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1).2.2.2
      simpa only [Eiib299.chartW, SmallB151.coordV_negPow hn1 hqneg.le] using hQraw
    have heU (q : ℝ × ℝ) (hq : q ∈ P) : partialU P ψ q = partialU Q ψ q :=
      Model2.partialU_subset hPQ H.1 hq (hψ.differentiableOn (by norm_num) q (hPQ hq))
    have heV (q : ℝ × ℝ) (hq : q ∈ P) : partialV P ψ q = partialV Q ψ q :=
      Model2.partialV_subset hPQ H.1 hq (hψ.differentiableOn (by norm_num) q (hPQ hq))
    let E1 := (∫ W in coordV n (vCurve c Λ p.1)..V, partialV Q ψ (p.1, W) ^ 2) +
      regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2)
    have H1 : |p.1| ^ (-(delta1 n)) * (1 : ℝ)⁻¹ * E1 ≤ 1 := by
      have HH := (hq p hp).1
      change |p.1| ^ (-(delta1 n)) * E1 ≤ 1 at HH
      simpa only [inv_one, mul_one] using HH
    have hE1 : E1 ≤ |p.1| ^ (delta1 n) := by
      simpa only [one_mul, mul_one] using (normalized_source_bound_iff hx one_pos).1 H1
    have hFluxEq : (∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1, W) ^ 2) =
        ∫ W in coordV n (vCurve c Λ p.1)..V, partialV Q ψ (p.1, W) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro W hW
      have hpW := H.2.2.2.2 p.1 (by
        rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le]
        exact ⟨le_rfl, (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le⟩) W hW
      exact congrArg (fun x : ℝ => x ^ 2) (heV _ hpW)
    have hBulkEq := regionIntegral_congr_on hn hc hΛ hpP hnd
      (f := fun q => |q.1|⁻¹ * partialV P ψ q ^ 2)
      (g := fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2)
      (fun q hq => by dsimp only; rw [heV q hq])
    refine ⟨?_, ?_⟩
    · rw [hFluxEq, hBulkEq]
      exact hE1
    · intro W hW
      have hpW := H.2.2.2.2 p.1 (by
        rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le]
        exact ⟨le_rfl, (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le⟩) W
        (by rwa [uIcc_of_le hnd.le])
      have hmap := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp hpW
      have hWneg : W < 0 := hW.2.trans_lt hpG.2.2.2
      let E2 := ∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU Q ψ (t, W) ^ 2
      have H2 : |p.1| ^ (-(delta2 n)) * (1 : ℝ)⁻¹ * E2 ≤ 1 := by
        have HH := (hq (Eiib299.chartW n (p.1, W)) hmap).2
        change |p.1| ^ (-(delta2 n)) *
          (∫ t in p.1..uCurve c Λ (-|coordV n (-|W| ^ (2 * n))| ^ (2 * n)),
            |t| ^ (c ^ 2) * partialU Q ψ (t, coordV n (-|W| ^ (2 * n))) ^ 2) ≤ 1 at HH
        simpa only [SmallB151.coordV_negPow hn1 hWneg.le, inv_one, mul_one] using HH
      have hE2 : E2 ≤ |p.1| ^ (delta2 n) := by
        simpa only [one_mul, mul_one] using (normalized_source_bound_iff hx one_pos).1 H2
      have hEq : (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU P ψ (t, W) ^ 2) = E2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htP := H.2.2.2.1 W (by rwa [uIcc_of_le hnd.le]) t ht
        dsimp only
        rw [heU _ htP]
      exact hEq.le.trans hE2
  · have hz := regionII_energy_on_curve hn hc hΛ hpP hdeg ψ
    refine ⟨?_, ?_⟩
    · rw [hz.1]; positivity
    · intro W hW
      have hWV : W = V := by linarith [hW.1, hW.2]
      subst W
      rw [hz.2]
      positivity

end CriticalCollapse.RiiOwnerA
