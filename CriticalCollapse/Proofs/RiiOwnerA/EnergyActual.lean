module

public import CriticalCollapse.Proofs.RiiOwnerA.SourceChartInputs
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyRestriction
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyChart
public import CriticalCollapse.Proofs.RiiOwnerA.BoundarySource

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#choice-delta1 and #choice-delta2
(arXiv v1 L.1713, L.1677): both half-energy improvements for the actual frozen
fields and actual RI traces at the stated source choices of delta1 and delta2.
One cutoff precedes signs, initial times, fields and bootstrap corners; no
coefficient, regularity, boundary, or wave-equation input remains to instantiate. -/
theorem improveA1A2_actual_energy (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      (∀ p ∈ E,
        let V := coordV n p.2
        let R := regionIIRect n c Λ uIn p.1 V
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV R ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV R ψ (t, W) ^ 2) ≤ |p.1| ^ (Riia291.delta1 n)) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU R ψ (t, W) ^ 2) ≤ |p.1| ^ (Riia291.delta2 n))) →
      ∀ p ∈ E,
      let V := coordV n p.2
      let P := regionIIRect n c Λ uIn p.1 V
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1, W) ^ 2) +
        Riia291.regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2) ≤
          (1 / 2) * |p.1| ^ (Riia291.delta1 n)) ∧
      (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * partialU P ψ (t, V) ^ 2) ≤
        (1 / 2) * |p.1| ^ (Riia291.delta2 n) := by
  obtain ⟨UI, hUI, L, hL, HI⟩ := actual_source_chart_inputs n hn Λ hΛ A hA
  obtain ⟨UB, hUB, Cb, hCb, HB⟩ := boundary_energy_on_bootstrap_chart n hn Λ hΛ A hA
  obtain ⟨UW, hUW, HW⟩ := differenceEquationPsi_bootstrap_chart n hn Λ hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := improveA1A2_energy_common_chart n hn Λ hΛ L hL Cb hCb.le
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [UI, UB, UW, UC] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot hEnergy
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1, HU UI (by simp)], huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1, HU UB (by simp)], huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1, HU UW (by simp)], huIn.2⟩
  have hδ := Riia291.choiceDelta_parameters hn hc
  have HI' := HI c hc uIn huI Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
    (Riia291.delta1 n) (Riia291.delta2 n) hδ.2.1 hδ.2.2.1 hEnergy
  have HB' := HB c hc uIn huB Ω2 r φ uTilde vTilde hTilde hSol hData
  have HW' := HW c hc uIn huW Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  intro p hp V P RI θC φC φa ψ
  have hn1 : 1 ≤ n := by omega
  have hpP : (p.1, V) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hpG := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1, V)).1 hpP
  have hxC : |p.1| ≤ UC := by
    rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1, HU UC (by simp)]
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    obtain ⟨hF, hA, hB, htheta, heta, hbounds⟩ := HI' p hp hnd
    obtain ⟨hψ, hEq⟩ := HW' p hp hnd
    obtain ⟨_, hbV, _, hbU, _⟩ := HB' p hp hnd
    have hE := hEnergy p hp
    have hflux0 : 0 ≤ ∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1, W) ^ 2 := by
      apply intervalIntegral.integral_nonneg hnd.le
      intro W hW; positivity
    have hA1 : Riia291.regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2) ≤
        |p.1| ^ (Riia291.delta1 n) := by
      dsimp only [Riia291.regionIntegral]
      linarith [hE.1]
    have hFlux := bootstrap_energy_fixed_flux hn hc hΛ hpP hnd hψ (δ := Riia291.delta1 n) (by
      intro t ht
      have htP : (t, V) ∈ P := hgeom.2.2.2.1 V
        (by rw [uIcc_of_le hnd.le]; exact ⟨hnd.le, le_rfl⟩)
        t (by rw [uIcc_of_le (by linarith [ht.1, ht.2] : p.1 ≤ uCurve c Λ (-|V| ^ (2 * n)))]; exact ht)
      have hmap := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp htP
      have hV : coordV n (Eiib299.chartW n (t, V)).2 = V := SmallB151.coordV_negPow hn1 hpG.2.2.2.le
      have H := (hEnergy (Eiib299.chartW n (t, V)) hmap).1
      simpa only [Eiib299.chartW, SmallB151.coordV_negPow hn1 hpG.2.2.2.le,
        Riia291.regionIntegral] using H)
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
    apply HC c hc uIn p.1 V hpP hxC _ _ _ _ _ ψ hψ hF hA hB htheta heta hbounds hA1 hE.2 hFlux
      (by simpa only [← hcast, Real.rpow_natCast] using hEq) hbV hbU
  · have hz := Riia291.regionII_energy_on_curve hn hc hΛ hpP hdeg ψ
    rw [hz.1, hz.2]
    exact ⟨by positivity, by positivity⟩

end CriticalCollapse.RiiOwnerA
