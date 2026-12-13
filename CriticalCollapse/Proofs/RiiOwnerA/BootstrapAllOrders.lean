module

public import CriticalCollapse.Proofs.RiiOwnerA.EnergyActual
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyIncomingRestriction
public import CriticalCollapse.Proofs.RiiOwnerA.A4Final

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes RII-BC and RII-SM (RII-MAIN-GAPS §6.3 BS2, §6.5):
all four actual source bootstrap assumptions improve to one half at one cutoff
chosen before the finite regularity order, both canonical signs, fields and
corners. The full A2 family uses derivatives on the original carrier. -/
theorem bootstrap_improvements_all_orders (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ k : ℕ, ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution k Λ D Ω2 r φ →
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
      (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
        (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU P ψ (t, W) ^ 2) ≤
          (1 / 2) * |p.1| ^ (Riia291.delta2 n)) ∧
      |Ω2 p / partialV D r p - gammaA c Λ p| ≤
        (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV D r p - dvRA c Λ p| ≤
        (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  obtain ⟨UE, hUE, HE⟩ := improveA1A2_actual_energy n hn Λ hΛ A hA
  obtain ⟨UG, hUG, CG, _, HG⟩ := improveA3Gamma n hn Λ hΛ A hA
  obtain ⟨UD, hUD, CD, _, HD⟩ := improveA4Dvr_finalEstimates n hn Λ hΛ A hA
  obtain ⟨UW, hUW, HW⟩ := differenceEquationPsi_bootstrap_chart n hn Λ hΛ A hA
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [UE, UG, UD, UW] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn k Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot hEnergy
  have hSol2 : IsDoubleNullSolution 2 Λ D Ω2 r φ := by
    have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hSol.1
    have hkr : (3 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by have := hSol.1; omega : 3 ≤ k + 1)
    exact ⟨le_rfl, hSol.2.1, hSol.2.2.1.of_le hk, hSol.2.2.2.1.of_le hkr,
      hSol.2.2.2.2.1.of_le hk, hSol.2.2.2.2.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1, HU UE (by simp)], huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1, HU UG (by simp)], huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1, HU UD (by simp)], huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1, HU UW (by simp)], huIn.2⟩
  have hδ := Riia291.choiceDelta_parameters hn hc
  have HE' := HE c hc uIn huE Ω2 r φ uTilde vTilde hTilde hSol2 hData hBoot hEnergy
  have HG' := HG c hc uIn huG Ω2 r φ uTilde vTilde hTilde hSol2 hData hBoot
    (Riia291.delta1 n) (Riia291.delta2 n) hδ.2.1 hδ.2.2.1 hEnergy
  have HD' := HD c hc uIn huD Ω2 r φ uTilde vTilde hTilde hSol2 hData hBoot
    (Riia291.delta1 n) (Riia291.delta2 n) hδ.2.1 hδ.2.2.1 hEnergy
  have HW' := HW c hc uIn huW Ω2 r φ uTilde vTilde hTilde hSol2 hData hBoot
  intro p hp V P RI θC φC φa ψ
  refine ⟨(HE' p hp).1, ?_, (HG' p hp).2.2.2.2, (HD' p hp).2⟩
  have hn1 : 1 ≤ n := by omega
  have hpP : (p.1, V) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hpG := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1, V)).1 hpP
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have H := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    have hψ := (HW' p hp hnd).1
    apply bootstrap_energy_fixed_incoming hn hc hΛ hpP hnd hψ (by positivity)
    intro W hW
    have hpW := H.2.2.2.2 p.1 (by
      rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le]
      exact ⟨le_rfl, (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le⟩) W
      (by rwa [uIcc_of_le hnd.le])
    have hmap := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp hpW
    have hWneg : W < 0 := hW.2.trans_lt hpG.2.2.2
    have HB := (HE' (Eiib299.chartW n (p.1, W)) hmap).2
    simpa only [Eiib299.chartW, SmallB151.coordV_negPow hn1 hWneg.le] using HB
  · intro W hW
    have hWV : W = V := by linarith [hW.1, hW.2]
    subst W
    have hz := (SmallB151.regionIIRect_degenerate hn hc hΛ hpP hdeg).2
    rw [hz, intervalIntegral.integral_same]
    positivity

end CriticalCollapse.RiiOwnerA
