module

public import CriticalCollapse.Proofs.RiiOwnerA.SourceBulk
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyActual

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy,
#improve-A2-du-energy and #choice-delta1/2 (arXiv v1 L.1690–1736): the complete
actual-source energy conclusions, retaining all thirteen individual bulk
estimates and both factor-one-half improvements at the source delta choices.
One cutoff and constant precede both signs, fields and bootstrap corners. -/
theorem improveA1A2_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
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
      let P := regionIIRect n c Λ uIn p.1 (coordV n p.2)
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let R := regionII c Λ uIn
    let w := Eiib299.chartW n
    let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let F : ℝ × ℝ → ℝ := fun q => weight q * Fa (w q)
    let eU := partialU P ψ
    let eV := partialV P ψ
    (Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + (Riia291.delta2 n) + c ^ 2 + 5 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + (Riia291.delta2 n) + c ^ 2 + 1 + alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |F q * eV q|) ≤
        C * |p.1| ^ ((Riia291.delta1 n) / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2) * eV q ^ 2) ≤
        C * |p.1| ^ ((Riia291.delta1 n) + c ^ 2 + 1) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + 3 * c ^ 2 + alphaC c + 1) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 3 - alphaC c)) * |eU q * eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + (Riia291.delta2 n) + c ^ 2 + 5 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (-alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2 - alphaC c)) * |eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + 4 + 2 * c ^ 2 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + (Riia291.delta2 n) + c ^ 2 + 1 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2) * |F q * eU q|) ≤
        C * |p.1| ^ ((Riia291.delta2 n) / 2 + c ^ 2 + 2 - alphaC c) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eU q|) ≤
        C * |p.1| ^ ((Riia291.delta2 n) / 2 + 2 * c ^ 2 + 1) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|) ≤
        C * |p.1| ^ (((Riia291.delta1 n) + (Riia291.delta2 n) + 3 * c ^ 2 + 3 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2) ≤
        C * |p.1| ^ ((Riia291.delta2 n) + 3 - alphaC c + c ^ 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|) ≤
        C * |p.1| ^ (((Riia291.delta2 n) + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) ∧
      ((∫ W in coordV n (vCurve c Λ p.1)..coordV n p.2, partialV P ψ (p.1, W) ^ 2) +
        Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2) ≤
          (1 / 2) * |p.1| ^ (Riia291.delta1 n)) ∧
      (∫ t in p.1..uCurve c Λ (-|coordV n p.2| ^ (2 * n)), |t| ^ (c ^ 2) * partialU P ψ (t, coordV n p.2) ^ 2) ≤
        (1 / 2) * |p.1| ^ (Riia291.delta2 n) := by
  obtain ⟨UB, hUB, C, hC, HB⟩ := actual_energy_bulk_pieces n hn Λ hΛ A hA
  obtain ⟨UE, hUE, HE⟩ := improveA1A2_actual_energy n hn Λ hΛ A hA
  refine ⟨min UB UE, lt_min hUB hUE, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot hEnergy p hp
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1, min_le_left UB UE], huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1, min_le_right UB UE], huIn.2⟩
  have hδ := Riia291.choiceDelta_parameters hn hc
  exact ⟨HB c hc uIn huB Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
    (Riia291.delta1 n) (Riia291.delta2 n) hδ.2.1 hδ.2.2.1 hEnergy p hp,
    HE c hc uIn huE Ω2 r φ uTilde vTilde hTilde hSol hData hBoot hEnergy p hp⟩

end CriticalCollapse.RiiOwnerA
