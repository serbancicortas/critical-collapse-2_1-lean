module

public import CriticalCollapse.Proofs.NonColl.RealEnergyCalculus

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1663):
the first incoming cross term follows from the actual outgoing slice
flux and incoming energy, without an integer-parameter comparison.
The reciprocal coefficient is explicit at the fixed source exponent. -/
theorem l94Audit_realIncomingCrossEnergy {c Λ uIn u v δ₁ δ₂ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (hδ : 0 < δ₁ + c ^ 2 - 1)
    {eU eV : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let hi : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi V, ∫ W in lo t..V, F (t,W)
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    ContinuousOn eU S → ContinuousOn eV S →
    (∀ t ∈ Icc u (hi V), (∫ W in lo t..V, eV (t,W) ^ 2) ≤ |t| ^ δ₁) →
    (∀ W ∈ Icc (lo u) V, (∫ t in u..hi W, |t| ^ (c ^ 2) * eU (t,W) ^ 2) ≤ |u| ^ δ₂) →
    B (fun p => |p.1| ^ (c ^ 2 - 1) * |eU p * eV p|) ≤
      ((K + (δ₁ + c ^ 2 - 1)⁻¹) / 2) *
        |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) := by
  intro m lo V hi S B K heU heV hflux hA2
  obtain ⟨hub,_,hneg,hvert,_,_⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hcn : c ≠ 0 := by intro h; norm_num [h] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  have hX := abs_pos.mpr hp.2.1.ne
  have htneg (t : ℝ) (ht : t ∈ Icc u (hi V)) : t < 0 :=
    (hneg (t,V) ((hvert t ht).2.2 V ⟨(hvert t ht).2.1,le_rfl⟩)).1
  have hbneg : hi V < 0 := htneg _ ⟨hub,le_rfl⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ (c ^ 2 - 2) * eV p ^ 2) S :=
    (Bulk.power_fst_continuous (fun p h => (hneg p h).1) _).mul (heV.pow 2)
  have hI := (l94Audit_realFubini hm hcn hΛ hp hcont).2.1
  let E := δ₁ + c ^ 2 - 1
  have hE : 0 < E := hδ
  have hpt (t : ℝ) (ht : t ∈ Icc u (hi V)) :
      (∫ W in lo t..V, |t| ^ (c ^ 2 - 2) * eV (t,W) ^ 2) ≤ |t| ^ (E - 1) := by
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hflux t ht) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (abs_pos.mpr (htneg t ht).ne)]
    congr 1
    dsimp [E]
    ring
  have hct : ContinuousOn (fun t : ℝ => |t| ^ (E - 1)) (Icc u (hi V)) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_ne_zero.mpr (htneg t ht).ne))
  have hmono := intervalIntegral.integral_mono_on hub hI
    (hct.intervalIntegrable_of_Icc hub) hpt
  have hpower := negative_power_integral_le (q := -(E - 1)) (by linarith) hub hbneg
  rw [neg_neg, show 1 - -(E - 1) = E by ring] at hpower
  have hv : B (fun p => |p.1| ^ (c ^ 2 - 2) * eV p ^ 2) ≤ E⁻¹ * |u| ^ E :=
    (hmono.trans hpower).trans_eq (by ring)
  let g : ℝ × ℝ → ℝ := fun p => |p.1| ^ (c ^ 2 - 1) * eV p
  have hg : ContinuousOn g S := (Bulk.power_fst_continuous (fun p h => (hneg p h).1) _).mul heV
  have hgsq : B (fun p => |p.1| ^ (-c ^ 2) * g p ^ 2) ≤ E⁻¹ * |u| ^ E := by
    have heq := l94Audit_realBulkCongr hc hc1 hΛ hp
      (f := fun p => |p.1| ^ (-c ^ 2) * g p ^ 2)
      (g := fun p => |p.1| ^ (c ^ 2 - 2) * eV p ^ 2) (by
        intro p hp
        dsimp [g]
        rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg p.1),← mul_assoc,
          ← Real.rpow_add (abs_pos.mpr (hneg p hp).1.ne)]
        congr 2
        push_cast
        ring)
    change B (fun p => |p.1| ^ (-c ^ 2) * g p ^ 2) = _ at heq
    rw [heq]
    exact hv
  have hu := (l94Audit_realIncomingBulk hc hc1 hΛ hp heU hA2).1
  have H := l94Audit_realWeightedBulk hc hc1 hΛ hp heU hg hu hgsq
  have heq := l94Audit_realBulkCongr hc hc1 hΛ hp (f := fun p => |eU p * g p|)
    (g := fun p => |p.1| ^ (c ^ 2 - 1) * |eU p * eV p|) (by
      intro p hp
      dsimp [g]
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_mul]
      ring)
  change B (fun p => |eU p * g p|) ≤ _ at H
  change B (fun p => |eU p * g p|) = _ at heq
  rw [heq] at H
  convert H using 1 <;> dsimp only [E,K] <;> ring

end CriticalCollapse.NonColl
