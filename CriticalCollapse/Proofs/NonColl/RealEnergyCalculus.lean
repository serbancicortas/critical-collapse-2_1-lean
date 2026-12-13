module

public import CriticalCollapse.Proofs.NonColl.RealWeightedBulk
public import CriticalCollapse.Proofs.Riia291.EnergyProducts

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4): additivity on the actual real chart. -/
theorem l94Audit_realBulkAdd {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    ContinuousOn f S → ContinuousOn g S →
    B (fun p => f p + g p) = B f + B g := by
  intro m a V b S B hf hg
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨hub, _, _, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hfi := (l94Audit_realFubini hm hcn hΛ hp hf).2.1
  have hgi := (l94Audit_realFubini hm hcn hΛ hp hg).2.1
  dsimp only [B]
  rw [← intervalIntegral.integral_add hfi hgi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hub] at ht
  obtain ⟨_, ha, hmem⟩ := hvert t ht
  have hf' := (hf.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  have hg' := (hg.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  exact intervalIntegral.integral_add hf' hg'

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4): monotonicity on the actual real chart. -/
theorem l94Audit_realBulkMono {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    ContinuousOn f S → ContinuousOn g S → (∀ p ∈ S, f p ≤ g p) →
    B f ≤ B g := by
  intro m a V b S B hf hg h
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨hub, _, _, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hfi := (l94Audit_realFubini hm hcn hΛ hp hf).2.1
  have hgi := (l94Audit_realFubini hm hcn hΛ hp hg).2.1
  refine intervalIntegral.integral_mono_on hub hfi hgi (fun t ht => ?_)
  obtain ⟨_, ha, hmem⟩ := hvert t ht
  have hf' := (hf.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  have hg' := (hg.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  exact intervalIntegral.integral_mono_on ha hf' hg' (fun W hW => h (t,W) (hmem W hW))


/-- Graph node L94-AUDIT (L1294-CLOSE §3.4): pointwise real curve weights on
both closed families of slices, including the collapsed triangle. -/
theorem l94Audit_realBulkWeights {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) :
    let m := 1 / (2 * (1 - c ^ 2))
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    ∀ p ∈ S, u ≤ p.1 ∧ |p.1| ≤ |u| ∧ |p.2| ≤ K * |p.1| ^ (2 - alphaC c) := by
  intro m K S p hpS
  have hcn : c ≠ 0 := by intro h; norm_num [h] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨z,hz,rfl⟩ := hpS
  have hzu : u ≤ z.1 := hz.2.1
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1 _ ⟨z,hz,rfl⟩
  refine ⟨hzu,?_,?_⟩
  · rw [abs_of_neg hneg.1, abs_of_neg hp.2.1]
    linarith
  · have hcurve := (l94Audit_realChartDiffeomorphism hm 1).strictMonoOn.monotoneOn
      (vCurve_neg_of_neg hcn hΛ hz.1.2.1) hz.1.2.2.2 hz.1.2.2.1
    change l94VChart (1 / (2 * (1 - c ^ 2))) (vCurve c Λ z.1) ≤ l94VChart m z.2 at hcurve
    rw [l94Audit_realChartCurve hcn hc1 hΛ hz.1.2.1] at hcurve
    rw [abs_of_neg hneg.2]
    linarith

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4): equality on the real source
triangle preserves its iterated integral. -/
theorem l94Audit_realBulkCongr {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    EqOn f g S → B f = B g := by
  intro m a V b S B h
  obtain ⟨hub, _, _, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hub] at ht
  apply intervalIntegral.integral_congr
  intro W hW
  rw [uIcc_of_le (hvert t ht).2.1] at hW
  exact h ((hvert t ht).2.2 W hW)

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1641–1675): weighted
Cauchy–Schwarz against an arbitrary real monomial on the actual triangle.
The power kernel is valid across the low-m logarithmic transition. -/
theorem l94Audit_realModelProduct {c Λ uIn u v C δ a b d : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let hi := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi, ∫ W in lo t..V, F (t,W)
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    let E := 2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1
    ContinuousOn f S → B (fun p => |p.1| ^ d * f p ^ 2) ≤ C * |u| ^ δ →
    -1 < 2 * b → 0 < E →
    B (fun p => |p.1| ^ a * |p.2| ^ b * |f p|) ≤
      ((C + K ^ (2 * b + 1) / ((2 * b + 1) * E)) / 2) * |u| ^ ((δ + E) / 2) := by
  intro m lo V hi S B K E hf hF hb hE
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1
  let g : ℝ × ℝ → ℝ := fun p => |p.1| ^ a * |p.2| ^ b
  have hg : ContinuousOn g S := (Bulk.power_fst_continuous (fun p h => (hneg p h).1) a).mul
    (Bulk.power_snd_continuous (fun p h => (hneg p h).2) b)
  have hkernel := l94Audit_realChartBulkPower (d := 2 * a - d) (e := 2 * b) hc hc1 hΛ hp hb hE
  have hG : B (fun p => |p.1| ^ (-d) * g p ^ 2) ≤
      K ^ (2 * b + 1) / ((2 * b + 1) * E) * |u| ^ E := by
    have heq := l94Audit_realBulkCongr hc hc1 hΛ hp (f := fun p => |p.1| ^ (-d) * g p ^ 2)
      (g := fun p => |p.1| ^ (2 * a - d) * |p.2| ^ (2 * b)) (by
        intro p hp
        exact Riia291.monomial_weighted_sq (abs_pos.mpr (hneg p hp).1.ne)
          (abs_pos.mpr (hneg p hp).2.ne) a b d)
    change B (fun p => |p.1| ^ (-d) * g p ^ 2) = _ at heq
    rw [heq]
    exact hkernel
  have H := l94Audit_realWeightedBulk hc hc1 hΛ hp hf hg hF hG
  have heq := l94Audit_realBulkCongr hc hc1 hΛ hp
    (f := fun p => |f p * g p|) (g := fun p => |p.1| ^ a * |p.2| ^ b * |f p|) (by
      intro p hp
      dsimp [g]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      ring)
  change B (fun p => |f p * g p|) = _ at heq
  change B (fun p => |f p * g p|) ≤ _ at H
  rwa [heq] at H

end CriticalCollapse.NonColl
