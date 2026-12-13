module

public import CriticalCollapse.Proofs.NonColl.RealTriangle
public import CriticalCollapse.Proofs.NonColl.RealFubini
public import CriticalCollapse.Proofs.Rii283.SliceIntegrals

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1598–1605):
explicit power bounds for the bulk kernels on the actual real outgoing
triangle, including the integrated `|u'|⁻¹` kernel from A1. -/
theorem l94Audit_realChartBulkPower {c Λ uIn u v d e : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (he : -1 < e)
    (hd : 0 < d + (2 - alphaC c) * (e + 1) + 1) :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    let f := d + (2 - alphaC c) * (e + 1)
    (∫ t in u..b, ∫ W in a t..V, |t| ^ d * |W| ^ e) ≤
      K ^ (e + 1) / ((e + 1) * (f + 1)) * |u| ^ (f + 1) := by
  intro m a V b K f
  obtain ⟨hub, haV, hneg, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  have hV : V < 0 := (l94Audit_chartInverse hm).1 hp.2.2.2
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
  have hct : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ d * |p.2| ^ e) S := by
    apply ContinuousOn.mul
    · exact (continuous_abs.comp continuous_fst).continuousOn.rpow_const
        (fun p h => Or.inl (abs_ne_zero.mpr (hneg p h).1.ne))
    · exact (continuous_abs.comp continuous_snd).continuousOn.rpow_const
        (fun p h => Or.inl (abs_ne_zero.mpr (hneg p h).2.ne))
  have hfi := (l94Audit_realFubini hm hcn hΛ hp hct).2.1
  have htneg (t : ℝ) (ht : t ∈ Icc u b) : t < 0 :=
    (hneg (t,V) ((hvert t ht).2.2 V ⟨(hvert t ht).2.1,le_rfl⟩)).1
  have hbneg : b < 0 := htneg b ⟨hub,le_rfl⟩
  let C₁ := K ^ (e + 1) / (e + 1)
  have hC : 0 ≤ C₁ := div_nonneg (Real.rpow_nonneg hK.le _) (by linarith)
  have hbound (t : ℝ) (ht : t ∈ Icc u b) :
      (∫ W in a t..V, |t| ^ d * |W| ^ e) ≤ C₁ * |t| ^ f := by
    have hx := abs_pos.mpr (htneg t ht).ne
    have hwi := negative_power_integral_le (q := -e) (by linarith) (hvert t ht).2.1 hV
    rw [neg_neg, show 1 - -e = e + 1 by ring] at hwi
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hwi (Real.rpow_nonneg hx.le d)).trans_eq ?_
    have ha : |a t| = K * |t| ^ (2 - alphaC c) := by
      have h := l94Audit_realChartCurve hcn hc1 hΛ (htneg t ht)
      change a t = -(K * |t| ^ (2 - alphaC c)) at h
      rw [h, abs_neg, abs_of_nonneg (by positivity)]
    rw [ha, Real.mul_rpow hK.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    dsimp only [C₁,f]
    rw [Real.rpow_add hx]
    ring
  have hcont : ContinuousOn (fun t : ℝ => |t| ^ f) (Icc u b) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_ne_zero.mpr (htneg t ht).ne))
  have hM := intervalIntegral.integral_mono_on hub hfi
    ((hcont.intervalIntegrable_of_Icc hub).const_mul C₁) hbound
  rw [intervalIntegral.integral_const_mul] at hM
  have hI := negative_power_integral_le (q := -f) (by change 0 < f + 1 at hd; linarith) hub hbneg
  rw [neg_neg, show 1 - -f = f + 1 by ring] at hI
  exact (hM.trans (mul_le_mul_of_nonneg_left hI hC)).trans_eq (by
    dsimp only [C₁]
    rw [div_mul_eq_div_div]
    ring)

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1598–1605):
A2 gives a bulk incoming-energy bound in the real outgoing chart. The
standing source weights are integrated on the actual compact triangle. -/
theorem l94Audit_realIncomingBulk {c Λ uIn u v δ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let V := l94VChart m v
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    ContinuousOn g S →
    (∀ W ∈ Icc (a u) V, (∫ t in u..b W, |t| ^ (c ^ 2) * g (t,W) ^ 2) ≤ |u| ^ δ) →
    (∫ t in u..b V, ∫ W in a t..V, |t| ^ (c ^ 2) * g (t,W) ^ 2) ≤
      K * |u| ^ (δ + (2 - alphaC c)) ∧
    (∫ t in u..b V, ∫ W in a t..V, |t| * g (t,W) ^ 2) ≤
      K * |u| ^ (δ + (2 - alphaC c) + 1 - c ^ 2) := by
  intro m a b V S K hg hA
  obtain ⟨_, haV, hneg, _, hhor, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  have hV : V < 0 := (l94Audit_chartInverse hm).1 hp.2.2.2
  have hu : u < 0 := hp.2.1
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have ha : a u = -(K * |u| ^ (2 - alphaC c)) := l94Audit_realChartCurve hcn hc1 hΛ hu
  let f : ℝ × ℝ → ℝ := fun p => |p.1| ^ (c ^ 2) * g p ^ 2
  let F : ℝ × ℝ → ℝ := fun p => |p.1| * g p ^ 2
  have hfc : ContinuousOn f S :=
    ((continuous_abs.comp continuous_fst).continuousOn.rpow_const
      (fun p h => Or.inl (abs_ne_zero.mpr (hneg p h).1.ne))).mul (hg.pow 2)
  have hFc : ContinuousOn F S := (continuous_abs.comp continuous_fst).continuousOn.mul (hg.pow 2)
  have hfub := l94Audit_realFubini hm hcn hΛ hp hfc
  have hFub := l94Audit_realFubini hm hcn hΛ hp hFc
  have hlength : V - a u ≤ K * |u| ^ (2 - alphaC c) := by rw [ha]; linarith
  have hx := abs_pos.mpr hu.ne
  have hlengthPow (x : ℝ) :
      (V - a u) * |u| ^ x ≤ K * |u| ^ (x + (2 - alphaC c)) := by
    calc
      _ ≤ (K * |u| ^ (2 - alphaC c)) * |u| ^ x :=
        mul_le_mul_of_nonneg_right hlength (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [Real.rpow_add hx]; ring
  constructor
  · change (∫ t in u..b V, ∫ W in a t..V, f (t,W)) ≤ _
    rw [← hfub.2.2]
    have hM := intervalIntegral.integral_mono_on haV hfub.1
      (intervalIntegrable_const (c := |u| ^ δ)) hA
    rw [intervalIntegral.integral_const, smul_eq_mul] at hM
    exact hM.trans (hlengthPow δ)
  · change (∫ t in u..b V, ∫ W in a t..V, F (t,W)) ≤ _
    rw [← hFub.2.2]
    have hbound (W : ℝ) (hW : W ∈ Icc (a u) V) :
        (∫ t in u..b W, F (t,W)) ≤ |u| ^ (δ + (1 - c ^ 2)) := by
      obtain ⟨hub, _, hs⟩ := hhor W hW
      have hfs := hfc.comp (continuousOn_id.prodMk continuousOn_const) hs
      have hFs := hFc.comp (continuousOn_id.prodMk continuousOn_const) hs
      have hpt (t : ℝ) (ht : t ∈ Icc u (b W)) :
          F (t,W) ≤ |u| ^ (1 - c ^ 2) * f (t,W) := by
        have ht0 := (hneg (t,W) (hs t ht)).1
        have htpos := abs_pos.mpr ht0.ne
        have htu : |t| ≤ |u| := by rw [abs_of_neg ht0, abs_of_neg hu]; linarith [ht.1]
        have heq : F (t,W) = |t| ^ (1 - c ^ 2) * f (t,W) := by
          dsimp [F,f]
          rw [← mul_assoc, ← Real.rpow_add htpos, sub_add_cancel, Real.rpow_one]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow htpos.le htu (sub_nonneg.mpr hc1.le)) (by
          dsimp [f]; positivity)
      have hI := intervalIntegral.integral_mono_on hub (hFs.intervalIntegrable_of_Icc (μ := volume) hub)
        ((hfs.intervalIntegrable_of_Icc (μ := volume) hub).const_mul (|u| ^ (1 - c ^ 2)))
        (fun t ht => by simpa only [Function.comp_apply,id_eq] using hpt t ht)
      rw [intervalIntegral.integral_const_mul] at hI
      refine (hI.trans (mul_le_mul_of_nonneg_left (hA W hW) (Real.rpow_nonneg hx.le _))).trans_eq ?_
      rw [Real.rpow_add hx, mul_comm]
    have hM := intervalIntegral.integral_mono_on haV hFub.1
      (intervalIntegrable_const (c := |u| ^ (δ + (1 - c ^ 2)))) hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hM
    exact (hM.trans (hlengthPow (δ + (1 - c ^ 2)))).trans_eq (by ring_nf)

end CriticalCollapse.NonColl
