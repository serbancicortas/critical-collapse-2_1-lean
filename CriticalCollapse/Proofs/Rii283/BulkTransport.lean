module

public import CriticalCollapse.Proofs.Rii283.BulkCalculus
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1477, L.1598–1604):
exact one-dimensional change of variables v=-|V|^(2n) on a negative interval,
with the positive source Jacobian. -/
lemma negative_chart_integral (n : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-|a| ^ (2 * n)) (-|b| ^ (2 * n)))) :
    (∫ v in -|a| ^ (2 * n)..-|b| ^ (2 * n), f v) =
      ∫ W in a..b, (2 * (n : ℝ) * |W| ^ (2 * n - 1)) * f (-|W| ^ (2 * n)) := by
  let w : ℝ → ℝ := fun W => -|W| ^ (2 * n)
  let j : ℝ → ℝ := fun W => 2 * (n : ℝ) * |W| ^ (2 * n - 1)
  have hw (W : ℝ) (hW : W ∈ uIcc a b) : HasDerivAt w (j W) W := by
    rw [uIcc_of_le hab] at hW
    have hW0 : W < 0 := hW.2.trans_lt hb
    have ht := ((hasDerivAt_neg W).pow (2 * n)).neg
    have heq : w =ᶠ[nhds W] (fun t : ℝ => -(-t) ^ (2 * n)) := by
      filter_upwards [Iio_mem_nhds hW0] with t ht
      dsimp [w]
      rw [abs_of_neg ht]
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    dsimp [j]
    rw [abs_of_neg hW0]
    convert ht using 1
    push_cast
    ring
  have hj : ContinuousOn j (uIcc a b) := by dsimp [j]; fun_prop
  have hmap : w '' uIcc a b ⊆ Icc (w a) (w b) := by
    rintro v ⟨W, hW, rfl⟩
    rw [uIcc_of_le hab] at hW
    have hW0 : W < 0 := hW.2.trans_lt hb
    have ha0 : a < 0 := hab.trans_lt hb
    have hWa : |W| ≤ |a| := by rw [abs_of_neg hW0, abs_of_neg ha0]; linarith [hW.1]
    have hbW : |b| ≤ |W| := by rw [abs_of_neg hb, abs_of_neg hW0]; linarith [hW.2]
    exact ⟨neg_le_neg (pow_le_pow_left₀ (abs_nonneg W) hWa _),
      neg_le_neg (pow_le_pow_left₀ (abs_nonneg b) hbW _)⟩
  have H := intervalIntegral.integral_comp_mul_deriv' hw hj (hf.mono hmap)
  dsimp only [Function.comp_def, w, j] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  intro W _
  exact mul_comm _ _

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the literal source double integral equals its (u,V) expression. This transports
any continuous scalar integrand, without requiring ambient differentiability. -/
lemma bulk_integral_chart {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u v : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, v) ∈ regionII c Λ uIn)
    {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Riixi300.regionIIBoot c Λ uIn u v)) :
    (∫ t in u..uCurve c Λ v, ∫ s in vCurve c Λ t..v, f (t, s)) =
      ∫ t in u..uCurve c Λ (-|coordV n v| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..coordV n v,
          (2 * (n : ℝ) * |W| ^ (2 * n - 1)) * f (t, -|W| ^ (2 * n)) := by
  have hn1 : 1 ≤ n := by omega
  have hq0 := (Eiib299.csq_bounds_of_eq hn hc).2.2.1
  have hcn : c ≠ 0 := by intro hz; simp [hz] at hq0
  have huv : u ≤ uCurve c Λ v := (Riixi300.vCurve_le_iff_le_uCurve hcn hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1
  have hb := Riixi300.uCurve_neg_of_neg hcn hΛ hp.2.2.2
  have hboot : (u, v) ∈ Riixi300.regionIIBoot c Λ uIn u v := ⟨hp, le_rfl, huv, le_rfl⟩
  rw [SmallB151.negPow_coordV hn1 hp.2.2.2.le]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le huv] at ht
  have ht0 : t < 0 := ht.2.trans_lt hb
  have hvc : vCurve c Λ t ≤ v := (Riixi300.vCurve_le_iff_le_uCurve hcn hΛ ht0 hp.2.2.2).2 ht.2
  have hVc : coordV n (vCurve c Λ t) ≤ coordV n v := by
    apply (SmallB151.coordV_le_iff hn1 (SmallB151.vCurve_nonpos c Λ t)
      (SmallB151.coordV_neg hp.2.2.2)).2
    rwa [SmallB151.negPow_coordV hn1 hp.2.2.2.le]
  have hs : ContinuousOn (fun s => f (t, s)) (Icc (vCurve c Λ t) v) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => Riixi300.mem_regionIIBoot_of_segment hcn hΛ hp.2.2.2 hboot ht hs)
  have H := negative_chart_integral n hVc (SmallB151.coordV_neg hp.2.2.2) (by
    simpa only [SmallB151.negPow_coordV hn1 (SmallB151.vCurve_nonpos c Λ t),
      SmallB151.negPow_coordV hn1 hp.2.2.2.le] using hs)
  simpa only [SmallB151.negPow_coordV hn1 (SmallB151.vCurve_nonpos c Λ t),
    SmallB151.negPow_coordV hn1 hp.2.2.2.le] using H

end CriticalCollapse.Rii283.Bulk
