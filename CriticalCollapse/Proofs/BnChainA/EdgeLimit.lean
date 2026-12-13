module

public import CriticalCollapse.Proofs.BnChainA.OperatorLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, weighted edge factors
: the ratio of two uniformly converging positive
radius ratios has all fixed real powers converging uniformly to one. -/
theorem bnc09RpLoc_edge_factor_uniform_limit {α : Type*}
    {bn dn : ℕ → α → ℝ} (a : ℝ)
    (hb : TendstoUniformly bn (fun _ => 1) atTop)
    (hd : TendstoUniformly dn (fun _ => 1) atTop) :
    TendstoUniformly (fun n p => (bn n p)^a/(dn n p)^a) (fun _ => 1) atTop := by
  have hb' := tendsto_prod_top_iff.mpr hb
  have hd' := tendsto_prod_top_iff.mpr hd
  have hp := (Real.continuousAt_rpow_const (1:ℝ) a (Or.inl (by norm_num))).tendsto
  have hh := (hp.comp hb').div (hp.comp hd') (by simp : (1:ℝ)^a ≠ 0)
  apply tendsto_prod_top_iff.mp
  simp only [Real.one_rpow,div_self (by norm_num : (1:ℝ) ≠ 0)] at hh
  convert hh using 1
  funext p
  rcases p with ⟨n,p⟩
  rfl

/-- Graph node BNC09-Rp-LOC#limit-c3, actual edge-weight convergence
: C1 radius convergence implies uniform
convergence of the actual weighted edge factors, including the axes
whose initial edge point is the zero-radius corner. -/
theorem bnc09RpLoc_actual_edge_weight_limit {c η M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    (vertical : Bool) (hq : 0 < q) :
    TendstoUniformly
      (fun n (p : bncPuncturedQuadrant c η) => edgeWeight c (rn n) vertical q p)
      (fun p => edgeWeight c r vertical q p) atTop := by
  let D := bncPuncturedQuadrant c η
  have hratio : TendstoUniformly (fun n (p : D) => rn n p/r p) (fun _ => 1) atTop := by
    have hh := bnc09RpLoc_radius_ratio_uniform_limit hη
      (gr.regular.of_le (by norm_num)) (fun n => (gn n).regular.of_le (by norm_num))
      gr.corner (fun n => (gn n).corner)
      (fun p hp => by have hh := (bnc0904_radius_comparison gr hp).1; linarith)
      hgrad
    apply tendstoUniformlyOn_univ.mp
    exact (hh.comp (fun p : D => p.val)).mono (fun p _ => p.property)
  have hf := bnc09RpLoc_edge_factor_uniform_limit (q/2)
    (hratio.comp (fun p : D => characteristicMap c η vertical p 0)) hratio
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformly_iff.mp hf δ hδ] with n hn p
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1
    (show (0:ℝ) ∈ Icc 0 (characteristicLength c vertical p) from
      ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical p.property.1⟩)
  by_cases hz : characteristicPoint c vertical p 0 = (c,c)
  · simp only [edgeWeight,hz,gr.corner,(gn n).corner,
      Real.zero_rpow (by linarith : q/2 ≠ 0),zero_div,dist_self]
    exact hδ
  · have heD : characteristicPoint c vertical p 0 ∈ D := ⟨hm,hz⟩
    have hmap : (characteristicMap c η vertical p 0).val = characteristicPoint c vertical p 0 := by
      have hh : characteristicPoint c vertical p 0 ∈ bncPuncturedQuadrant c η := heD
      simp only [characteristicMap,dite_eq_left hh]
    have hh := hn p
    dsimp only [Function.comp_def] at hh
    rw [Real.dist_eq,abs_sub_comm,hmap] at hh
    have hrz := bnc0904_radius_positive gr heD
    have hnz := bnc0904_radius_positive (gn n) heD
    have hrp := bnc0904_radius_positive gr p.property
    have hnp := bnc0904_radius_positive (gn n) p.property
    have he : edgeWeight c (rn n) vertical q p = edgeWeight c r vertical q p *
        ((rn n (characteristicPoint c vertical p 0)/r (characteristicPoint c vertical p 0))^(q/2) /
          (rn n p/r p)^(q/2)) := by
      rw [Real.div_rpow hnz.le hrz.le,Real.div_rpow hnp.le hrp.le]
      dsimp only [edgeWeight]
      field_simp [(Real.rpow_pos_of_pos hrz (q/2)).ne',
        (Real.rpow_pos_of_pos hrp (q/2)).ne',(Real.rpow_pos_of_pos hnp (q/2)).ne']
    rw [Real.dist_eq,abs_sub_comm,he,← mul_sub_one,abs_mul]
    have hb := bnc0904_edgeWeight_bound hη gr vertical hq p
    calc
      _ ≤ 1 * |(rn n (characteristicPoint c vertical p 0)/r (characteristicPoint c vertical p 0))^(q/2) /
          (rn n p/r p)^(q/2)-1| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ < δ := by simpa only [one_mul] using hh

/-- Graph node BNC09-Rp-LOC#limit-c3, actual edge operator limit
: the actual weighted edge multiplier
operators converge in the pointwise Borel supremum norm. -/
theorem bnc09RpLoc_actual_edge_row_limit {c η M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    (vertical : Bool) (hq : 0 < q) :
    Tendsto (fun n => borelEdgeRow hη (gn n) vertical hq) atTop
      (𝓝 (borelEdgeRow hη gr vertical hq)) := by
  exact bnc09RpLoc_borel_multiplier_limit
    (α := bncPuncturedQuadrant c η)
    (An := fun n => borelEdgeRow hη (gn n) vertical hq)
    (A := borelEdgeRow hη gr vertical hq)
    (an := fun n p => edgeWeight c (rn n) vertical q p)
    (a := fun p => edgeWeight c r vertical q p)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (bnc09RpLoc_actual_edge_weight_limit hη gr gn hgrad vertical hq)

end CriticalCollapse.BnChainA
