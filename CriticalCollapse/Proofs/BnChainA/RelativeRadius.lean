module

public import CriticalCollapse.Proofs.BnChainA.PuncturedLimit
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc181

/-- Graph node BNC09-Rp-LOC#limit-c3, singular kernel ratio estimate
: first-derivative control gives relative radius
control uniformly right up to the punctured corner. The vanishing
radius does not require a positive radius minimum on the quadrant. -/
theorem bnc09RpLoc_radius_ratio_bound {c η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    {r s : (ℝ × ℝ) → ℝ}
    (hr : ContDiffOn ℝ 1 r (bnc09Quadrant c η))
    (hs : ContDiffOn ℝ 1 s (bnc09Quadrant c η))
    (hr0 : r (c,c) = 0) (hs0 : s (c,c) = 0)
    (hrlow : ∀ p ∈ bnc09Quadrant c η, (p.2-p.1)/4 ≤ r p)
    (hgrad : ∀ p ∈ bnc09Quadrant c η,
      ‖fderivWithin ℝ s (bnc09Quadrant c η) p-fderivWithin ℝ r (bnc09Quadrant c η) p‖ ≤ δ) :
    ∀ p ∈ bnc09Quadrant c η \ {(c,c)}, |s p/r p-1| ≤ 4*δ := by
  let Q := bnc09Quadrant c η
  have hc : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hc0 : (c,c) ∈ Q := ⟨⟨by linarith,le_rfl⟩,le_rfl,by linarith⟩
  have hd (p : ℝ × ℝ) (hp : p ∈ Q) :=
    (hs.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.sub
      (hr.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  intro p hp
  have hm := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hgrad hc0 hp.1
  have hn : ‖p-(c,c)‖ ≤ p.2-p.1 := by
    change max |p.1-c| |p.2-c| ≤ p.2-p.1
    rw [abs_of_nonpos (sub_nonpos.mpr hp.1.1.2),abs_of_nonneg (sub_nonneg.mpr hp.1.2.1)]
    apply max_le <;> linarith [hp.1.1.2,hp.1.2.1]
  have hpwidth : 0 < p.2-p.1 := by
    have hle : p.1 ≤ p.2 := hp.1.1.2.trans hp.1.2.1
    apply sub_pos.mpr (lt_of_le_of_ne hle ?_)
    intro he
    have hp1 : p.1=c := le_antisymm hp.1.1.2 (he ▸ hp.1.2.1)
    have hp2 : p.2=c := he ▸ hp1
    exact hp.2 (Prod.ext hp1 hp2)
  have hrp : 0 < r p := (by linarith : 0 < (p.2-p.1)/4).trans_le (hrlow p hp.1)
  have hdiff : |s p-r p| ≤ δ*(p.2-p.1) := by
    have he : ‖(s-r) p-(s-r) (c,c)‖ = |s p-r p| := by
      simp only [Pi.sub_apply,hs0,hr0,sub_self,sub_zero,Real.norm_eq_abs]
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hn hδ)
  rw [div_sub_one hrp.ne',abs_div,abs_of_pos hrp]
  apply (div_le_iff₀ hrp).mpr
  nlinarith [hrlow p hp.1]

/-- Graph node BNC09-Rp-LOC#limit-c3, uniform kernel ratio convergence
: C1 convergence of the radius gives r_n/r -> 1
uniformly on the entire punctured closed quadrant. -/
theorem bnc09RpLoc_radius_ratio_uniform_limit {c η : ℝ} (hη : 0 < η)
    {r : (ℝ × ℝ) → ℝ} {rn : ℕ → (ℝ × ℝ) → ℝ}
    (hr : ContDiffOn ℝ 1 r (bnc09Quadrant c η))
    (hrn : ∀ n, ContDiffOn ℝ 1 (rn n) (bnc09Quadrant c η))
    (hr0 : r (c,c) = 0) (hrn0 : ∀ n, rn n (c,c) = 0)
    (hrlow : ∀ p ∈ bnc09Quadrant c η, (p.2-p.1)/4 ≤ r p)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bnc09Quadrant c η))
      (fderivWithin ℝ r (bnc09Quadrant c η)) atTop (bnc09Quadrant c η)) :
    TendstoUniformlyOn (fun n p => rn n p/r p) (fun _ => 1) atTop
      (bnc09Quadrant c η \ {(c,c)}) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ζ hζ
  have he := Metric.tendstoUniformlyOn_iff.mp hgrad (ζ/8) (by positivity)
  filter_upwards [he] with n hn p hp
  have hb := bnc09RpLoc_radius_ratio_bound hη (by positivity : 0 ≤ ζ/8)
    hr (hrn n) hr0 (hrn0 n) hrlow (fun q hq => by
      have heq := hn q hq
      rw [dist_eq_norm, norm_sub_rev] at heq
      exact heq.le) p hp
  rw [Real.dist_eq,abs_sub_comm]
  linarith

end CriticalCollapse.BnChainA
