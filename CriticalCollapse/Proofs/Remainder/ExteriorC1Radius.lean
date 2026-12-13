module

public import CriticalCollapse.Proofs.Remainder.ChartWeights
public import CriticalCollapse.Proofs.Remainder.ExteriorIdentities
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- EXT-C1 (EXTE-CLOSE L139–141,L200): the exact radius-wave
difference has the required incoming-derivative weight. -/
theorem exterior_radius_wave_weight {x q η ε Λ S A B O R r L d : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : 0 ≤ q+1)
    (hε : 0 ≤ ε) (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hO : |O| ≤ S*x^q) (hR : |R| ≤ A*ε*x^(q+2-η))
    (hr : |r| ≤ S*x) (hL : |L| ≤ B*ε*x^(q-η))
    (he : 2*d = Λ*(O*R+r*L)) :
    |d| ≤ (|Λ| *S*(A+B)/2)*ε*x^(q+1-η) := by
  have t1a := weighted_mul hx hS (mul_nonneg hA hε) hO hR
  have t1 : |O*R| ≤ S*A*ε*x^(q+1-η) := by
    apply t1a.trans
    have hh := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (show q+1-η ≤ q+(q+2-η) by linarith only [hq]))
      (show 0 ≤ S*(A*ε) by positivity)
    convert hh using 1 <;> ring
  have hr' : |r| ≤ S*x^(1:ℝ) := by simpa using hr
  have t2 : |r*L| ≤ S*B*ε*x^(q+1-η) := by
    convert weighted_mul hx hS (mul_nonneg hB hε) hr' hL using 1 <;> congr 1 <;> ring
  have hh := abs_add_le (O*R) (r*L)
  have hab : |2*d| ≤ |Λ| *(S*A*ε*x^(q+1-η)+S*B*ε*x^(q+1-η)) := by
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,t1,t2]) (abs_nonneg Λ)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hab
  nlinarith only [hab]

/-- EXT-C1 (EXTE-CLOSE L137–141,L200): integrate the actual
radius and incoming-radius differences in V. Only the stated boundary
and first-order size/difference estimates are used by this analytic
helper; its source inputs must still come from the full predecessors. -/
theorem extC1_radius_from_estimates {a b W Λ q η ε S C0 CV CΩ : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a) (hW : W ∈ Ioc 0 1)
    (hq : 0 ≤ q+1) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hC0 : 0 ≤ C0) (hCV : 0 ≤ CV) (hCΩ : 0 ≤ CΩ)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hsize : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |ΩE p| ≤ S*|p.1|^q ∧ |r p| ≤ S*|p.1|)
    (hboundary : ∀ u ∈ Icc a b,
      |rE (u,0)-r (u,0)| ≤ C0*ε*|u|^(q+2-η) ∧
      |partialU (Icc a b ×ˢ Icc 0 W) rE (u,0)-partialU (Icc a b ×ˢ Icc 0 W) r (u,0)| ≤
        C0*ε*|u|^(2-η))
    (hfirst : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |partialV (Icc a b ×ˢ Icc 0 W) rE p-partialV (Icc a b ×ˢ Icc 0 W) r p| ≤
        CV*ε*|p.1|^(q+2-η) ∧ |ΩE p-Ω p| ≤ CΩ*ε*|p.1|^(q-η)) :
    let D := Icc a b ×ˢ Icc 0 W
    ∀ p ∈ D,
      |rE p-r p| ≤ (C0+CV)*ε*|p.1|^(q+2-η) ∧
      |partialU D rE p-partialU D r p| ≤ C0*ε*|p.1|^(2-η)+
        (|Λ| *S*(C0+CV+CΩ)/2)*ε*p.2*|p.1|^(q+1-η) := by
  intro D p hp
  have hD := hs.2.1
  have hcl : D ⊆ closure (interior D) := by
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hab.ne,closure_interior_Icc hW.1.ne]
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrE2 : ContDiffOn ℝ 2 rE D := he.2.2.2.1.of_le (by norm_num)
  have hSlice (y : ℝ) (hy : y ∈ Icc 0 W) : (p.1,y) ∈ D := ⟨hp.1,hy⟩
  have hdR : ∀ y ∈ Icc 0 W, HasDerivWithinAt (fun y => rE (p.1,y)-r (p.1,y))
      (partialV D rE (p.1,y)-partialV D r (p.1,y)) (Icc 0 W) y := by
    intro y hy
    exact (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,y)) hp.1
      (hrE2.differentiableOn (by norm_num) (p.1,y) (hSlice y hy))).sub
      (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,y)) hp.1
        (hr2.differentiableOn (by norm_num) (p.1,y) (hSlice y hy)))
  have hR (V : ℝ) (hV : V ∈ Icc 0 W) :
      |rE (p.1,V)-r (p.1,V)| ≤ (C0+CV)*ε*|p.1|^(q+2-η) := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hdR
      (fun y hy => by simpa only [Real.norm_eq_abs] using (hfirst (p.1,y) (hSlice y (Ico_subset_Icc_self hy))).1) V hV
    simp only [Real.norm_eq_abs,sub_zero] at H
    have hbnd := (hboundary p.1 hp.1).1
    have htri := abs_add_le (rE (p.1,V)-r (p.1,V)-(rE (p.1,0)-r (p.1,0)))
      (rE (p.1,0)-r (p.1,0))
    rw [sub_add_cancel] at htri
    have hv1 : V ≤ 1 := hV.2.trans hW.2
    have hnon : 0 ≤ CV*ε*|p.1|^(q+2-η) := by positivity
    nlinarith only [H,hbnd,htri,hv1,hnon]
  have hReg := Calc.contDiffOn_partialU hD hr2
  have hRegE := Calc.contDiffOn_partialU hD hrE2
  have hdU : ∀ y ∈ Icc 0 W, HasDerivWithinAt
      (fun y => partialU D rE (p.1,y)-partialU D r (p.1,y))
      (partialU D (partialV D rE) (p.1,y)-partialU D (partialV D r) (p.1,y)) (Icc 0 W) y := by
    intro y hy
    have H := (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,y)) hp.1
      (hRegE.differentiableOn one_ne_zero (p.1,y) (hSlice y hy))).sub
      (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,y)) hp.1
        (hReg.differentiableOn one_ne_zero (p.1,y) (hSlice y hy)))
    rwa [← partialU_partialV_comm hrE2 hD (hSlice y hy) (hcl (hSlice y hy)),
      ← partialU_partialV_comm hr2 hD (hSlice y hy) (hcl (hSlice y hy))] at H
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg (hp.1.2.trans_lt hb)]; linarith only [ha,hp.1.1]
  have hSource (y : ℝ) (hy : y ∈ Icc 0 W) :
      |partialU D (partialV D rE) (p.1,y)-partialU D (partialV D r) (p.1,y)| ≤
        (|Λ| *S*(C0+CV+CΩ)/2)*ε*|p.1|^(q+1-η) := by
    exact exterior_radius_wave_weight hx hx1 hq hε hS (add_nonneg hC0 hCV) hCΩ
      (hsize _ (hSlice y hy)).1 (hR y hy) (hsize _ (hSlice y hy)).2
      (hfirst _ (hSlice y hy)).2 (exterior_radius_difference hs he (hSlice y hy) (hSlice y hy))
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hdU
    (fun y hy => by simpa only [Real.norm_eq_abs] using hSource y (Ico_subset_Icc_self hy)) p.2 hp.2
  simp only [Real.norm_eq_abs,sub_zero] at H
  have hbnd := (hboundary p.1 hp.1).2
  have htri := abs_add_le
    (partialU D rE p-partialU D r p-(partialU D rE (p.1,0)-partialU D r (p.1,0)))
    (partialU D rE (p.1,0)-partialU D r (p.1,0))
  rw [sub_add_cancel] at htri
  have heP : (p.1,p.2) = p := Prod.eta p
  rw [heP] at H
  refine ⟨by simpa only [heP] using hR p.2 hp.2,?_⟩
  nlinarith only [H,hbnd,htri]

end CriticalCollapse.Remainder
