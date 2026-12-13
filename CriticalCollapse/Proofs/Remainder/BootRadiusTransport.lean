module

public import CriticalCollapse.Proofs.Remainder.RectangleTransport
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.4, b4: the radius-wave source
has one unsuppressed lapse coupling and a small radius coupling.
The two different powers are retained before transport. -/
theorem exterior_boot_radius_source {x q η ε S A X3 σ Λ O R r L d : ℝ}
    (hx : 0 < x) (hε : 0 ≤ ε) (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hX3 : 0 ≤ X3) (hpow : x^(q+1) ≤ σ)
    (hO : |O| ≤ S*x^q) (hR : |R| ≤ A*ε*x^(q+2-η))
    (hr : |r| ≤ S*x) (hL : |L| ≤ (S*X3)*ε*x^(q-η))
    (he : 2*d = Λ*(O*R+r*L)) :
    |d| ≤ (|Λ| *S/2*(σ*A+S*X3))*ε*x^(q+1-η) := by
  have t1a := weighted_mul hx hS (mul_nonneg hA hε) hO hR
  have t1 : |O*R| ≤ S*A*σ*ε*x^(q+1-η) := by
    calc
      _ ≤ S*(A*ε)*x^(q+(q+2-η)) := t1a
      _ = S*A*ε*(x^(q+1)*x^(q+1-η)) := by
        rw [← Real.rpow_add hx]
        congr 1 <;> ring
      _ ≤ S*A*ε*(σ*x^(q+1-η)) := by gcongr
      _ = _ := by ring
  have t2 : |r*L| ≤ S^2*X3*ε*x^(q+1-η) := by
    have hr' : |r| ≤ S*x^(1:ℝ) := by simpa using hr
    convert weighted_mul hx hS (mul_nonneg (mul_nonneg hS hX3) hε) hr' hL using 1 <;>
      congr 1 <;> ring
  have H : |2*d| ≤ |Λ| *(S*A*σ*ε*x^(q+1-η)+S^2*X3*ε*x^(q+1-η)) := by
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t1 t2)) (abs_nonneg Λ)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  nlinarith only [H]

/-- EXT-BOOT, EXTE-CLOSE §§3.3–3.4, d1 and b4: derive the
radius difference by outgoing integration and then transport its
outgoing derivative from the actual terminal cone. Neither a radius
difference estimate nor a C1 conclusion is assumed as an input.
All constants here are analytic size/boundary coefficients. -/
theorem exterior_boot_radius_transport {a b W q η ε S E B CD X3 X4 Λ s : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a) (hW : W ∈ Ioc (0:ℝ) 1)
    (hq : 0 ≤ q+1-η) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hCD : 0 ≤ CD) (hX3 : 0 ≤ X3) (hX4 : 0 ≤ X4)
    (hs : 0 ≤ s) (hsq : s ≤ q+1)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hsmall : |b|^η ≤ E*ε)
    (hsize : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧ |r p| ≤ S*|p.1|)
    (hfirst : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ X3*ε*|p.1|^(-η) ∧
      |partialV (Icc a b ×ˢ Icc 0 W) rE p-partialV (Icc a b ×ˢ Icc 0 W) r p| ≤
        X4*ε*|p.1|^(q+2-η))
    (hzero : ∀ u ∈ Icc a b, |rE (u,0)-r (u,0)| ≤ CD*ε*|u|^(q+2-η))
    (hedge : ∀ V ∈ Icc 0 W,
      |partialV (Icc a b ×ˢ Icc 0 W) rE (b,V)-partialV (Icc a b ×ˢ Icc 0 W) r (b,V)| ≤
        B*|b|^(q+2)) :
    let Q := Icc a b ×ˢ Icc 0 W
    ∀ p ∈ Q,
      |rE p-r p| ≤ (CD+X4)*ε*|p.1|^(q+2-η) ∧
      |partialV Q rE p-partialV Q r p| ≤
        (B*E+|Λ| *S/2*(|a|^s*(CD+X4)+S*X3))*ε*|p.1|^(q+2-η) := by
  intro Q
  have hR : ∀ p ∈ Q, |rE p-r p| ≤ (CD+X4)*ε*|p.1|^(q+2-η) := by
    intro p hp
    have hd : ∀ v ∈ Icc 0 W, HasDerivWithinAt (fun v => rE (p.1,v)-r (p.1,v))
        (partialV Q rE (p.1,v)-partialV Q r (p.1,v)) (Icc 0 W) v := by
      intro v hv
      exact (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hp.1
        (he.2.2.2.1.differentiableOn (by norm_num) (p.1,v) ⟨hp.1,hv⟩)).sub
        (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hp.1
          (h.2.2.2.1.differentiableOn (by norm_num) (p.1,v) ⟨hp.1,hv⟩))
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun v hv => by
        simpa only [Real.norm_eq_abs] using (hfirst (p.1,v) ⟨hp.1,Ico_subset_Icc_self hv⟩).2) p.2 hp.2
    simp only [Real.norm_eq_abs,sub_zero] at H
    have ht := abs_add_le (rE (p.1,p.2)-r (p.1,p.2)-(rE (p.1,0)-r (p.1,0)))
      (rE (p.1,0)-r (p.1,0))
    rw [sub_add_cancel,Prod.eta] at ht
    have hn : 0 ≤ X4*ε*|p.1|^(q+2-η) := by positivity
    nlinarith only [H,ht,hzero p.1 hp.1,hp.2.2.trans hW.2,hn]
  let C := |Λ| *S/2*(|a|^s*(CD+X4)+S*X3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro p hp
  let F := fun u => partialV Q rE (u,p.2)-partialV Q r (u,p.2)
  let dF := fun u => partialU Q (partialV Q rE) (u,p.2)-partialU Q (partialV Q r) (u,p.2)
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt F (dF u) (Icc a b) u := by
    intro u hu
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      ((Calc.contDiffOn_partialV he.2.1 (he.2.2.2.1.of_le (by norm_num) :
        ContDiffOn ℝ 2 rE Q)).differentiableOn one_ne_zero (u,p.2) ⟨hu,hp.2⟩)).sub
      (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
        ((Calc.contDiffOn_partialV h.2.1 (h.2.2.2.1.of_le (by norm_num) :
          ContDiffOn ℝ 2 r Q)).differentiableOn one_ne_zero (u,p.2) ⟨hu,hp.2⟩))
  have hsource : ∀ u ∈ Icc a b, |dF u| ≤ C*ε*|u|^((q+2)-1-η) := by
    intro u hu
    have hz : (u,p.2) ∈ Q := ⟨hu,hp.2⟩
    have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
    obtain ⟨hΩ,hΩE,hr⟩ := hsize (u,p.2) hz
    have hL := exterior_lapse_from_log hx hε hS hX3
      (h.2.2.2.2.2.1 _ hz) (he.2.2.2.2.2.1 _ hz) hΩ hΩE (hfirst _ hz).1
    have hpow : |u|^(q+1) ≤ |a|^s := by
      simpa only [sub_zero,neg_zero,Real.rpow_zero,mul_one] using
        exterior_cone_power hu.1 (hu.2.trans_lt hb) ha hs hsq (η := 0)
    have H := exterior_boot_radius_source hx hε hS (add_nonneg hCD hX4) hX3 hpow
      (show |ΩE (u,p.2)| ≤ S*|u|^q by rw [abs_of_pos (he.2.2.2.2.2.1 _ hz)]; exact hΩE)
      (hR _ hz) hr hL (exterior_radius_difference h he hz hz)
    convert H using 1 <;> congr 1 <;> ring
  have H := exterior_jet_transport hab hb
    (by linarith only [hq] : 0 ≤ (q+2)-1-η) hε hE hB hC hsmall hd hsource
    (hedge p.2 hp.2) p.1 hp.1
  exact ⟨hR p hp,H⟩

end CriticalCollapse.Remainder
