module

public import CriticalCollapse.Proofs.Remainder.RectangleTransport
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- EXT-BOOT, EXTE-CLOSE §3.4, b3: retain the three distinct
bootstrap coefficients in the corrected lapse-wave source. In
particular every unknown is multiplied by the cone power after
rectangle transport; no first-order estimate is presumed proved. -/
theorem exterior_boot_lapse_source {x q α η ε S X1 X2 X3 Λ uE du f df u O d : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hα : α ≤ 2) (hη : 0 ≤ η)
    (hε : ε ∈ Icc 0 1) (hS : 0 ≤ S)
    (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3)
    (huE : |uE| ≤ S*x^(-1:ℝ)) (hu : |u| ≤ S*x^(-1:ℝ))
    (hf : |f| ≤ S*x^(q+1))
    (hdu : |du| ≤ X2*ε*x^(1-α-η)) (hdf : |df| ≤ X1*ε*x^(q+1-η))
    (hO : |O| ≤ (S*X3)*ε*x^(q-η))
    (he : 2*d = -2*(uE*df+(1-ε)*du*f)+2*ε*(2-ε)*u*f+Λ*O) :
    |d| ≤ (S*X1+S*X2+2*S^2+|Λ| *S*X3/2)*ε*x^(q-η) := by
  have hε0 : 0 ≤ ε := hε.1
  have ht : |1-ε| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hε.2])]
    linarith only [hε.1]
  have hc : |ε*(2-ε)| ≤ 2*ε := by
    rw [abs_of_nonneg (by nlinarith only [hε.1,hε.2] : 0 ≤ ε*(2-ε))]
    nlinarith only [sq_nonneg ε]
  have t1 : |uE*df| ≤ S*X1*ε*x^(q-η) := by
    convert weighted_mul hx hS (mul_nonneg hX1 hε.1) huE hdf using 1 <;> congr 1 <;> ring
  have hdu' : |(1-ε)*du| ≤ X2*ε*x^(1-α-η) := by
    rw [abs_mul]
    exact (mul_le_mul ht hdu (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have t2 : |(1-ε)*du*f| ≤ S*X2*ε*x^(q-η) := by
    apply (weighted_mul hx (mul_nonneg hX2 hε.1) hS hdu' hf).trans
    have H := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1
        (show q-η ≤ (1-α-η)+(q+1) by linarith only [hα]))
      (show 0 ≤ X2*ε*S by positivity)
    convert H using 1 <;> ring
  have t3 : |ε*(2-ε)*u*f| ≤ 2*S^2*ε*x^(q-η) := by
    have H : |ε*(2-ε)*(u*f)| ≤ (2*ε)*(S*S*x^((-1:ℝ)+(q+1))) := by
      rw [abs_mul]
      exact mul_le_mul hc (weighted_mul hx hS hS hu hf) (abs_nonneg _) (by positivity)
    have HP := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1
        (show q-η ≤ (-1:ℝ)+(q+1) by linarith only [hη]))
      (show 0 ≤ 2*S^2*ε by positivity)
    calc
      _ = |ε*(2-ε)*(u*f)| := by congr 1; ring
      _ ≤ (2*ε)*(S*S*x^((-1:ℝ)+(q+1))) := H
      _ ≤ _ := by convert HP using 1 <;> ring
  have t4 : |Λ*O| ≤ |Λ| *S*X3*ε*x^(q-η) := by
    rw [abs_mul]
    convert mul_le_mul_of_nonneg_left hO (abs_nonneg Λ) using 1 <;> ring
  have H : |2*d| ≤ 2*(|uE*df|+|(1-ε)*du*f|)+2*|ε*(2-ε)*u*f|+|Λ*O| := by
    rw [he]
    calc
      _ ≤ |-2*(uE*df+(1-ε)*du*f)+2*ε*(2-ε)*u*f|+|Λ*O| := abs_add_le _ _
      _ ≤ |-2*(uE*df+(1-ε)*du*f)|+|2*ε*(2-ε)*u*f|+|Λ*O| := by
        gcongr; exact abs_add_le _ _
      _ ≤ _ := by
        rw [show 2*ε*(2-ε)*u*f = 2*(ε*(2-ε)*u*f) by ring]
        norm_num only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have HH := abs_add_le (uE*df) ((1-ε)*du*f)
        simp only [abs_mul] at HH
        linarith only [HH]
  norm_num only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at H
  simp only [abs_mul] at t1 t2 t3 t4
  nlinarith only [H,t1,t2,t3,t4]

/-- EXT-BOOT, EXTE-CLOSE §3.4, b3: the actual lapse equation
and characteristic boundary data give the triangular lapse estimate.
The coefficient depends only on the source-size constant and Lambda;
all three unknown weighted bounds acquire the same small cone factor.
This is an analytic transport lemma, not a predecessor contract. -/
theorem exterior_boot_lapse_transport {a b W q α η ε S E B B0 X1 X2 X3 Λ s : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a) (hW : W ∈ Ioc (0:ℝ) 1)
    (hq : 0 ≤ q-η) (hα : α ≤ 2) (hη : 0 ≤ η)
    (hε : ε ∈ Icc 0 1) (hS : 0 ≤ S) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3)
    (hs : 0 ≤ s) (hsq : s ≤ q+1)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hsmall : |b|^η ≤ E*ε)
    (hsize : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧
      |partialU (Icc a b ×ˢ Icc 0 W) φ p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialU (Icc a b ×ˢ Icc 0 W) φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialV (Icc a b ×ˢ Icc 0 W) φ p| ≤ S*|p.1|^(q+1))
    (hfirst : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |partialV (Icc a b ×ˢ Icc 0 W) φE p-(1-ε)*partialV (Icc a b ×ˢ Icc 0 W) φ p| ≤
        X1*ε*|p.1|^(q+1-η) ∧
      |partialU (Icc a b ×ˢ Icc 0 W) φE p-(1-ε)*partialU (Icc a b ×ˢ Icc 0 W) φ p| ≤
        X2*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ X3*ε*|p.1|^(-η))
    (hedge : ∀ V ∈ Icc 0 W,
      |(Real.log (ΩE (b,V))-Real.log (Ω (b,V)))-
        (Real.log (ΩE (b,0))-Real.log (Ω (b,0)))| ≤ B*|b|^(q+1))
    (hzero : ∀ u ∈ Icc a b, |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ B0*ε*|u|^(-η)) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |Real.log (ΩE p)-Real.log (Ω p)| ≤
        (B0+(B*E+S*X1+S*X2+2*S^2+|Λ| *S*X3/2)*|a|^s)*ε*|p.1|^(-η) := by
  let Q := Icc a b ×ˢ Icc 0 W
  let ω := fun p => Real.log (Ω p)
  let ωE := fun p => Real.log (ΩE p)
  have hω : ContDiffOn ℝ 2 ω Q :=
    h.2.2.1.log (fun p hp => (h.2.2.2.2.2.1 p hp).ne')
  have hωE : ContDiffOn ℝ 2 ωE Q :=
    he.2.2.1.log (fun p hp => (he.2.2.2.2.2.1 p hp).ne')
  have hdV (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialV Q (fun p => ωE p-ω p) p = partialV Q ωE p-partialV Q ω p :=
    partialV_sub (h.2.1 p hp) (hωE.differentiableOn (by norm_num) p hp)
      (hω.differentiableOn (by norm_num) p hp)
  have hdUV (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialU Q (partialV Q (fun p => ωE p-ω p)) p =
        partialU Q (partialV Q ωE) p-partialU Q (partialV Q ω) p := by
    rw [Calc.partialU_congr (fun z hz => hdV z hz) hp]
    exact partialU_sub (h.2.1 p hp)
      ((Calc.contDiffOn_partialV h.2.1 hωE).differentiableOn one_ne_zero p hp)
      ((Calc.contDiffOn_partialV h.2.1 hω).differentiableOn one_ne_zero p hp)
  let C := S*X1+S*X2+2*S^2+|Λ| *S*X3/2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsource : ∀ p ∈ Q,
      |partialU Q (partialV Q (fun p => ωE p-ω p)) p| ≤ C*ε*|p.1|^((q+1)-1-η) := by
    intro p hp
    have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
    have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg (hp.1.2.trans_lt hb)]; linarith only [ha,hp.1.1]
    obtain ⟨hΩ,hΩE,hu,huE,hv⟩ := hsize p hp
    obtain ⟨hvD,huD,hlog⟩ := hfirst p hp
    have hL := exterior_lapse_from_log hx hε.1 hS hX3
      (h.2.2.2.2.2.1 p hp) (he.2.2.2.2.2.1 p hp) hΩ hΩE hlog
    rw [hdUV p hp]
    simpa only [add_sub_cancel_right] using
      exterior_boot_lapse_source hx hx1 hα hη hε hS hX1 hX2 hX3
        huE hu hv huD hvD hL (exterior_lapse_difference h he hp hp)
  have H := exterior_rectangle_transport hab hb hW
    (by linarith only [hq] : 0 ≤ (q+1)-1-η) hε.1 hE hB hC (hωE.sub hω)
    hsmall hsource hedge hzero
  intro p hp
  have hpow := exterior_cone_power hp.1.1 (hp.1.2.trans_lt hb) ha hs hsq (η := η)
  have hc : 0 ≤ (B*E+C)*ε := mul_nonneg (add_nonneg (mul_nonneg hB hE) hC) hε.1
  apply (H p hp).trans
  have HH := mul_le_mul_of_nonneg_left hpow hc
  exact (add_le_add (le_rfl : B0*ε*|p.1|^(-η) ≤ B0*ε*|p.1|^(-η)) HH).trans_eq (by dsimp [C]; ring)

end CriticalCollapse.Remainder
