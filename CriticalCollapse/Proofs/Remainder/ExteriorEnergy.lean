module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set MeasureTheory

/-- EXT-BOOT (EXTE-CLOSE L148,L196–197): the positive-power
kernel integrated toward a negative outgoing endpoint has its exact
primitive, with no inverse-endpoint logarithm. -/
theorem exterior_power_integral {a b ρ : ℝ} (hab : a ≤ b) (hb : b < 0) (hρ : 0 < ρ) :
    (∫ x in a..b, |x|^(ρ-1)) = (|a|^ρ-|b|^ρ)/ρ := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun y : ℝ => -(|y|^ρ)/ρ) (|x|^(ρ-1)) x := by
    intro x hx
    have hx0 : x < 0 := hx.2.trans_lt hb
    have hh := (((hasDerivAt_abs_neg hx0).rpow_const (p := ρ)
      (Or.inl (abs_pos.mpr hx0.ne).ne')).neg).div_const ρ
    convert hh using 1
    field_simp [hρ.ne']
  have hc : ContinuousOn (fun x : ℝ => |x|^(ρ-1)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun x hx =>
      Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le,hx.2.le⟩) (hc.intervalIntegrable_of_Icc hab)
  exact H.trans (by ring)

/-- EXT-BOOT (EXTE-CLOSE L148,L196–197): integrate a uniformly
dominated source with the full power of the initial endpoint. -/
theorem exterior_power_integral_bound {a b ρ C : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ C*|x|^(ρ-1)) :
    |∫ x in a..b, f x| ≤ C/ρ*|a|^ρ := by
  have hc : ContinuousOn (fun x : ℝ => |x|^(ρ-1)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun x hx =>
      Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have H := intervalIntegral.norm_integral_le_of_norm_le (f := f) (μ := volume) hab
    (Filter.Eventually.of_forall (fun x hx => by
      simpa only [Real.norm_eq_abs] using hf x ⟨hx.1.le,hx.2⟩))
    ((hc.const_mul C).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul,exterior_power_integral hab hb hρ,Real.norm_eq_abs] at H
  have hB := Real.rpow_nonneg (abs_nonneg b) ρ
  calc _ ≤ C*((|a|^ρ-|b|^ρ)/ρ) := H
       _ ≤ C*(|a|^ρ/ρ) := mul_le_mul_of_nonneg_left
         (div_le_div_of_nonneg_right (by linarith only [hB]) hρ.le) hC
       _ = _ := by ring

/-- EXT-BOOT energy helper (EXTE-CLOSE L196–197): squaring a
pointwise power estimate keeps exactly twice its exponent. -/
theorem exterior_square_weight {x M ε s y : ℝ} (hx : 0 < x) (_hM : 0 ≤ M) (_hε : 0 ≤ ε)
    (hy : |y| ≤ M*ε*x^s) : y^2 ≤ M^2*ε^2*x^(2*s) := by
  have H := mul_self_le_mul_self (abs_nonneg y) hy
  have he : x^(2*s) = (x^s)^2 := by
    rw [mul_comm (2:ℝ) s,Real.rpow_mul hx.le,Real.rpow_two]
  rw [he]
  nlinarith only [H,sq_abs y]

/-- EXT-BOOT (EXTE-CLOSE L196–197): both printed energies
follow from the pointwise scalar bounds. This includes the double
integral in A1; the coefficient and exponents are uniform in epsilon.
Use s=beta-eta and t=1-alpha-eta for the source weights. -/
theorem extBoot_energies_from_pointwise {a b V s t M1 M2 ε : ℝ}
    {F G : ℝ × ℝ → ℝ} (hab : a ≤ b) (hb : b < 0) (hV : V ∈ Icc 0 1)
    (hs : 0 < s) (ht : 0 < t+1) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hε : 0 ≤ ε)
    (hF : ∀ p ∈ Icc a b ×ˢ Icc 0 V, |F p| ≤ M1*ε*|p.1|^s)
    (hG : ∀ p ∈ Icc a b ×ˢ Icc 0 V, |G p| ≤ M2*ε*|p.1|^t) :
    ((∫ v in (0:ℝ)..V, (F (a,v))^2)+
      ∫ u in a..b, ∫ v in (0:ℝ)..V, (1/|u|)*(F (u,v))^2) ≤
        M1^2*ε^2*(1+1/(2*s))*|a|^(2*s) ∧
    (∫ u in a..b, |u| *(G (u,V))^2) ≤
      (M2^2*ε^2/(2*t+2))*|a|^(2*t+2) := by
  have hU : 0 < |a| := abs_pos.mpr (hab.trans_lt hb).ne
  have hslice (u : ℝ) (hu : u ∈ Icc a b) :
      |∫ v in (0:ℝ)..V, (F (u,v))^2| ≤ M1^2*ε^2*|u|^(2*s) := by
    have hu0 : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := V) (f := fun v => (F (u,v))^2) (C := M1^2*ε^2*|u|^(2*s)) (fun v hv => by
        have hv1 : v ∈ Ioc (0:ℝ) V := by simpa only [uIoc_of_le hV.1] using hv
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (F (u,v)))] using
          exterior_square_weight hu0 hM1 hε (hF (u,v) ⟨hu,hv1.1.le,hv1.2⟩))
    simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1] at H
    exact H.trans (by nlinarith [show 0 ≤ M1^2*ε^2*|u|^(2*s) by positivity,hV.2])
  have hDouble := exterior_power_integral_bound hab hb (by positivity : 0 < 2*s)
    (by positivity : 0 ≤ M1^2*ε^2)
    (f := fun u => ∫ v in (0:ℝ)..V, (1/|u|)*(F (u,v))^2) (by
      intro u hu
      have hxu : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
      rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/|u|)]
      calc _ ≤ (1/|u|)*(M1^2*ε^2*|u|^(2*s)) :=
             mul_le_mul_of_nonneg_left (hslice u hu) (by positivity)
           _ = _ := by rw [Real.rpow_sub hxu,Real.rpow_one]; ring)
  have hGsq (u : ℝ) (hu : u ∈ Icc a b) :
      |(|u| *(G (u,V))^2)| ≤ (M2^2*ε^2)*|u|^((2*t+2)-1) := by
    have hxu : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
    rw [abs_of_nonneg (by positivity : 0 ≤ |u| *(G (u,V))^2)]
    calc _ ≤ |u| *(M2^2*ε^2*|u|^(2*t)) :=
           mul_le_mul_of_nonneg_left (exterior_square_weight hxu hM2 hε (hG (u,V) ⟨hu,hV.1,le_rfl⟩)) (abs_nonneg _)
         _ = _ := by rw [show 2*t+2-1 = 2*t+1 by ring,Real.rpow_add hxu,Real.rpow_one]; ring
  have hGint := exterior_power_integral_bound hab hb (by linarith only [ht] : 0 < 2*t+2)
    (by positivity : 0 ≤ M2^2*ε^2) hGsq
  refine ⟨?_,(le_abs_self _).trans hGint⟩
  have h1 := (le_abs_self _).trans (hslice a ⟨le_rfl,hab⟩)
  have h2 := (le_abs_self _).trans hDouble
  exact (add_le_add h1 h2).trans_eq (by ring)

end CriticalCollapse.Remainder
