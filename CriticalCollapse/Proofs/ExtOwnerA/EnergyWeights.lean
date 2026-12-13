module

public import CriticalCollapse.Proofs.ExtOwnerA.EnergyPointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A4 (P51-P52-IMPROVE §2.2): pointwise improved
normal jets control both the outgoing squared flux and its favorable
unit-coefficient bulk term, with the cubic V weight. -/
theorem outgoing_bulk_energy_of_pointwise {a b T q C : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hq : 1 ≤ 2*q) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 T))
    (hbound : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |f (u,V)| ≤ C*V*|u|^q) :
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∫ v in 0..V, f (u,v)^2)+(∫ s in u..b, ∫ v in 0..V, |s|⁻¹*f (s,v)^2) ≤
        (2*C^2)*V^3*|u|^(2*q) := by
  intro u hu V hV
  have hsubV : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
  have hflux (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ v in 0..V, f (s,v)^2) ≤ C^2*V^3*|s|^(2*q) := by
    have hh := outgoing_square_integral_bound hV.1 hC (Real.rpow_nonneg (abs_nonneg s) q)
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hs,hsubV hv⟩))
      (fun v hv => hbound s hs v (hsubV hv))
    dsimp only [Function.comp_apply,id_eq] at hh
    convert hh using 1
    rw [← Real.rpow_mul_natCast (abs_nonneg s)]
    congr 2
    ring
  have hinner (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ v in 0..V, |s|⁻¹*f (s,v)^2) ≤ C^2*V^3*|s|^(2*q-1) := by
    have hx : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hb).ne
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hflux s hs) (inv_nonneg.mpr hx.le)).trans_eq
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  have hfluxc := outgoing_integral_continuous hab hT hV hf
  have hinvc : ContinuousOn (fun s : ℝ => |s|⁻¹) (Icc a b) :=
    continuousOn_id.abs.inv₀ (fun s hs => abs_ne_zero.mpr (hs.2.trans_lt hb).ne)
  have hinnerc : ContinuousOn (fun s => ∫ v in 0..V, |s|⁻¹*f (s,v)^2) (Icc a b) := by
    apply (hinvc.mul hfluxc).congr
    intro s hs
    dsimp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul]
  have hbulk := negative_power_integral_bound hu.2 hb hq
    (show 0 ≤ C^2*V^3 by exact mul_nonneg (sq_nonneg C) (pow_nonneg hV.1 3))
    (hinnerc.mono (Icc_subset_Icc hu.1 le_rfl))
    (fun s hs => hinner s ⟨hu.1.trans hs.1,hs.2⟩)
  nlinarith [hflux u hu]

/-- Graph node P5IMP-A3 (P51-P52-IMPROVE §2.3): V-quadratic mixed
renormalized jets control the actual weighted incoming squared flux.
The u power is positive, so the bound is uniform in epsilon. -/
theorem incoming_energy_of_pointwise {a b T q C : ℝ} {g : ℝ × ℝ → ℝ}
    (hb : b < 0) (hq : 1 ≤ 2*q) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hbound : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |g (u,V)| ≤ C*V^2*|u|^(q-1)) :
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∫ s in u..b, |s| *g (s,V)^2) ≤ C^2*V^4*|u|^(2*q) := by
  intro u hu V hV
  have hc : ContinuousOn (fun s => |s| *g (s,V)^2) (Icc u b) :=
    continuousOn_id.abs.mul ((hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => show (s,V) ∈ Icc a b ×ˢ Icc 0 T from ⟨⟨hu.1.trans hs.1,hs.2⟩,hV⟩)).pow 2)
  apply negative_power_integral_bound hu.2 hb hq
    (show 0 ≤ C^2*V^4 by positivity) hc
  intro s hs
  have hs' : s ∈ Icc a b := ⟨hu.1.trans hs.1,hs.2⟩
  have hx : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hb).ne
  have hh := (sq_le_sq₀ (abs_nonneg (g (s,V))) (show 0 ≤ C*V^2*|s|^(q-1) by positivity)).mpr
    (hbound s hs' V hV)
  rw [sq_abs,mul_pow,mul_pow,← Real.rpow_mul_natCast hx.le] at hh
  apply (mul_le_mul_of_nonneg_left hh hx.le).trans_eq
  norm_num only [Nat.cast_ofNat] at *
  rw [show |s| *(C^2*(V^2)^2*|s|^((q-1)*2)) =
    C^2*V^4*(|s|^((q-1)*2)*|s|) by ring,← Real.rpow_add_one hx.ne']
  congr 2
  ring

/-- Graph node P5IMP-A3 (P51-P52-IMPROVE §2.3): the stronger pointwise
flux weight gives precisely I3 under the source unit-domain restrictions. -/
theorem incoming_cubic_weight {x V w δ C E : ℝ} {i : ℕ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : V ∈ Icc 0 1) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hE : E ≤ C*V^4*x^(2*(((i:ℝ)+1)*w+δ))) :
    E ≤ C*V^3*x^(2*((i:ℝ)+1)*w+δ) := by
  have hv : V^4 ≤ V^3 := by
    have hh := mul_le_mul_of_nonneg_right hV.2 (pow_nonneg hV.1 3)
    nlinarith
  have hp := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2*((i:ℝ)+1)*w+δ ≤ 2*(((i:ℝ)+1)*w+δ) by nlinarith)
  exact hE.trans (mul_le_mul (mul_le_mul_of_nonneg_left hv hC) hp
    (Real.rpow_nonneg hx.le _) (mul_nonneg hC (pow_nonneg hV.1 3)))

end CriticalCollapse.ExtOwnerA
