module

public import CriticalCollapse.Proofs.Cxt273.InverseBound
public import CriticalCollapse.Proofs.YClass.Y2Cube

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set DoubleNull YClass

/-- Graph node C3-UPG#restart-datum, quantitative area-radius
conversion: the actual inverse chart
supplies both H3 and H4 to C3-Y2cube. The resulting bound is affine in
the physical Y3 norm and in the fourth radius-jet cap, with coefficients
using only the source low-order chart and scalar data. -/
theorem inverseRadius_y3Norm_bound {α b d c H T : ℝ} {χ hi f : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hb : 0 < b) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c ∧ c ≤ 1) (h : IsIncrDiffeoOn 4 χ hi (Icc 0 b) (Icc 0 d))
    (h0 : hi 0=0) (hend : hi d=b)
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin χ (Icc 0 b) x ∧
      derivWithin χ (Icc 0 b) x ≤ c⁻¹ ∧
      |iteratedDerivWithin 2 χ (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 χ (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 4 χ (Icc 0 b) x| ≤ T)
    (hf : MemY3 α b f) :
    let H3 := b+c⁻¹+H*c⁻¹^3+H*c⁻¹^4+3*H^2*c⁻¹^5
    let H4 := c⁻¹^5*T+10*H^2*c⁻¹^6+15*H^3*c⁻¹^7
    MemY3 α d (f ∘ hi) ∧
      y3Norm α d (f ∘ hi) ≤ 16*(c^6)⁻¹*(1+H3)^3*y3Norm α b f+
        d^(1-(α-1/2))*H4*ckNorm 1 b f := by
  dsimp only
  have h3 : IsIncrDiffeoOn 3 χ hi (Icc 0 b) (Icc 0 d) :=
    { h with contDiffOn := h.contDiffOn.of_le (by norm_num)
             contDiffOn_inv := h.contDiffOn_inv.of_le (by norm_num) }
  have hH3 := inverse_ckNorm_three_bound hb hc.1 h3
    (fun x hx => ⟨(hcap x hx).1,(hcap x hx).2.2.1,(hcap x hx).2.2.2.1⟩)
  have hH4 := inverse_fourth_supNorm_bound hb hd hc.1 h
    (fun x hx => ⟨(hcap x hx).1,(hcap x hx).2.2.1,(hcap x hx).2.2.2.1,(hcap x hx).2.2.2.2⟩)
  have hslopes : ∀ x ∈ Icc 0 d, c ≤ derivWithin hi (Icc 0 d) x ∧
      derivWithin hi (Icc 0 d) x ≤ c⁻¹ := by
    intro x hx
    have hgx := h.mapsTo_inv hx
    have hp : 0 < derivWithin χ (Icc 0 b) (hi x) := hc.1.trans_le (hcap _ hgx).1
    rw [h.derivWithin_inv_eq (by norm_num) hx]
    refine ⟨?_,(inv_le_inv₀ hp hc.1).mpr (hcap _ hgx).1⟩
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hc.1) hp).mpr (hcap _ hgx).2.1
  have hf' : MemY3 α (hi d) f := by rwa [hend]
  have hh := c3Y2cube_composition hα hf' h.contDiffOn_inv hd.le hd1 h0 hc hslopes hH3 hH4
  simpa only [hend] using hh

end CriticalCollapse.Cxt273
