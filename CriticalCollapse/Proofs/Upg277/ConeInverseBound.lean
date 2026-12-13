module

public import CriticalCollapse.Proofs.Upg277.ConeGaugeBound
public import CriticalCollapse.Proofs.Upg277.InverseHolderBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set DoubleNull Loc4 Loc4b Loc4D3 ReadyD179 YClass ZClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), first inverse gauge cap (603–604,619–622): for the actual cone map H(v)=2r(v/2,v/2),
the inverse fourth Holder bound is explicit and affine in the source
radius fourth-order sup and weighted seminorm. Its other factors are
only the lower chart bounds, image length and exponent. -/
theorem c3Upg_coneGauge_inverse_fourth_holder_le {α b d c H : ℝ}
    {r : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (hα : 1/2 ≤ α ∧ α ≤ 1)
    (hr : ContDiffOn ℝ 4 r (deltaJ 0 b))
    (hz : zTop 4 α (deltaJ 0 b) r < ⊤)
    (h : IsIncrDiffeoOn 4 (fun v => 2*r (v/2,v/2)) g (Icc 0 b) (Icc 0 d))
    (hLow : ∀ x ∈ Icc 0 b,
      c ≤ derivWithin (fun v => 2*r (v/2,v/2)) (Icc 0 b) x ∧
      |iteratedDerivWithin 2 (fun v => 2*r (v/2,v/2)) (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 (fun v => 2*r (v/2,v/2)) (Icc 0 b) x| ≤ H) :
    let T := 2*fieldOrderNorm 4 (deltaJ 0 b) r
    let E := 2*(zTop 4 α (deltaJ 0 b) r).toReal
    holderSemi1 (α-1/2) (Icc 0 d) (iteratedDerivWithin 4 g (Icc 0 d)) ≤
      ENNReal.ofReal (c⁻¹^5*(E*(c⁻¹)^(α-1/2))+
        (15*H*c⁻¹^7*T+10*H^2*c⁻¹^7+105*H^3*c⁻¹^8+105*H^4*c⁻¹^9)*d^(1-(α-1/2))) := by
  dsimp only
  have hcone : ContDiffOn ℝ 4 (fun v => r (v/2,v/2)) (Icc 0 b) :=
    hr.comp (by fun_prop) (fun v hv => Inv216.cone_mem hv)
  have hSup := B03265.third_cone_top_bound hb hr
  have htop : ∀ x ∈ Icc 0 b,
      |iteratedDerivWithin 4 (fun v => 2*r (v/2,v/2)) (Icc 0 b) x| ≤
        2*fieldOrderNorm 4 (deltaJ 0 b) r := by
    intro x hx
    rw [iteratedDerivWithin_const_mul_field,abs_mul]
    norm_num
    have hh := (abs_le_supNorm hcone le_rfl hx).trans hSup
    linarith
  exact inverse_fourth_holder_bound hb hd hc ⟨by linarith only [hα.1],by linarith only [hα.2]⟩ h
    (fun x hx => ⟨(hLow x hx).1,(hLow x hx).2.1,(hLow x hx).2.2,htop x hx⟩)
    (c3Upg_coneGauge_fourth_holder_le hb hα.1 hr hz) (by positivity)

end CriticalCollapse.Upg277
