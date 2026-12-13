module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.GarfThirdScaled
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CurveAsymptotics

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set Filter Topology Asymptotics

/-- Both literal Theta comparisons and the absolute borderline blow-up
in graph node P:main-proposition-region-ii#dV3-lapse-cancellation (L.1805).
The third jet is taken at fixed u before evaluating u=u_C(V), for either sign. -/
theorem lapseThird_garf_asymptotics (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    let B : ℝ → ℝ := fun V => 2*c*iteratedDerivWithin 3
      (GarfEight.chartPhi c n (uCurve c Λ (-|V|^(2*n)))) (Iio 0) V
    IsTheta (𝓝[<] 0) B
      (fun V => |V|^(n-3)*|uCurve c Λ (-|V|^(2*n))|^(-1/2:ℝ)) ∧
    IsTheta (𝓝[<] 0)
      (fun V => |V|^(n-3)*|uCurve c Λ (-|V|^(2*n))|^(-1/2:ℝ))
      (fun V => |V|^((n:ℝ)-3-2*(n:ℝ)^2/(6*n-1))) ∧
    (n=4 → Tendsto (fun V => |B V|) (𝓝[<] 0) atTop) := by
  intro B
  let W := fun V : ℝ => |V|^(n-3)*|uCurve c Λ (-|V|^(2*n))|^(-1/2:ℝ)
  let E := fun V : ℝ => |V|^((n:ℝ)-3-2*(n:ℝ)^2/(6*n-1))
  let L := 4*c^2*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcpos : 0 < c^2 := by rw [hc]; exact div_pos (by linarith) (by positivity)
  have hL : 0 < L := by dsimp [L]; exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith)
  have hweight (V : ℝ) : |V|^(n-3)=|V|^((n:ℝ)-3) := by
    rw [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n)]
    norm_num
  let t := fun V : ℝ => |V|^n/Real.sqrt |uCurve c Λ (-|V|^(2*n))|
  let R := fun z : ℝ => 4*c^2*(n:ℝ)*
    (((n:ℝ)-1)*((n:ℝ)-2)+(-(n:ℝ)^2-3*n+4)*z+2*z^2)/(1+z)^3
  have hR : ContinuousAt R 0 := by
    dsimp [R]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have hsmall : Tendsto t (𝓝[<] 0) (𝓝 0) := matching_curve_small_argument n hn Λ hΛ c hc
  have hratio : Tendsto (fun V => B V/W V) (𝓝[<] 0) (𝓝 L) := by
    have HH := hR.tendsto.comp hsmall
    have hR0 : R 0=L := by dsimp [R,L]; norm_num; ring
    have H : Tendsto (fun V => R (t V)) (𝓝[<] 0) (𝓝 L) := by
      simpa only [Function.comp_def,hR0] using HH
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with V hV
    have hu : uCurve c Λ (-|V|^(2*n)) < 0 := SmallB151.uCurve_neg hΛ.ne
      (neg_neg_of_pos (pow_pos (abs_pos.mpr hV.ne) _)).ne
    have hy : 0 < |V| := abs_pos.mpr hV.ne
    have hm : 0 < |uCurve c Λ (-|V|^(2*n))| := abs_pos.mpr hu.ne
    have hW : W V ≠ 0 := by dsimp [W]; positivity
    have Hscaled := garfThird_scaled n c hu hV
    change B V=(|V|^((n:ℝ)-3)*|uCurve c Λ (-|V|^(2*n))|^(-1/2:ℝ))*R (t V) at Hscaled
    rw [← hweight V] at Hscaled
    symm
    change B V/W V=R (t V)
    rw [Hscaled]
    exact mul_div_cancel_left₀ _ hW
  have H1 : IsTheta (𝓝[<] 0) B W := (isTheta_of_div_tendsto_nhds_ne_zero hratio hL.ne').symm
  obtain ⟨d,hd,Hd⟩ := matching_curve_weights n hn Λ hΛ c hc
  have hratio2 : Tendsto (fun V => W V/E V) (𝓝[<] 0) (𝓝 d) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with V hV
    have hE : E V ≠ 0 := Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _ |>.ne'
    change d=W V/E V
    dsimp only [W,E]
    rw [hweight V,(Hd V hV).1]
    exact (mul_div_cancel_right₀ d hE).symm
  have H2 : IsTheta (𝓝[<] 0) W E := (isTheta_of_div_tendsto_nhds_ne_zero hratio2 hd.ne').symm
  refine ⟨H1,H2,?_⟩
  intro hn4
  have hp : Tendsto E (𝓝[<] 0) atTop := by
    have H := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-9/23:ℝ)<0)
    have hAbs : Tendsto (abs : ℝ → ℝ) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_abs_nhdsNE_zero.mono_left (nhdsWithin_mono 0 (fun V hV => hV.ne))
    convert H.comp hAbs using 1
    funext V
    dsimp [E]
    rw [hn4]
    norm_num
  have H := (H1.trans H2).tendsto_norm_atTop_iff.mpr (by
    simpa only [E,Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hp)
  simpa only [Function.comp_def,Real.norm_eq_abs] using H

end CriticalCollapse.B0ChainARecovery.Prio3
