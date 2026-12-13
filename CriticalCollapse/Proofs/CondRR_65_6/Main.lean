module

public import CriticalCollapse.Proofs.Skel.RR_65_6
public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.BD_NPHI
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.BdFam.KCore
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import CriticalCollapse.Proofs.RrChainD.ReviewedPropagation

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam Elem NCData Gt36 Rrx294

set_option autoImplicit false

private theorem integral_abs_le_width {f : ℝ → ℝ} {a b M : ℝ}
    (hb : b ∈ Icc a 0) (hM : 0 ≤ M) (hf : ∀ t ∈ Icc a 0, |f t| ≤ M) :
    (∫ t in a..b, |f t|) ≤ M * |a| := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => |f t|)
    (a := a) (b := b) (C := M) (by
      intro t ht
      rw [uIoc_of_le hb.1] at ht
      simpa only [Real.norm_eq_abs, abs_abs] using hf t ⟨ht.1.le, ht.2.trans hb.2⟩)
  have hdist : |b - a| ≤ |a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1), abs_of_nonpos (hb.1.trans hb.2)]
    linarith only [hb.2]
  rw [Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left hdist hM))

private theorem lower_chart_width {a κ : ℝ} {χ J : ℝ → ℝ}
    (ha : a ≤ 0) (hχ₀ : χ 0 = 0)
    (hJ : ∀ v ∈ Icc a 0, HasDerivWithinAt χ (J v) (Icc a 0) v ∧ κ ≤ J v) :
    κ * |a| ≤ |χ a| := by
  have hD v (hv : v ∈ Icc a 0) :
      HasDerivWithinAt (fun x => χ x - κ * x) (J v - κ) (Icc a 0) v := by
    exact (hJ v hv).1.sub ((hasDerivWithinAt_id v (Icc a 0)).const_mul κ) |>.congr_deriv
      (by rw [mul_one])
  have hm : MonotoneOn (fun v => χ v - κ * v) (Icc a 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a 0)
      (fun v hv => (hD v hv).continuousWithinAt)
      (fun v hv => (hD v (interior_subset hv)).mono interior_subset)
      (fun v hv => sub_nonneg.mpr (hJ v (interior_subset hv)).2)
  have hends := hm ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  simp only [hχ₀, mul_zero, sub_zero] at hends
  rw [abs_of_nonpos ha]
  linarith only [hends, neg_le_abs (χ a)]

set_option linter.unusedVariables false in
/-- Propagate the four weighted families by the two outgoing interval integrals.
The audited target presents the RIIE1-BD seam estimates and the BD-GBAR and
BD-NPHI strip estimates as local inputs. The predecessor parameters keep
the graph interface. -/
theorem RR_65_6_of_skel (h_BD_GBAR : Skel.BD_GBAR) (h_BD_NPHI : Skel.BD_NPHI)
    (h_RIIE1_BD : Skel.RIIE1_BD) : Skel.RR_65_6 := by
  unfold Skel.RR_65_6
  intro n hn Λ _hΛ η _hη KV hKV κ₁ hκ₁ κ₂ hκ₂ C₄ hC₄ C₆ hC₆ c α
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let E := BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (KV ^ (1 / 2 : ℝ))
  have hM : 1 ≤ KV ^ (1 / 2 : ℝ) := Real.one_le_rpow hKV (by norm_num)
  obtain ⟨hE, hE₁, _⟩ := BdSmall2.bdSmall_supremum
    (show 0 < 1 / (2 * (n : ℝ)) by positivity) hM
  let Q := κ₁ ^ (-(1 : ℝ) / 2)
  let A := C₄ + C₆ * (κ₂ + 1)
  let C := C₄ + 1 + A * Q
  have hQ : 0 ≤ Q := Real.rpow_nonneg hκ₁.le _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCA : A * Q ≤ C := le_add_of_nonneg_left (by positivity)
  have hC₁ : C₄ + 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hA hQ)
  have hC₄C : C₄ ≤ C := by linarith only [hC₁]
  refine ⟨1, zero_lt_one, le_rfl, E, hE, C, ?_, ?_⟩
  · linarith only [hC₄, hC₁]
  intro εP1 _hεP1 εP4 _hεP4 εRR uIn huIn V₀ _hV₀ Ωb rb φb DB Dv Ω r φ _hBg
    ε hε _hεIn I vε Vε γ χ Wε S₁ SB S₂ D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂
    _hS₁ _hSol₁ _hSol₂ _hSB _hS₂ hMaps hJac hWidths
    f f₂ diff dg dn hSeam hDec hSlope hGBAR hNPHI u hu V hV
  have hεE : ε ≤ E := hε.2.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε₀ : 0 < ε := hε.1
  have hε₁ : ε ≤ 1 := hεE.trans hE₁
  have hu₀ : u < 0 := hu.2.trans_lt (uEps_neg hε.1)
  have hu₁ : |u| ≤ 1 := by
    rw [abs_of_neg hu₀]
    linarith only [huIn.1, hu.1]
  have hsmall := (width_sqrt_small hnR hKV hε.1 (abs_nonneg Vε) hWidths.1 hεE).2
  have hχ₀ : χ 0 = 0 := by simp [χ, tildeV]
  have hLower : κ₁ * |Vε| ≤ |Wε| :=
    lower_chart_width (hV.1.trans hV.2) hχ₀
      (fun v hv => ⟨(hJac v hv).1, (hJac v hv).2.1⟩)
  have hRoot : |Vε| ^ (1 / 2 : ℝ) ≤ Q * |Wε| ^ (1 / 2 : ℝ) := by
    simpa only [Real.sqrt_eq_rpow] using RrChainD.rr656_widthSquareRoot hκ₁ hLower
  have hWidthSmall : |Vε| ≤ ε * (Q * |Wε| ^ (1 / 2 : ℝ)) :=
    hsmall.trans (mul_le_mul_of_nonneg_left hRoot hε.1.le)
  have hWidth₂ := hWidths.2.2.2
  have hPow : |u| ^ (-10 : ℝ) ≤ |u| ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu₀.ne) hu₁ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨hb, he, hfirst⟩ := hSeam u hu q
    have hSeam' : |diff q u Vε| ≤
        C₄ * (ε * |u| ^ (-q.weight - η) + ε * |Vε| * |u| ^ (-10 : ℝ)) := by
      change |f₂ q (u, Wε) - q.scale ε * f q (u, Vε)| ≤ _
      rw [hb, he]
      exact hfirst
    obtain ⟨hSlope₂, hSlopeB⟩ := hSlope u hu q
    have hIntegral₂ := integral_abs_le_width (hMaps hV)
      (show 0 ≤ C₆ * |u| ^ (-20 : ℝ) by positivity) hSlope₂
    have hIntegralB := integral_abs_le_width hV
      (show 0 ≤ C₆ * |u| ^ (-20 : ℝ) by positivity) hSlopeB
    have hSeamError : C₄ * (ε * |Vε| * |u| ^ (-10 : ℝ)) ≤
        C₄ * (|Vε| * |u| ^ (-20 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hε₁) hPow
          (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hC₄.le
    have hVariation₂ : C₆ * |u| ^ (-20 : ℝ) * |Wε| ≤
        C₆ * |u| ^ (-20 : ℝ) * (κ₂ * |Vε|) :=
      mul_le_mul_of_nonneg_left hWidth₂ (by positivity)
    have hBound : |diff q u V| ≤ C₄ * (ε * |u| ^ (-q.weight - η)) +
        A * |Vε| * |u| ^ (-20 : ℝ) := by
      have htotal := hDec u hu q V hV
      dsimp only [A]
      linarith only [htotal, hSeam', hIntegral₂, hIntegralB, hSeamError, hVariation₂]
    calc
      _ ≤ _ := hBound
      _ ≤ C₄ * (ε * |u| ^ (-q.weight - η)) +
          (A * Q) * (ε * |Wε| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) := by
        apply add_le_add le_rfl
        calc
          _ ≤ A * (ε * (Q * |Wε| ^ (1 / 2 : ℝ))) * |u| ^ (-20 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthSmall hA) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hC₄C (by positivity))
          (mul_le_mul_of_nonneg_right hCA (by positivity))
  · exact (hGBAR u hu V hV).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hε.1.le) (by positivity))
  · exact (hNPHI u hu V hV).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hε.1.le) (by positivity))

end CriticalCollapse.Cond
