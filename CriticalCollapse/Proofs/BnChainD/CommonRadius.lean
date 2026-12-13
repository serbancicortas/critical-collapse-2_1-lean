module

public import CriticalCollapse.Proofs.YClass.Basic
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BN-15, piecewise-to-global step: bounds on every derivative on a covering of the radial
interval give the C³ norm bound for every parameter, including zero.
The regional sets may vary with the parameter. -/
theorem bn15_piecewise_bound {ι : Type*} {rIn εFam M : ℝ}
    {family : ℝ → ℝ → ℝ} {pieces : ℝ → ι → Set ℝ}
    (hM : 0 ≤ M)
    (hcover : ∀ lam ∈ Ioc (-εFam) 0, Icc 0 rIn ⊆ ⋃ j, pieces lam j)
    (hbound : ∀ lam ∈ Ioc (-εFam) 0, ∀ j, ∀ x ∈ pieces lam j,
      ∀ i ≤ 3, |iteratedDerivWithin i (family lam) (Icc 0 rIn) x| ≤ M) :
    ∀ lam ∈ Ioc (-εFam) 0, ckNorm 3 rIn (family lam) ≤ M := by
  intro lam hlam
  apply ckNorm_le hM
  intro i hi x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover lam hlam hx)
  exact hbound lam hlam j x hj i hi

/-- Graph node BN-16, common-radius conversion estimate
: the paired O(epsilon) error, radius
shift O(epsilon), and background derivative/value bounds imply the
stated O(epsilon) error at equal radius. The integral may cross any
regional seam; its bound is on the full interval between the radii. -/
theorem bn16_common_radius_bound {ε paired current background shifted integral
    A B L : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hidentity : current-background = paired-(1-ε)*integral-ε*shifted)
    (hpaired : |paired| ≤ A*ε)
    (hintegral : |integral| ≤ B*L*ε) (hshifted : |shifted| ≤ B) :
    |current-background| ≤ (A+B*L+B)*ε := by
  rw [hidentity]
  calc
    |paired-(1-ε)*integral-ε*shifted| ≤
        |paired|+|(1-ε)*integral|+|ε*shifted| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ A*ε+(B*L*ε)+ε*B := by
      gcongr
      · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-ε)]
        exact (mul_le_mul_of_nonneg_left hintegral (by linarith)).trans
          (mul_le_of_le_one_left (by positivity) (by linarith))
      · simpa only [abs_mul, abs_of_nonneg hε] using
          mul_le_mul_of_nonneg_left hshifted hε
    _ = (A+B*L+B)*ε := by ring

/-- Graph node BN-16, the background integral estimate
: a bounded background derivative and
the common-radius displacement bound control the integral even when
its endpoints occur in different regional pieces. -/
theorem bn16_background_integral {f : ℝ → ℝ} {ρ ρ' B L ε : ℝ}
    (hB : 0 ≤ B)
    (hf : ∀ x ∈ uIcc ρ ρ', |f x| ≤ B) (hshift : |ρ'-ρ| ≤ L*ε) :
    |∫ x in ρ..ρ', f x| ≤ B*L*ε := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := ρ) (b := ρ') (C := B) (fun x hx => by simpa using hf x (uIoc_subset_uIcc hx))
  simpa only [Real.norm_eq_abs, mul_assoc] using
    h.trans (mul_le_mul_of_nonneg_left hshift hB)

/-- Graph node BN-16, norm assembly:
the bounds on the three within-interval derivatives imply the exact
closed-interval C² estimate, including both endpoints. -/
theorem bn16_ckNorm_bound {rIn ε C : ℝ} {f g : ℝ → ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : 0 < rIn)
    (hf : ContDiffOn ℝ 2 f (Icc 0 rIn))
    (hg : ContDiffOn ℝ 2 g (Icc 0 rIn))
    (hb : ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i f (Icc 0 rIn) ρ -
        iteratedDerivWithin i g (Icc 0 rIn) ρ| ≤ C*ε) :
    ckNorm 2 rIn (f-g) ≤ C*ε := by
  apply ckNorm_le (mul_nonneg hC hε)
  intro i hi ρ hρ
  rw [iteratedDerivWithin_sub hρ (uniqueDiffOn_Icc hR)
    ((hf.of_le (by exact_mod_cast hi)) ρ hρ)
    ((hg.of_le (by exact_mod_cast hi)) ρ hρ)]
  exact hb i hi ρ hρ

/-- Graph node BN-16, left-limit consequence: a uniform C² error bounded by C epsilon tends to zero
as epsilon tends to zero through the permitted positive range. -/
theorem bn16_tendsto_zero {rIn εFam C : ℝ} {d : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hεFam : 0 < εFam)
    (hb : ∀ ε ∈ Ioo 0 εFam, ckNorm 2 rIn (d ε-g) ≤ C*ε) :
    Tendsto (fun ε => ckNorm 2 rIn (d ε-g)) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 εFam := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hεFam).filter_mono nhdsWithin_le_nhds] with ε hε hε'
    exact ⟨hε,hε'⟩
  apply squeeze_zero' (Eventually.of_forall (fun _ => ckNorm_nonneg))
    (hm.mono (fun ε hε => hb ε hε))
  simpa using (tendsto_const_nhds.mul
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))

end CriticalCollapse.BnChainD
