module

public import CriticalCollapse.Proofs.Upg277.QuantitativeTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), outgoing trace:
the actual translated outgoing trace has a numerical top Holder bound
with coefficient 2^n, independent of its vertex and endpoint. -/
theorem c3Upg_outgoing_holder_le {n : ℕ} {u a b β H : ℝ}
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D)
    (hβ : 0 ≤ β)
    (hS : ∀ x ∈ Icc a b, (u,u+x) ∈ D)
    (hTop : c3xHolderDerivativeSize n β (rhoTDomain D) (pullbackRhoT f) ≤ ENNReal.ofReal H) :
    holderSemi1 β (Icc a b)
      (iteratedDerivWithin n (fun x => f (u,u+x)) (Icc a b)) ≤
        ENNReal.ofReal ((2:ℝ)^n*H) := by
  let γ : ℝ → ℝ × ℝ := fun x => (x/2,u+x/2)
  have hγ : ∀ x, HasDerivAt γ (1/2,1/2) x := by
    intro x
    convert ((hasDerivAt_id x).div_const 2).prodMk
      ((hasDerivAt_const x u).add ((hasDerivAt_id x).div_const 2)) using 1 <;> norm_num [γ]
  have he (x : ℝ) : rhoTInv (γ x)=(u,u+x) := by
    dsimp [rhoTInv,γ]
    ext <;> dsimp <;> ring
  have hm : MapsTo γ (Icc a b) (rhoTDomain D) := by
    intro x hx
    change rhoTInv (γ x) ∈ D
    rw [he]
    exact hS x hx
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, zDist (γ x) (γ y) ≤ |x-y| := by
    intro x _ y _
    dsimp [zDist,γ]
    apply Real.sqrt_le_iff.mpr
    exact ⟨abs_nonneg _,by nlinarith [sq_abs (x-y)]⟩
  have hh := affine_trace_holder_le hab (uniqueDiffOn_rhoTDomain hD)
    (contDiffOn_pullbackRhoT hf) hγ hm (by norm_num) (by norm_num) hβ hlip
    (hTop.trans_lt ENNReal.ofReal_lt_top)
  have hfun : pullbackRhoT f ∘ γ = (fun x => f (u,u+x)) := by
    funext x
    exact congrArg f (he x)
  rw [hfun] at hh
  exact hh.trans (by
    calc _ ≤ ENNReal.ofReal ((2:ℝ)^n)*ENNReal.ofReal H := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n)])

end CriticalCollapse.Upg277
