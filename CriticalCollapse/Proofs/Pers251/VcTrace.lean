module

public import CriticalCollapse.Proofs.Pers251.VcInputs

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: the centre-trace hypothesis of CTX-VC

Source: L.788: "`X ∈ 𝒰` on `Δ(u₁,τ)`, with `F ∈ C^{2,β}` (`τ ∈ J`
and CTX-GC(d))". The `Core239.ctxVc` takes the centre trace in the translated form
`MemC2Holder β η (fun t => F (u₁ + t))` (C² on `[0,η]` with `[F″]_β < ∞`). This file produces it
from `top₂(Δ(u₁,u₁+ℓ)) < ∞` in the model gauge through CTX-GC(d) (`Gc229.ctxGc_d_levelTwo_forward`)
and the C² trace of `Ctx202.ctxGc_normalizedClass`, with `η = δ` the centre-normalised cone length.
-/

namespace CriticalCollapse.Pers251

open Set ZClass CtxGs187 Ctx202 CentreExt CextO2 BdBondi
open scoped ENNReal Pointwise

/-- Translation of the interval `[0,δ]` to `[u₁, u₁+δ]`. -/
theorem gtCtPersL_jOpen_vadd_Icc (u₁ δ : ℝ) : u₁ +ᵥ Icc (0:ℝ) δ = Icc u₁ (u₁+δ) := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [vadd_eq_add, mem_Icc]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro ht
    exact ⟨t - u₁, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [vadd_eq_add]⟩

/-- GT-CT-PERS-L#J-open: on a centre triangle `Δ(u₁,u₁+ℓ)` in the
region with `top₂(Δ(u₁,u₁+ℓ)) < ∞` (model gauge), the centre trace `F^cn` of the development in
the local centre-normalised gauge is `C^{2,β}` on `[u₁, u₁+δ]`, in the translated form used by
CTX-VC: `MemC2Holder β δ (fun t => F^cn (u₁ + t))`, `β = α − 1/2`, `δ` the centre-normalised
cone length. -/
theorem gtCtPersL_jOpen_vcTrace {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hfin : modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤) :
    YClass.MemC2Holder (α - 1/2) (cnConeLength r u₁ ℓ)
      (fun t => cnCentreTrace r φ u₁ ℓ (u₁ + t)) := by
  obtain ⟨-, -, hC2, -⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  obtain ⟨-, hH⟩ := Gc229.ctxGc_d_levelTwo_forward hΛ hα hdev hℓ hsub hfin
  have hmap : MapsTo (fun t : ℝ => u₁ + t) (Icc 0 (cnConeLength r u₁ ℓ))
      (Icc u₁ (u₁ + cnConeLength r u₁ ℓ)) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hC2.comp (contDiffOn_const.add contDiffOn_id) hmap, ?_⟩
  have hshift : iteratedDerivWithin 2 (fun t => cnCentreTrace r φ u₁ ℓ (u₁ + t))
      (Icc 0 (cnConeLength r u₁ ℓ)) =
      fun x => iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ)
        (Icc u₁ (u₁ + cnConeLength r u₁ ℓ)) (u₁ + x) := by
    rw [iteratedDerivWithin_comp_const_add, gtCtPersL_jOpen_vadd_Icc]
  refine ⟨(holderSemi1 (α-1/2) (Icc u₁ (u₁ + cnConeLength r u₁ ℓ))
    (iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ)
      (Icc u₁ (u₁ + cnConeLength r u₁ ℓ)))).toReal, ?_⟩
  rintro q ⟨x, hx, y, hy, hxy, rfl⟩
  rw [hshift]
  have hx' : u₁ + x ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ) := hmap hx
  have hy' : u₁ + y ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ) := hmap hy
  have hne : u₁ + x ≠ u₁ + y := fun h => hxy (add_left_cancel h)
  have hle : ENNReal.ofReal
      (|iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ) (Icc u₁ (u₁ + cnConeLength r u₁ ℓ)) (u₁ + x)
        - iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ) (Icc u₁ (u₁ + cnConeLength r u₁ ℓ))
          (u₁ + y)| / |(u₁ + x) - (u₁ + y)| ^ (α - 1/2)) ≤
      holderSemi1 (α-1/2) (Icc u₁ (u₁ + cnConeLength r u₁ ℓ))
        (iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ)
          (Icc u₁ (u₁ + cnConeLength r u₁ ℓ))) := by
    unfold holderSemi1
    exact le_iSup_of_le (u₁ + x) (le_iSup_of_le hx' (le_iSup_of_le (u₁ + y)
      (le_iSup_of_le hy' (le_iSup_of_le hne le_rfl))))
  have h2 : (u₁ + x) - (u₁ + y) = x - y := by ring
  rw [h2] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hH.ne).mp hle

end CriticalCollapse.Pers251
