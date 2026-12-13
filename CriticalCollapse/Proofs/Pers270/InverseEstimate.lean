module

public import CriticalCollapse.Proofs.Pers259.InverseRadius

@[expose] public section
namespace CriticalCollapse.Pers270
open Set DoubleNull YClass
open _root_.CriticalCollapse.Inv

/-- Graph node CTX-PERS, area-radius clause (inverse
formulas in): quantitative Y conversion through
a C3 radius map, using only within-interval derivatives and its C3 cap. -/
theorem inverseRadius_yNorm {α K H ℓ : ℝ} {χ f : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hK : 0 < K) (hH : 0 < H)
    (hKH : K ≤ H) (hℓ : 0 < ℓ)
    (hχ : ContDiffOn ℝ 3 χ (Icc 0 ℓ)) (hχ0 : χ 0 = 0)
    (hχ' : ∀ x ∈ Icc 0 ℓ, K⁻¹ ≤ derivWithin χ (Icc 0 ℓ) x ∧
      derivWithin χ (Icc 0 ℓ) x ≤ K)
    (hχN : ckNorm 3 ℓ χ ≤ H) (hf : MemY α ℓ f) :
    let h := Function.invFunOn χ (Icc 0 ℓ)
    let I := max (H^2) (max (H^4) (H^5+3*H^7))
    MemY α (χ ℓ) (f ∘ h) ∧
      yNorm α (χ ℓ) (f ∘ h) ≤
        max 1 (H^(1-(α-1/2))) * (Centre.y2sCY K⁻¹ K I α+I) * yNorm α ℓ f ∧
      ∀ x ∈ Icc 0 ℓ, (f ∘ h) (χ x) = f x := by
  dsimp only
  let h := Function.invFunOn χ (Icc 0 ℓ)
  let I := max (H^2) (max (H^4) (H^5+3*H^7))
  have hpos : ∀ x ∈ Icc 0 ℓ, 0 < derivWithin χ (Icc 0 ℓ) x :=
    fun x hx => (inv_pos.mpr hK).trans_le (hχ' x hx).1
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) ℓ).Nontrivial from ⟨0,⟨le_rfl,hℓ.le⟩,ℓ,⟨hℓ.le,le_rfl⟩,ne_of_lt hℓ⟩)
    hχ (by norm_num) hpos
  have himg : χ '' Icc (0:ℝ) ℓ = Icc 0 (χ ℓ) := by
    simpa only [hχ0] using hχ.continuousOn.image_Icc_of_monotoneOn hℓ.le hd.strictMonoOn.monotoneOn
  have hd' : IsIncrDiffeoOn 3 χ h (Icc 0 ℓ) (Icc 0 (χ ℓ)) := by
    simpa only [himg] using hd
  have h0 : h 0 = 0 := by
    have hh := hd'.leftInvOn (show (0:ℝ) ∈ Icc 0 ℓ from ⟨le_rfl,hℓ.le⟩)
    rwa [hχ0] at hh
  have hend : h (χ ℓ) = ℓ := hd'.leftInvOn ⟨hℓ.le,le_rfl⟩
  have hR : 0 < χ ℓ := by
    have hh := hd'.strictMonoOn (show (0:ℝ) ∈ Icc 0 ℓ from ⟨le_rfl,hℓ.le⟩) ⟨hℓ.le,le_rfl⟩ hℓ
    rwa [hχ0] at hh
  have hh' : ∀ y ∈ Icc 0 (χ ℓ), K⁻¹ ≤ derivWithin h (Icc 0 (χ ℓ)) y ∧
      derivWithin h (Icc 0 (χ ℓ)) y ≤ K := by
    intro y hy
    rw [hd'.derivWithin_inv_eq (by norm_num) hy]
    have hx := hd'.mapsTo_inv hy
    exact ⟨inv_anti₀ (hpos _ hx) (hχ' _ hx).2,
      by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hK) (hχ' _ hx).1⟩
  have hlower : ∀ x ∈ Icc 0 ℓ, 1/H ≤ derivWithin χ (Icc 0 ℓ) x := by
    intro x hx
    have hi : 1/H ≤ K⁻¹ := by simpa only [one_div] using inv_anti₀ hK hKH
    exact hi.trans (hχ' x hx).1
  have hreach := gtCtInvp_inverseReach_le hℓ hH hχ hχ0 hχN hlower
  have hinv : ckNorm 3 (χ ℓ) h ≤ I := gtCtInvp_inverseCkBound hd' hH hreach.2 hχN hlower
  have hKK : K⁻¹ ≤ K := (hh' 0 ⟨le_rfl,hR.le⟩).1.trans (hh' 0 ⟨le_rfl,hR.le⟩).2
  have hf' : MemY α (h (χ ℓ)) f := by rwa [hend]
  have ht := Centre.gtCtY2_generalC hα (inv_pos.mpr hK) hKK hR hd'.contDiffOn_inv h0 hh' hinv hf'
  rw [hend] at ht
  refine ⟨ht.1,ht.2.trans ?_,fun x hx => by
    change f (h (χ x)) = f x
    rw [hd'.leftInvOn hx]⟩
  have hpow : max 1 ((χ ℓ)^(1-(α-1/2))) ≤ max 1 (H^(1-(α-1/2))) := by
    apply max_le_max le_rfl
    exact Real.rpow_le_rpow hR.le hreach.1 (by linarith only [hα.2])
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hc : 0 ≤ Centre.y2sCY K⁻¹ K I α := by
    unfold Centre.y2sCY
    have hh : 0 ≤ max 1 K^2+(1+3*K)*I := by positivity
    exact hh.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (add_nonneg hc hI)) yNorm_nonneg

end CriticalCollapse.Pers270
