module

public import CriticalCollapse.Proofs.CompRem183.Slice3

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory RiiX2

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr
(arXiv v1 L.1672–1684): the source xi integrating factor equals the positive
explicit kernel exactly, on the full closed source slice, including its
collapsed case. This is the unperturbed factor used by the dvr comparison. -/
theorem xiFactor_exp_integral {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (hint : IntegrableOn I (Icc a (curveU |Λ| q v)))
    (hGF : ∀ t ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f t * f t) (Icc a (curveU |Λ| q v)) t)
    (h₁ : f (curveU |Λ| q v) = 1) {u : ℝ} (hu : u ∈ Icc a (curveU |Λ| q v)) :
    HasDerivWithinAt (fun t => Real.log (sourceG |Λ| q I v t))
      (-|u| ^ (1 - regionAlpha q) * f u) (Icc a (curveU |Λ| q v)) u ∧
    Real.exp (∫ t in curveU |Λ| q v..u, -|t| ^ (1 - regionAlpha q) * f t) =
      sourceG |Λ| q I v u / sourceG |Λ| q I v (curveU |Λ| q v) := by
  let s := curveU |Λ| q v
  let α := regionAlpha q
  have hs : s < 0 := curveU_neg (abs_pos.mpr hΛ.ne) hv
  have has : a ≤ s := hu.1.trans hu.2
  have hd (t : ℝ) (ht : t ∈ Icc a s) :
      HasDerivWithinAt (fun t => Real.log (sourceG |Λ| q I v t))
        (-|t| ^ (1 - α) * f t) (Icc a s) t := by
    have H := (CompRem183.sliceFormulas hΛ hq hq1 hv hint hGF h₁ ht).2
    have hx : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hs).ne
    convert H using 1
    unfold curveGamma
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add hx, Real.rpow_one, abs_of_neg hΛ]
    field_simp [hΛ.ne]
    ring
  refine ⟨hd u hu, ?_⟩
  have hcont : ContinuousOn (fun t => Real.log (sourceG |Λ| q I v t)) (Icc a s) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hf : ContinuousOn f (Icc a s) := fun t ht => (hGF t ht).continuousWithinAt
  have hpow : ContinuousOn (fun t : ℝ => |t| ^ (1 - α)) (Icc a s) :=
    continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hs).ne))
  have hdcont := hpow.neg.mul hf
  have hsub : Icc u s ⊆ Icc a s := Icc_subset_Icc hu.1 le_rfl
  have heq : (∫ t in u..s, -|t| ^ (1 - α) * f t) =
      Real.log (sourceG |Λ| q I v s) - Real.log (sourceG |Λ| q I v u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2 (hcont.mono hsub)
      (fun t ht => (hd t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt (Icc_mem_nhds
        (hu.1.trans_lt ht.1) ht.2)) ((hdcont.mono hsub).intervalIntegrable_of_Icc hu.2)
  have hgu : 0 < sourceG |Λ| q I v u := riiR42b_sourceG_pos (abs_pos.mpr hΛ.ne) hq hv hu.2
  have hgs : 0 < sourceG |Λ| q I v s := riiR42b_sourceG_pos (abs_pos.mpr hΛ.ne) hq hv le_rfl
  rw [intervalIntegral.integral_symm, heq, neg_sub, Real.exp_sub, Real.exp_log hgu, Real.exp_log hgs]

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr
(arXiv v1 L.1680–1684): the normalized source integrating factor expands into
exactly the displayed positive J-kernel, with the source coefficient. -/
theorem xiFactor_kernel_formula {L q v u : ℝ} {I : ℝ → ℝ}
    (_hL : 0 < L) (hv : v < 0) :
    let s := curveU L q v
    let α := regionAlpha q
    (1 / 2) * (sourceG L q I v u / sourceG L q I v s) =
      1 / 2 + (L / 2) * (4 : ℝ) ^ (-2 * q - 1 / 2) *
        ∫ t in u..s, (|t| ^ (q + 1) / |v| ^ q) *
          Real.exp ((|t| ^ (2 - α) - |s| ^ (2 - α)) / (2 - α) + errorPrimitive I s t) := by
  intro s α
  let K : ℝ := (4 : ℝ) ^ (2 * q - 1 / 2)
  let Y : ℝ := |v| ^ q
  let T : ℝ := Real.exp (|s| ^ (2 - α) / (2 - α))
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hY : 0 < Y := Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _
  have hT : 0 < T := Real.exp_pos _
  have hKs : sourceG L q I v s = K * Y * T := by
    dsimp [sourceG, s, K, Y, T, α]
    rw [intervalIntegral.integral_same, mul_zero, sub_zero]
  have hK4 : (4 : ℝ) ^ (-2 * q - 1 / 2) = (4 * K)⁻¹ := by
    dsimp [K]
    rw [mul_inv_rev, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ)⁻¹ = (4 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    congr 1
    ring
  have hkern : (∫ t in u..s, (|t| ^ (q + 1) / |v| ^ q) *
        Real.exp ((|t| ^ (2 - α) - |s| ^ (2 - α)) / (2 - α) + errorPrimitive I s t)) =
      (Y * T)⁻¹ * ∫ t in u..s, solutionKernel q α I s t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [solutionKernel, Y, T]
    rw [show (|t| ^ (2 - α) - |s| ^ (2 - α)) / (2 - α) + errorPrimitive I s t =
      (|t| ^ (2 - α) / (2 - α) + errorPrimitive I s t) - |s| ^ (2 - α) / (2 - α) by ring,
      Real.exp_sub]
    field_simp
  rw [hKs, hK4, hkern]
  have hGu : sourceG L q I v u = K * Y * T + L / 4 * ∫ t in u..s, solutionKernel q α I s t := by
    dsimp [sourceG, K, Y, T, s, α]
    rw [intervalIntegral.integral_symm u (curveU L q v)]
    ring
  rw [hGu]
  field_simp [hK.ne', hY.ne', hT.ne']

end CriticalCollapse.RiiOwnerA
