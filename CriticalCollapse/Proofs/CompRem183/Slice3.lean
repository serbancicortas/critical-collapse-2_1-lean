module

public import CriticalCollapse.Proofs.CompRem183.Slice2
public import CriticalCollapse.Proofs.RiiX2.Expanded

@[expose] public section

namespace CriticalCollapse.CompRem183

open Set MeasureTheory RiiX2

/-- Graph node P:computation-remark (RII-R42B, RII-MAIN-GAPS §2.2–2.3; arXiv v1 L.1454–1460),
slice form: for an `f` with the ODE `∂_u f = b f` on the closed slice `[a, u_C(v)]` and
`f(u_C(v)) = 1`, and `I` merely integrable on the slice, both displayed identities hold at
every point of the slice. The proof derives `f > 0` and `J = ∫ C + log f` from the ODE. -/
theorem sliceFormulas {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (hint : IntegrableOn I (Icc a (curveU |Λ| q v)))
    (hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f u * f u) (Icc a (curveU |Λ| q v)) u)
    (h₁ : f (curveU |Λ| q v) = 1) {u : ℝ} (hu : u ∈ Icc a (curveU |Λ| q v)) :
    (f u * curveGamma |Λ| (regionAlpha q) u)⁻¹ =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU |Λ| q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q) - errorPrimitive I (curveU |Λ| q v) u) -
      |Λ| / 4 * ∫ t in curveU |Λ| q v..u,
        (|t| ^ (q + 1) / |u| ^ q) *
          Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
            (2 - regionAlpha q) + errorPrimitive I (curveU |Λ| q v) t -
            errorPrimitive I (curveU |Λ| q v) u) ∧
    HasDerivWithinAt (fun t => Real.log (sourceG |Λ| q I v t))
        (Λ / 4 * f u * curveGamma |Λ| (regionAlpha q) u * |u|)
        (Icc a (curveU |Λ| q v)) u := by
  have hL : 0 < |Λ| := abs_pos.mpr (ne_of_lt hΛ)
  have hs := curveU_neg (q := q) hL hv
  have hα : regionAlpha q ≠ 2 := ne_of_lt (regionAlpha_lt_two hq hq1)
  set s := curveU |Λ| q v with hsdef
  set α := regionAlpha q with hαdef
  have has : a ≤ s := hu.1.trans hu.2
  set C : ℝ → ℝ := fun u => |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α) with hCdef
  have hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α) := fun u => rfl
  have hpos := f_pos hs hC hint hGF h₁
  have hK := kernel_continuousOn hs hC hint hGF h₁ has
  have hGeq : sourceG |Λ| q I v = normalizedG |Λ| q α I s :=
    funext (sourceG_eq_normalized hL hq hv)
  have habs : 0 < |u| := abs_pos.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hGn : ∀ w ∈ Icc a s, normalizedG |Λ| q α I s w =
      |Λ| / 4 * explicitFactor q α I s w * (f w)⁻¹ := by
    intro w hw
    unfold normalizedG
    rw [← factorIdentity hs hα hC hint hGF h₁ hw]
    ring
  refine ⟨?_, ?_⟩
  · have hfac : (f u * curveGamma |Λ| α u)⁻¹ = |u| ^ (-q) *
        Real.exp (-(|u| ^ (2 - α) / (2 - α) + errorPrimitive I s u)) *
        normalizedG |Λ| q α I s u := by
      rw [hGn u hu]
      unfold explicitFactor curveGamma
      rw [Real.rpow_add habs, Real.rpow_neg habs.le, Real.rpow_neg habs.le, Real.exp_neg]
      have hq' : |u| ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos habs _)
      have he : Real.exp (|u| ^ (2 - α) / (2 - α) + errorPrimitive I s u) ≠ 0 :=
        Real.exp_ne_zero _
      have hfu : f u ≠ 0 := (hpos u hu).ne'
      field_simp
    rw [hfac, ← hGeq]
    exact riiR42b_expandFactor
  · rw [hGeq]
    have hGpos : 0 < normalizedG |Λ| q α I s u := by
      rw [← hGeq]; exact riiR42b_sourceG_pos hL hq hv hu.2
    have hH : explicitFactor q α I s u ≠ 0 := ne_of_gt
      (mul_pos (Real.rpow_pos_of_pos habs _) (Real.exp_pos _))
    have hfn : f u ≠ 0 := (hpos u hu).ne'
    have hd : HasDerivWithinAt (fun t => Real.log (normalizedG |Λ| q α I s t))
        (-f u * |u| ^ (1 - α)) (Icc a s) u := by
      convert (normalizedG_hasDerivWithinAt' (L := |Λ|) hK hu).log (ne_of_gt hGpos) using 1
      rw [hGn u hu, ← explicitFactor_mul_power (hu.2.trans_lt hs)]
      field_simp
    convert hd using 1
    unfold curveGamma
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one habs.ne', abs_of_neg hΛ]
    field_simp [ne_of_lt hΛ]

end CriticalCollapse.CompRem183
