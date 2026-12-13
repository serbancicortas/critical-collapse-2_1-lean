module

public import CriticalCollapse.Proofs.Cont180.DnAlgebra2
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.Mixed204

open Set Cont180

/-- The Bondi coordinate fields commute (: `∂_r|_{u_B} = (∂_v r)⁻¹∂_v` and
`∂_{u_B}|_r = (u_B')⁻¹(∂_u − (∂_u r/∂_v r)∂_v)`), as an identity of double-null partials on a
set `T` with unique derivatives: for `f, r` with `C²` mixed-commuting partials, `c` with
`∂_v c = 0`, at a point `q ∈ T` (`A = ∂_v r`, `U = ∂_u r`):
`L(M f) = M(L f)` where `M f = ∂_v f / A`, `L f = (∂_u f − (U/A)∂_v f)/c`. -/
theorem bondiFields_commute {T : Set (ℝ × ℝ)} {f r c : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ T q)
    (hfu : DifferentiableWithinAt ℝ (partialU T f) T q)
    (hfv : DifferentiableWithinAt ℝ (partialV T f) T q)
    (hA : DifferentiableWithinAt ℝ (partialV T r) T q)
    (hU : DifferentiableWithinAt ℝ (partialU T r) T q)
    (hc : DifferentiableWithinAt ℝ c T q)
    (hA0 : partialV T r q ≠ 0) (hc0 : c q ≠ 0) (hcv : partialV T c q = 0)
    (hfc : partialU T (partialV T f) q = partialV T (partialU T f) q)
    (hrc : partialU T (partialV T r) q = partialV T (partialU T r) q) :
    (partialU T (fun p => partialV T f p / partialV T r p) q -
        partialU T r q / partialV T r q *
          partialV T (fun p => partialV T f p / partialV T r p) q) / c q =
      partialV T (fun p => (partialU T f p - partialU T r p / partialV T r p * partialV T f p) /
        c p) q / partialV T r q := by
  have hUA : DifferentiableWithinAt ℝ (fun p => partialU T r p / partialV T r p) T q :=
    dwa_div hU hA hA0
  have hUAf : DifferentiableWithinAt ℝ
      (fun p => partialU T r p / partialV T r p * partialV T f p) T q := hUA.mul hfv
  have hN : DifferentiableWithinAt ℝ
      (fun p => partialU T f p - partialU T r p / partialV T r p * partialV T f p) T q :=
    hfu.sub hUAf
  rw [partialU_div' hu hA0 hfv hA, partialV_div' hu hA0 hfv hA, partialV_div' hu hc0 hN hc, hcv,
    DoubleNull.partialV_sub hu hfu hUAf, DoubleNull.partialV_mul hu hUA hfv,
    partialV_div' hu hA0 hU hA, hfc, hrc]
  field_simp
  ring

end CriticalCollapse.Mixed204
