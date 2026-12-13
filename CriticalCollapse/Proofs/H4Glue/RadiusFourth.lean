module

public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784, L1816):
differentiate the Raychaudhuri identity twice using only C4 radius,
C3 scalar and C3 log lapse. This is the full seven-product identity
underlying the printed weighted estimate, with frozen within derivatives.
The unproved dV2-radius predecessor's equation is kept explicit. -/
theorem h4R4II_identity_of_inputs {Q : Rectangle} {r ell φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r Q.domain)
    (hl : ContDiffOn ℝ 3 ell Q.domain)
    (hφ : ContDiffOn ℝ 3 φ Q.domain)
    (hD2Radius : EqOn (v Q 2 r)
      (fun p => v Q 1 ell p*v Q 1 r p-r p*(v Q 1 φ p)^2) Q.domain)
    {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    v Q 4 r p = v Q 3 ell p*v Q 1 r p+
      2*v Q 2 ell p*v Q 2 r p+v Q 1 ell p*v Q 3 r p-
      (v Q 2 r p*(v Q 1 φ p)^2+
        4*v Q 1 r p*v Q 1 φ p*v Q 2 φ p+
        2*r p*(v Q 2 φ p)^2+2*r p*v Q 1 φ p*v Q 3 φ p) := by
  have hrv := v2_frozen Q (v_regular Q 1 2 (hr.of_le (by norm_num)))
  have hlv := v2_frozen Q (v_regular Q 1 2 hl)
  have hφv := v2_frozen Q (v_regular Q 1 2 hφ)
  have hjet := v2_add (v2_mul hlv hrv)
    (v2_scale (-1:ℝ) (v2_mul (v2_frozen Q (hr.of_le (by norm_num))) (v2_mul hφv hφv)))
  have hreg : ContDiffOn ℝ 2
      (fun p => v Q 1 ell p*v Q 1 r p+(-1)*(r p*(v Q 1 φ p*v Q 1 φ p))) Q.domain :=
    ((v_regular Q 1 2 hl).mul (v_regular Q 1 2 (hr.of_le (by norm_num)))).add
      (contDiffOn_const.mul ((hr.of_le (by norm_num)).mul
        ((v_regular Q 1 2 hφ).mul (v_regular Q 1 2 hφ))))
  have he : EqOn (v Q 2 r)
      (fun p => v Q 1 ell p*v Q 1 r p+(-1)*(r p*(v Q 1 φ p*v Q 1 φ p))) Q.domain := by
    intro q hq
    rw [hD2Radius hq]
    ring
  have hh := Calc.iterate_partialV_congr 2 he hp
  have hj := (v2_eq Q hreg hjet).2 hp
  change v Q 4 r p = _ at hh
  rw [hh]
  change v Q 2 (fun q => v Q 1 ell q*v Q 1 r q+(-1)*(r q*(v Q 1 φ q*v Q 1 φ q))) p = _
  rw [hj]
  simp only [v,Function.iterate_succ_apply',Function.iterate_zero, id_eq]
  ring

end CriticalCollapse.H4Glue
