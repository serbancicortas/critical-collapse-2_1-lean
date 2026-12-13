module

public import CriticalCollapse.Proofs.RrChainC.StripScalarSource
public import CriticalCollapse.Proofs.RrChainC.StripGeometryCoefficient

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.4): Z0's actual radius
errors bound the full four-term error source, retaining the small
cancelled coefficient, both scalar-error partials and both approximate
scalar partials. The potentially large r_V coefficient is not replaced
by a false U^(a+2) bound. -/
theorem strip2B_scalarSourceBound {D : Set (ℝ × ℝ)}
    {r φ φa : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {C a : ℝ}
    (hU : 0 < |p.1|) (hr : |p.1|/4 ≤ r p) (hC : 0 ≤ C)
    (hR : |r p-|p.1|/2| ≤ C*|p.1|^(a+2))
    (hRu : |partialU D r p+1/2| ≤ C*|p.1|^(a+1)) :
    |stripScalarSource D r φ φa p| ≤
      4*C*|p.1|^a*(|partialV D (φ-φa) p|+|partialV D φa p|) +
      (2*|partialV D r p|/|p.1|)*
        (|partialU D (φ-φa) p|+|partialU D φa p|) := by
  have hrp : 0 < r p := lt_of_lt_of_le (by positivity) hr
  let A := partialU D r p/(2*r p)+(2*|p.1|)⁻¹
  let B := partialV D r p/(2*r p)
  have hA : |A| ≤ 4*C*|p.1|^a := strip2B_geometryCoefficient hU hr hC hR hRu
  have hB : |B| ≤ 2*|partialV D r p|/|p.1| := by
    dsimp [B]
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos hrp]
    apply (div_le_div_iff₀ (show (0 : ℝ) < 2*r p by positivity) hU).mpr
    nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg (partialV D r p))]
  let x := partialV D (φ-φa) p
  let y := partialU D (φ-φa) p
  let z := partialV D φa p
  let w := partialU D φa p
  have ht : |stripScalarSource D r φ φa p| ≤
      |A| *|x|+|B| *|y|+|A| *|z|+|B| *|w| := by
    change |(-A*x-B*y)-A*z-B*w| ≤ _
    calc
      _ ≤ |(-A*x-B*y)-A*z|+|B*w| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((-A*x-B*y)-A*z) (-(B*w))
      _ ≤ (|-A*x-B*y|+|A*z|)+|B*w| :=
        add_le_add (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-A*x-B*y) (-(A*z))) (le_refl |B*w|)
      _ ≤ ((|-A*x|+|B*y|)+|A*z|)+|B*w| := by
        exact add_le_add (add_le_add (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-A*x) (-(B*y))) le_rfl) le_rfl
      _ = _ := by simp only [abs_mul,abs_neg]
  calc
    _ ≤ |A| *|x|+|B| *|y|+|A| *|z|+|B| *|w| := ht
    _ ≤ (4*C*|p.1|^a)*|x|+(2*|partialV D r p|/|p.1|)*|y|+
        (4*C*|p.1|^a)*|z|+(2*|partialV D r p|/|p.1|)*|w| := by
      gcongr
    _ = _ := by ring

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.4–2.5): the four
source terms give the three nonnegative rows of the weighted G-square
integrand. The radius-derivative upper bound R remains explicit, so
the strip width term in R is retained in the energy calculation. -/
theorem strip2B_sourceSquareRows {A B U f x y z w H : ℝ}
    (hU : 0 < U) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : |f| ≤ A*(|x|+|z|)+(2*B/U)*(|y|+|w|))
    (hw : |w| ≤ H/U) :
    U*f^2 ≤ 4*U*A^2*(x^2+z^2) + 16*B^2/U*y^2 + 16*B^2*H^2/U^3 := by
  have hmajor : |f| ≤ A*|x|+(2*B/U)*|y|+A*|z|+(2*B/U)*(H/U) := by
    refine hf.trans ?_
    have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*B/U by positivity)
    linarith
  have hnonneg : 0 ≤ A*|x|+(2*B/U)*|y|+A*|z|+(2*B/U)*(H/U) := by positivity
  have hsquare := (sq_le_sq₀ (abs_nonneg f) hnonneg).mpr hmajor
  rw [sq_abs] at hsquare
  have hsum : (A*|x|+(2*B/U)*|y|+A*|z|+(2*B/U)*(H/U))^2 ≤
      4*((A*|x|)^2+((2*B/U)*|y|)^2+(A*|z|)^2+((2*B/U)*(H/U))^2) := by
    nlinarith [sq_nonneg (A*|x|-(2*B/U)*|y|),sq_nonneg (A*|x|-A*|z|),
      sq_nonneg (A*|x|-(2*B/U)*(H/U)),sq_nonneg ((2*B/U)*|y|-A*|z|),
      sq_nonneg ((2*B/U)*|y|-(2*B/U)*(H/U)),
      sq_nonneg (A*|z|-(2*B/U)*(H/U))]
  refine (mul_le_mul_of_nonneg_left (hsquare.trans hsum) hU.le).trans_eq ?_
  simp only [mul_pow,sq_abs]
  field_simp
  ring

end CriticalCollapse.RrChainC
