module

public import CriticalCollapse.Proofs.RiEps.GammaMixedSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the first-u
coefficient estimate follows from the scalar jets and the intrinsic
radius gain. The coefficient derivative is computed within the domain;
it is not an independent numerical premise. -/
theorem gammaCoefficient_firstU_bound
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hf : ContDiffOn ℝ 2 phi D) {z : ℝ × ℝ} (hz : z ∈ D)
    {B M U V A : ℝ} (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hA : 0 ≤ A)
    (hr0 : 0 ≤ r z) (hrU : r z ≤ U) (hQ : |partialU D r z| ≤ 1)
    (hP : 1/4 ≤ partialV D r z) (hr2 : (r z)^2*A ≤ M)
    (ha : |partialV D phi z| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)))
    (hb : |partialU D (partialV D phi) z| ≤
      B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U)
    (hk : |partialU D (partialV D r) z| ≤ B*r z*A) :
    |partialU D (fun q => r q*(partialV D phi q)^2/partialV D r q) z| ≤
      (12*B^2+16*B^3*M)/(U*V) := by
  let w := U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)
  let P := partialV D r z
  have hP0 : 0 < P := by dsimp [P]; linarith only [hP]
  have hi : P⁻¹ ≤ 4 := by
    have H := (inv_le_inv₀ hP0 (by norm_num : (0:ℝ) < 1/4)).2 hP
    norm_num at H
    exact H
  have hi2 : (P^2)⁻¹ ≤ (4:ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hP0.le) hi 2
  have hw2 : w^2 = 1/(U*V) := halfPowerScale_sq hU hV
  have H := gammaCoefficient_partialU (hD z hz)
    ((hr.differentiableOn (by norm_num)) z hz)
    (differentiableWithinAt_partialV hf hD hz)
    (differentiableWithinAt_partialV hr hD hz) hP0.ne'
  rw [H]
  have h1 : |partialU D r z*(partialV D phi z)^2/P| ≤ 4*B^2/(U*V) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos hP0]
    calc
      _ = |partialU D r z| *|partialV D phi z|^2*P⁻¹ := by ring
      _ ≤ 1*(B*w)^2*4 := by gcongr
      _ = 4*B^2/(U*V) := by rw [mul_pow,hw2]; ring
  have h2 : |2*r z*partialV D phi z*partialU D (partialV D phi) z/P| ≤
      8*B^2/(U*V) := by
    simp only [abs_div,abs_mul,abs_of_nonneg hr0,abs_of_pos hP0,
      show |(2:ℝ)| = 2 by norm_num]
    calc
      _ = 2*r z*|partialV D phi z| *|partialU D (partialV D phi) z| *P⁻¹ := by ring
      _ ≤ 2*U*(B*w)*(B*w/U)*4 := by gcongr
      _ = 8*B^2*w^2 := by field_simp; ring
      _ = 8*B^2/(U*V) := by rw [hw2]; ring
  have h3 : |r z*(partialV D phi z)^2*partialU D (partialV D r) z/P^2| ≤
      16*B^3*M/(U*V) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr0,abs_of_pos hP0]
    calc
      _ = r z*|partialV D phi z|^2*|partialU D (partialV D r) z| *(P^2)⁻¹ := by ring
      _ ≤ r z*(B*w)^2*(B*r z*A)*(4:ℝ)^2 := by gcongr
      _ = 16*B^3*((r z)^2*A)/(U*V) := by rw [mul_pow,hw2]; ring
      _ ≤ 16*B^3*M/(U*V) := by gcongr
  calc
    _ = |partialU D r z*(partialV D phi z)^2/P+
        2*r z*partialV D phi z*partialU D (partialV D phi) z/P-
        r z*(partialV D phi z)^2*partialU D (partialV D r) z/P^2| := by
      congr 1
      dsimp only [P]
      ring
    _ ≤ |partialU D r z*(partialV D phi z)^2/P|+
        |2*r z*partialV D phi z*partialU D (partialV D phi) z/P|+
        |r z*(partialV D phi z)^2*partialU D (partialV D r) z/P^2| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 4*B^2/(U*V)+8*B^2/(U*V)+16*B^3*M/(U*V) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
