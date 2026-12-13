module

public import CriticalCollapse.Proofs.RiEps.GammaRadialCalculus
public import CriticalCollapse.Proofs.RiEps.GammaMixedSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the source coefficient
S=r a²/p and its first two outgoing derivatives have weights V^-1,
V^-2 and V^-3 from the primitive radius and scalar jets. No lapse
bound or positive radius lower bound is used. -/
theorem gammaCoefficient_radial_algebra
    {B U V w r P a b d h j : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hw : 0 ≤ w) (hw2 : w^2 = 1/(U*V))
    (hr : 0 ≤ r) (hrU : r ≤ U) (hP : 1/4 ≤ P)
    (ha : |a| ≤ B*w) (hb : |b| ≤ B*w/V) (hd : |d| ≤ B*w/V^2)
    (hh : |h| ≤ B/V) (hj : |j| ≤ B/V^2) :
    |r*a^2/P| ≤ 4*B^2/V ∧
    |a^2+2*r*a*b/P-r*a^2*h/P^2| ≤ (9*B^2+16*B^3)/V^2 ∧
    |4*a*b+2*r*(b^2+a*d)/P-a^2*h/P-4*r*a*b*h/P^2-
      r*a^2*j/P^2+2*r*a^2*h^2/P^3| ≤ (20*B^2+84*B^3+128*B^4)/V^3 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hi : P⁻¹ ≤ 4 := by
    have H := (inv_le_inv₀ hP0 (by norm_num : (0:ℝ) < 1/4)).2 hP
    norm_num at H
    exact H
  have hi0 : 0 ≤ P⁻¹ := inv_nonneg.mpr hP0.le
  have hi2 : (P^2)⁻¹ ≤ (4:ℝ)^2 := by rw [← inv_pow]; exact pow_le_pow_left₀ hi0 hi 2
  have hi3 : (P^3)⁻¹ ≤ (4:ℝ)^3 := by rw [← inv_pow]; exact pow_le_pow_left₀ hi0 hi 3
  have hwV : w^2 ≤ 1/V^2 := by
    rw [hw2]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hVU hV.le]
  have hUw : U*w^2 = 1/V := by rw [hw2]; field_simp
  have h0 : |r*a^2/P| ≤ 4*B^2/V := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    calc
      _ = r*|a|^2*P⁻¹ := by ring
      _ ≤ U*(B*w)^2*4 := by gcongr
      _ = 4*B^2*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  have h11 : |a^2| ≤ B^2/V^2 := by
    rw [abs_pow]
    calc
      _ ≤ (B*w)^2 := by gcongr
      _ = B^2*w^2 := by ring
      _ ≤ B^2*(1/V^2) := by gcongr
      _ = _ := by ring
  have h12 : |2*r*a*b/P| ≤ 8*B^2/V^2 := by
    simp only [abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos hP0,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ = 2*r*|a| *|b| *P⁻¹ := by ring
      _ ≤ 2*U*(B*w)*(B*w/V)*4 := by gcongr
      _ = 8*B^2/V*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  have h13 : |r*a^2*h/P^2| ≤ 16*B^3/V^2 := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    calc
      _ = r*|a|^2*|h| *(P^2)⁻¹ := by ring
      _ ≤ U*(B*w)^2*(B/V)*(4:ℝ)^2 := by gcongr
      _ = 16*B^3/V*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  have h1 : |a^2+2*r*a*b/P-r*a^2*h/P^2| ≤ (9*B^2+16*B^3)/V^2 := by
    calc
      _ ≤ |a^2|+|2*r*a*b/P|+|r*a^2*h/P^2| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ B^2/V^2+8*B^2/V^2+16*B^3/V^2 := by gcongr
      _ = _ := by ring
  have h21 : |4*a*b| ≤ 4*B^2/V^3 := by
    simp only [abs_mul,show |(4:ℝ)| = 4 by norm_num]
    calc
      _ ≤ 4*(B*w)*(B*w/V) := by gcongr
      _ = 4*B^2/V*w^2 := by ring
      _ ≤ 4*B^2/V*(1/V^2) := by gcongr
      _ = _ := by ring
  have h22 : |2*r*(b^2+a*d)/P| ≤ 16*B^2/V^3 := by
    simp only [abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos hP0,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ = 2*r*|b^2+a*d| *P⁻¹ := by ring
      _ ≤ 2*U*(|b|^2+|a| *|d|)*4 := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow,abs_mul])
      _ ≤ 2*U*((B*w/V)^2+(B*w)*(B*w/V^2))*4 := by gcongr
      _ = 16*B^2/V^2*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  have h23 : |a^2*h/P| ≤ 4*B^3/V^3 := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos hP0]
    calc
      _ = |a|^2*|h| *P⁻¹ := by ring
      _ ≤ (B*w)^2*(B/V)*4 := by gcongr
      _ = 4*B^3/V*w^2 := by ring
      _ ≤ 4*B^3/V*(1/V^2) := by gcongr
      _ = _ := by ring
  have h24 : |4*r*a*b*h/P^2| ≤ 64*B^3/V^3 := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0,show |(4:ℝ)| = 4 by norm_num]
    calc
      _ = 4*r*|a| *|b| *|h| *(P^2)⁻¹ := by ring
      _ ≤ 4*U*(B*w)*(B*w/V)*(B/V)*(4:ℝ)^2 := by gcongr
      _ = 64*B^3/V^2*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  have h25 : |r*a^2*j/P^2| ≤ 16*B^3/V^3 := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    calc
      _ = r*|a|^2*|j| *(P^2)⁻¹ := by ring
      _ ≤ U*(B*w)^2*(B/V^2)*(4:ℝ)^2 := by gcongr
      _ = 16*B^3/V^2*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  have h26 : |2*r*a^2*h^2/P^3| ≤ 128*B^4/V^3 := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ = 2*r*|a|^2*|h|^2*(P^3)⁻¹ := by ring
      _ ≤ 2*U*(B*w)^2*(B/V)^2*(4:ℝ)^3 := by gcongr
      _ = 128*B^4/V^2*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  refine ⟨h0,h1,?_⟩
  calc
    _ ≤ |4*a*b|+|2*r*(b^2+a*d)/P|+|a^2*h/P|+|4*r*a*b*h/P^2|+
        |r*a^2*j/P^2|+|2*r*a^2*h^2/P^3| := by
      have hA := abs_add_le (4*a*b+2*r*(b^2+a*d)/P-a^2*h/P-4*r*a*b*h/P^2-r*a^2*j/P^2) (2*r*a^2*h^2/P^3)
      have hB := abs_sub (4*a*b+2*r*(b^2+a*d)/P-a^2*h/P-4*r*a*b*h/P^2) (r*a^2*j/P^2)
      have hC := abs_sub (4*a*b+2*r*(b^2+a*d)/P-a^2*h/P) (4*r*a*b*h/P^2)
      have hD := abs_sub (4*a*b+2*r*(b^2+a*d)/P) (a^2*h/P)
      have hE := abs_add_le (4*a*b) (2*r*(b^2+a*d)/P)
      linarith only [hA,hB,hC,hD,hE]
    _ ≤ 4*B^2/V^3+16*B^2/V^3+4*B^3/V^3+64*B^3/V^3+16*B^3/V^3+128*B^4/V^3 := by gcongr
    _ = _ := by ring

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the actual within-domain
coefficient S and its two v derivatives satisfy all three uniform
weights. The identities are proved from C3 scalar/radius regularity;
the scale is U^-1/2 V^-1/2, including at the centre r=0. -/
theorem gammaCoefficient_radial_bounds
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hf : ContDiffOn ℝ 3 phi D) (hP : ∀ q ∈ D, 1/4 ≤ partialV D r q)
    {p : ℝ × ℝ} (hp : p ∈ D) {B U V : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hr0 : 0 ≤ r p) (hrU : r p ≤ U)
    (ha : |partialV D phi p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)))
    (hb : |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V)
    (hc : |partialV D (partialV D (partialV D phi)) p| ≤
      B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2)
    (hh : |partialV D (partialV D r) p| ≤ B/V)
    (hj : |partialV D (partialV D (partialV D r)) p| ≤ B/V^2) :
    let S := fun q => r q*(partialV D phi q)^2/partialV D r q
    |S p| ≤ 4*B^2/V ∧
    |partialV D S p| ≤ (9*B^2+16*B^3)/V^2 ∧
    |partialV D (partialV D S) p| ≤ (20*B^2+84*B^3+128*B^4)/V^3 := by
  dsimp only
  have hPn : ∀ q ∈ D, partialV D r q ≠ 0 := fun q hq =>
    ne_of_gt (by linarith only [hP q hq])
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have h1 := gammaCoefficient_partialV (hD p hp)
    ((hr.differentiableOn (by norm_num)) p hp)
    ((hfV.differentiableOn (by norm_num)) p hp)
    ((hrV.differentiableOn (by norm_num)) p hp) (hPn p hp)
  have h2 := gammaCoefficient_secondV hD hr hf hPn hp
  dsimp only at h2
  let a := partialV D phi p
  let b := partialV D (partialV D phi) p
  let d := partialV D (partialV D (partialV D phi)) p
  let P := partialV D r p
  let h := partialV D (partialV D r) p
  let j := partialV D (partialV D (partialV D r)) p
  have hPn' : P ≠ 0 := hPn p hp
  have he1 : partialV D (fun q => r q*(partialV D phi q)^2/partialV D r q) p =
      a^2+2*r p*a*b/P-r p*a^2*h/P^2 := by
    rw [h1]
    dsimp only [a,b,P,h]
    field_simp [hPn p hp]
  have he2 : partialV D (partialV D (fun q => r q*(partialV D phi q)^2/partialV D r q)) p =
      4*a*b+2*r p*(b^2+a*d)/P-a^2*h/P-4*r p*a*b*h/P^2-
        r p*a^2*j/P^2+2*r p*a^2*h^2/P^3 := by
    rw [h2]
    change h*a^2/P+4*P*a*b/P+2*r p*(b^2+a*d)/P-
      2*(P*a^2+2*r p*a*b)*h/P^2-r p*a^2*j/P^2+2*r p*a^2*h^2/P^3 = _
    field_simp [hPn']
    ring
  rw [he1,he2]
  exact gammaCoefficient_radial_algebra hB hU hV hVU (by positivity)
    (halfPowerScale_sq hU hV) hr0 hrU (hP p hp) ha hb hc hh hj

end CriticalCollapse.RiEps
