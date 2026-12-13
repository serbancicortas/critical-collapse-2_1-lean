module

public import CriticalCollapse.Proofs.RiEps.GammaSecondU

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, S_uu): all products
in the second-u coefficient expansion have the U^-3 X-squared scale.
W represents square-root X. The radius gains are used before estimating
the inverse outgoing-radius derivatives. -/
theorem gammaCoefficient_secondU_algebra
    {B U W r P q qu a b d k ku A : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W)
    (hr0 : 0 ≤ r) (hrU : r ≤ U) (hP : 1/4 ≤ P)
    (hrA : r*U*A ≤ B) (hAU : A*U^2 ≤ B)
    (hq : |q| ≤ B) (hqu : |qu| ≤ B*U)
    (ha : |a| ≤ B/U*W) (hb : |b| ≤ B/U^2*W) (hd : |d| ≤ B/U^3*W^3)
    (hk : |k| ≤ B*r*A) (hku : |ku| ≤ B*A) :
    |qu*a^2/P+4*q*a*b/P+2*r*(b^2+a*d)/P-
      2*(q*a^2+2*r*a*b)*k/P^2-r*a^2*ku/P^2+2*r*a^2*k^2/P^3| ≤
      (16*B^2+20*B^3+80*B^4+32*B^5+128*B^6)/U^3*W^4 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hi : P⁻¹ ≤ 4 := by
    have H := (inv_le_inv₀ hP0 (by norm_num : (0:ℝ) < 1/4)).2 hP
    norm_num at H
    exact H
  have hi0 : 0 ≤ P⁻¹ := inv_nonneg.mpr hP0.le
  have hi2 : (P^2)⁻¹ ≤ (4:ℝ)^2 := by rw [← inv_pow]; exact pow_le_pow_left₀ hi0 hi 2
  have hi3 : (P^3)⁻¹ ≤ (4:ℝ)^3 := by rw [← inv_pow]; exact pow_le_pow_left₀ hi0 hi 3
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hW24 : W^2 ≤ W^4 := by
    have hh : 1 ≤ W^2 := one_le_pow₀ hW
    nlinarith only [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hh)]
  have hscale : 1/U ≤ 1/U^3 := by
    apply (div_le_div_iff₀ hU (pow_pos hU 3)).2
    have H := mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)
    nlinarith only [mul_nonneg hU.le H]
  have hRA : r*A ≤ B/U := (le_div_iff₀ hU).2 (by nlinarith only [hrA])
  have hA : A ≤ B/U^2 := (le_div_iff₀ (pow_pos hU 2)).2 hAU
  have hk' : |k| ≤ B^2/U := by
    calc
      _ ≤ B*(r*A) := by simpa only [mul_assoc] using hk
      _ ≤ B*(B/U) := mul_le_mul_of_nonneg_left hRA hB
      _ = _ := by ring
  have hku' : |ku| ≤ B^2/U^2 := by
    calc
      _ ≤ B*A := hku
      _ ≤ B*(B/U^2) := mul_le_mul_of_nonneg_left hA hB
      _ = _ := by ring
  calc
    _ ≤ |qu| *|a|^2*P⁻¹+4*|q| *|a| *|b| *P⁻¹+
        2*r*(|b|^2+|a| *|d|)*P⁻¹+
        2*(|q| *|a|^2+2*r*|a| *|b|)*|k| *(P^2)⁻¹+
        r*|a|^2*|ku| *(P^2)⁻¹+2*r*|a|^2*|k|^2*(P^3)⁻¹ := by
      have h1 := abs_add_le (qu*a^2/P) (4*q*a*b/P)
      have h2 := abs_add_le (qu*a^2/P+4*q*a*b/P) (2*r*(b^2+a*d)/P)
      have h3 := abs_sub (qu*a^2/P+4*q*a*b/P+2*r*(b^2+a*d)/P) (2*(q*a^2+2*r*a*b)*k/P^2)
      have h4 := abs_sub (qu*a^2/P+4*q*a*b/P+2*r*(b^2+a*d)/P-2*(q*a^2+2*r*a*b)*k/P^2) (r*a^2*ku/P^2)
      have h5 := abs_add_le (qu*a^2/P+4*q*a*b/P+2*r*(b^2+a*d)/P-2*(q*a^2+2*r*a*b)*k/P^2-r*a^2*ku/P^2) (2*r*a^2*k^2/P^3)
      have ht1 : |b^2+a*d| ≤ |b|^2+|a| *|d| := (abs_add_le _ _).trans (by rw [abs_pow,abs_mul])
      have ht2 : |q*a^2+2*r*a*b| ≤ |q| *|a|^2+2*r*|a| *|b| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul q (a^2),abs_pow]
          simp only [abs_mul,abs_of_nonneg hr0,show |(2:ℝ)| = 2 by norm_num]
          exact le_rfl)
      simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr0,abs_of_pos hP0,
        show |(2:ℝ)| = 2 by norm_num,show |(4:ℝ)| = 4 by norm_num] at h1 h2 h3 h4 h5
      have ht1' := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 2*r*P⁻¹ by positivity)
      have ht2' := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 2*|k| *(P^2)⁻¹ by positivity)
      simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 ⊢
      nlinarith only [h1,h2,h3,h4,h5,ht1',ht2']
    _ ≤ (B*U)*(B/U*W)^2*4+4*B*(B/U*W)*(B/U^2*W)*4+
        2*U*((B/U^2*W)^2+(B/U*W)*(B/U^3*W^3))*4+
        2*(B*(B/U*W)^2+2*U*(B/U*W)*(B/U^2*W))*(B^2/U)*(4:ℝ)^2+
        U*(B/U*W)^2*(B^2/U^2)*(4:ℝ)^2+2*U*(B/U*W)^2*(B^2/U)^2*(4:ℝ)^3 := by gcongr
    _ = (4*B^3*W^2)*(1/U)+
        (16*B^3+8*B^2+32*B^5+80*B^4+128*B^6)/U^3*W^2+8*B^2/U^3*W^4 := by field_simp; ring
    _ ≤ (4*B^3*W^4)*(1/U^3)+
        (16*B^3+8*B^2+32*B^5+80*B^4+128*B^6)/U^3*W^4+8*B^2/U^3*W^4 := by gcongr
    _ = _ := by ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U11 source): the
actual coefficient S_uu has the required weight using only C3 fields,
U2/U4 radius/scalar jets and the two reviewed scale absorptions.
C(B) precedes domains, fields, points and scales. -/
theorem gammaCoefficient_secondU_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 r D → ContDiffOn ℝ 3 phi D →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) → ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {U X A : ℝ}, 0 < U → U ≤ 1 → 1 ≤ X →
      0 ≤ r p → r p ≤ U → r p*U*A ≤ B → A*U^2 ≤ B →
      |partialU D r p| ≤ B → |partialU D (partialU D r) p| ≤ B*U →
      |partialV D phi p| ≤ B/U*X^(1/2 : ℝ) →
      |partialU D (partialV D phi) p| ≤ B/U^2*X^(1/2 : ℝ) →
      |partialU D (partialU D (partialV D phi)) p| ≤ B/U^3*X^(3/2 : ℝ) →
      |partialU D (partialV D r) p| ≤ B*r p*A →
      |partialU D (partialU D (partialV D r)) p| ≤ B*A →
      |partialU D (partialU D (fun q => r q*(partialV D phi q)^2/partialV D r q)) p| ≤
        C/U^3*X^2 := by
  let K := 16*B^2+20*B^3+80*B^4+32*B^5+128*B^6
  let C := 1+K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D r phi hD hr hf hP p hp U X A hU hU1 hX hr0 hrU hrA hAU hq hqu ha hb hd hk hku
  have hW : 1 ≤ X^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hW3 : (X^(1/2 : ℝ))^3 = X^(3/2 : ℝ) := by rw [← Real.rpow_mul_natCast hX0]; norm_num
  have hW4 : (X^(1/2 : ℝ))^4 = X^2 := by rw [← Real.rpow_mul_natCast hX0]; norm_num
  rw [gammaCoefficient_secondU hD hr hf (fun q hq => ne_of_gt (by linarith only [hP q hq])) hp]
  have H := gammaCoefficient_secondU_algebra hB hU hU1 hW hr0 hrU (hP p hp) hrA hAU hq hqu ha hb
    (by simpa only [hW3] using hd) hk hku
  calc
    _ ≤ K/U^3*X^2 := by simpa only [hW4,K] using H
    _ ≤ C/U^3*X^2 := by gcongr; dsimp only [C]; linarith only []

end CriticalCollapse.RiEps
