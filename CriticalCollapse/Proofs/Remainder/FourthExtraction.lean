module

public import CriticalCollapse.Proofs.Remainder.TransportCalculus

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285

/-- R1F-TRANS4 (REGION-I-FOURTH L290): the full third product
formula localized away from the centre, with original-domain jets. -/
theorem leib3_open {D O : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (hO : IsOpen O)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D ∩ O)) (hg : ContDiffOn ℝ 3 g (D ∩ O))
    {p : ℝ × ℝ} (hp : p ∈ D ∩ O) :
    ((partialV D)^[3] (fun q => f q*g q)) p =
      ((partialV D)^[3] f) p*g p+3*((partialV D)^[2] f) p*((partialV D)^[1] g) p+
      3*((partialV D)^[1] f) p*((partialV D)^[2] g) p+f p*((partialV D)^[3] g) p := by
  have H := Trans.h4c_leib3 (hD.inter hO) le_rfl hf hg hp
  change ((partialV (D ∩ O))^[3] (fun q => f q*g q)) p =
      ((partialV (D ∩ O))^[3] f) p*g p+3*(((partialV (D ∩ O))^[2] f) p*((partialV (D ∩ O))^[1] g) p)+
      3*(((partialV (D ∩ O))^[1] f) p*((partialV (D ∩ O))^[2] g) p)+f p*((partialV (D ∩ O))^[3] g) p at H
  rw [Ria279.iteratedV_inter_open6 hO _ 3 hp,
    Ria279.iteratedV_inter_open6 hO f 3 hp,
    Ria279.iteratedV_inter_open6 hO f 2 hp,
    Ria279.iteratedV_inter_open6 hO f 1 hp,
    Ria279.iteratedV_inter_open6 hO g 3 hp,
    Ria279.iteratedV_inter_open6 hO g 2 hp,
    Ria279.iteratedV_inter_open6 hO g 1 hp] at H
  linarith only [H]

/-- R1F-TRANS4 (REGION-I-FOURTH L290): numerical recovery of
the fourth scalar derivative from Y, retaining all three lower terms. -/
theorem fourth_extraction_scale {U V A B C Y s s1 s2 s3 f1 f2 f3 f4 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : 0 < s)
    (hY : |Y| ≤ C*V^(-(7/2:ℝ))) (hz : |s⁻¹| ≤ A*U^(-(1/2:ℝ)))
    (h1 : |s1| ≤ A*U^(-(1/2:ℝ)))
    (h2 : |s2| ≤ A*(U^(-(1/2:ℝ))*V^(-1:ℝ)))
    (h3 : |s3| ≤ A*(U^(-(1/2:ℝ))*V^(-2:ℝ)))
    (hf1 : |f1| ≤ B*(U^(-(1/2:ℝ))*V^(-(1/2:ℝ))))
    (hf2 : |f2| ≤ B*(U^(-(1/2:ℝ))*V^(-(3/2:ℝ))))
    (hf3 : |f3| ≤ B*(U^(-(1/2:ℝ))*V^(-(5/2:ℝ))))
    (he : Y = s3*f1+3*s2*f2+3*s1*f3+s*f4) :
    |f4| ≤ (C+7*A*B)*A*(U^(-(1/2:ℝ))*V^(-(7/2:ℝ))) := by
  have t1 := scale_product hU hV hVU hA hB h3 hf1
    (A := 0) (B := -(7/2)) (by norm_num) (by norm_num)
  have t2 := scale_product hU hV hVU hA hB h2 hf2
    (A := 0) (B := -(7/2)) (by norm_num) (by norm_num)
  have h1' : |s1| ≤ A*(U^(-(1/2:ℝ))*V^(0:ℝ)) := by simpa using h1
  have t3 := scale_product hU hV hVU hA hB h1' hf3
    (A := 0) (B := -(7/2)) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero,one_mul] at t1 t2 t3
  have hdiff : |Y-(s3*f1+3*s2*f2+3*s1*f3)| ≤ (C+7*A*B)*V^(-(7/2:ℝ)) := by
    have ha := abs_sub Y (s3*f1+3*s2*f2+3*s1*f3)
    have hb := abs_add_le (s3*f1+3*s2*f2) (3*s1*f3)
    have hc := abs_add_le (s3*f1) (3*s2*f2)
    have h32 : |3*s2*f2| = 3*|s2*f2| := by rw [mul_assoc,abs_mul]; norm_num
    have h31 : |3*s1*f3| = 3*|s1*f3| := by rw [mul_assoc,abs_mul]; norm_num
    rw [h31] at hb
    rw [h32] at hc
    nlinarith only [ha,hb,hc,hY,t1,t2,t3]
  have hz' : |s⁻¹| ≤ A*(U^(-(1/2:ℝ))*V^(0:ℝ)) := by simpa using hz
  have hdiff' : |Y-(s3*f1+3*s2*f2+3*s1*f3)| ≤
      (C+7*A*B)*(U^(0:ℝ)*V^(-(7/2:ℝ))) := by simpa using hdiff
  have H := scale_product hU hV hVU (by positivity : 0 ≤ C+7*A*B) hA hdiff' hz'
    (A := -(1/2)) (B := -(7/2)) (by norm_num) (by norm_num)
  have heq : (Y-(s3*f1+3*s2*f2+3*s1*f3))*s⁻¹ = f4 := by
    rw [he]; field_simp [hs.ne']; ring
  rwa [heq] at H

end CriticalCollapse.Remainder
