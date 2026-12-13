module

public import CriticalCollapse.Proofs.P66ExtA.StripDevelopmentData

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph nodes P66-APP and
P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(STRIP2-CLOSE §4 G0–G4/REG including L2701/L2715;
P66-BOOTSTRAP §1.3 B1–B7; P66-CLOSE §5.2): project the complete
STRIP2-G and P66-B conclusions only after receiving all their clauses.
At zero all remainder weights vanish for every integer n>=4. One
CH=max(max C CB) 4 controls every incoming bootstrap row. The original
full predecessor packages remain explicit, rather than assuming their
endpoint projections as renamed graph premises. -/
theorem incomingStrip_rows_of_full_predecessors
    (n : ℕ) (hn : 4 ≤ n) {q C CB a b lo Λ : ℝ}
    (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (hC : 1 ≤ C) (hlo : lo < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hStrip2G :
      let D := Icc a b ×ˢ Icc lo 0
      IsDoubleNullSolution 3 Λ D Ω r φ ∧
      ∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        C⁻¹*H ≤ partialV D r p ∧ partialV D r p ≤ C*H ∧
        C⁻¹*(U^q/H) ≤ Gt36.bondiGamma D Ω r p ∧
        Gt36.bondiGamma D Ω r p ≤ C*(U^q/H) ∧
        C⁻¹*U^q ≤ Ω p ∧ Ω p ≤ C*U^q ∧
        |partialU D φ p| ≤ C*U^(-1 : ℝ) ∧
        |partialV D φ p| ≤ C*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log (Ω p)) p| ≤
          C*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] r) p| ≤
          C*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] φ) p| ≤ C*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log (Ω p))) p| ≤
          C*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] r) p| ≤
          C*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] φ) p| ≤
          C*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1)))
    (hP66B : ∀ u ∈ Icc a b,
      let D := Icc a b ×ˢ Icc lo 0
      |partialU D φ (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4) :
    let CH := max (max C CB) 4
    let S := Icc a b ×ˢ Icc lo 0
    1 ≤ CH ∧
    (∀ u ∈ Icc a b,
      |partialU S φ (u,0)| ≤ CH*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV S)^[j] φ) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) ∧
      (CH⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ CH*|u|) ∧
      (CH⁻¹ ≤ -partialU S r (u,0) ∧ -partialU S r (u,0) ≤ CH) ∧
      (CH⁻¹*|u|^((q+1)+1) ≤ partialV S r (u,0) ∧ partialV S r (u,0) ≤ CH*|u|^((q+1)+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 3 → |((partialV S)^[i] r) (u,0)| ≤ CH*|u|^((i:ℝ)*(q+1)+1)) ∧
      (CH⁻¹*|u|^((q+1)-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ CH*|u|^((q+1)-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV S)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1)))) ∧
    (∀ u ∈ Icc a b,
      |partialU S φ (u,0)| ≤ CB*|u|^(-1:ℝ) ∧
      |partialU S r (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |r (u,0)+u/2| ≤ CB*|u|^(q+2)) := by
  let S := Icc a b ×ˢ Icc lo (0:ℝ)
  let CH := max (max C CB) 4
  have hCC : C ≤ CH := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : CB ≤ CH := (le_max_right _ _).trans (le_max_left _ _)
  have h4C : 4 ≤ CH := le_max_right _ _
  have hCH : 0 < CH := by linarith
  have hC0 : 0 < C := by linarith
  have hInv : CH⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hCH hC0).mpr hCC
  have hInv4 : CH⁻¹ ≤ (1:ℝ)/4 := by
    simpa using (inv_le_inv₀ hCH (by norm_num : (0:ℝ)<4)).mpr h4C
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 : 0 < q := by
    rw [hq]
    exact div_pos (by linarith) (by positivity)
  have hd : 0 < q+2 := by linarith
  have he2 : 0 < (n:ℝ)-2-(n:ℝ)/(q+2) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hd).mpr
    nlinarith
  have he1 : 0 < (n:ℝ)-1-(n:ℝ)/(q+2) := by linarith
  have endpoint (u : ℝ) (hu : u ∈ Icc a b) :=
    hStrip2G.2 (u,0) ⟨hu,hlo.le,le_rfl⟩
  have endpoint_simplified (u : ℝ) (hu : u ∈ Icc a b) := by
    have hh := endpoint u hu
    dsimp only at hh
    simp only [abs_zero,Real.zero_rpow (by linarith : 2*(n:ℝ)-1 ≠ 0),
      Real.zero_rpow (by linarith : (n:ℝ)-1 ≠ 0),
      Real.zero_rpow (by linarith : (n:ℝ)-2 ≠ 0),
      Real.zero_rpow (by linarith : (n:ℝ)-3 ≠ 0),
      Real.zero_rpow he1.ne',Real.zero_rpow he2.ne',
      Real.zero_rpow (by linarith : 2*(n:ℝ)-2 ≠ 0),
      Real.zero_rpow (by linarith : 2*(n:ℝ)-3 ≠ 0),
      zero_mul,mul_zero,add_zero] at hh
    exact hh
  refine ⟨by linarith,?_,?_⟩
  · intro u hu
    obtain ⟨hvL,hvU,_hγL,_hγU,hΩL,hΩU,hφU,hφ1,hω1,hr2,hφ2,hω2,hr3,_hφ3⟩ :=
      endpoint_simplified u hu
    obtain ⟨hBφ,_hrA,_huA,hrL,hrU,huL,huU⟩ := hP66B u hu
    have mono {z x : ℝ} (hh : |z| ≤ C*x) (hx : 0 ≤ x) : |z| ≤ CH*x :=
      hh.trans (mul_le_mul_of_nonneg_right hCC hx)
    refine ⟨?_,?_,⟨?_,?_⟩,⟨hInv4.trans huL,huU.trans (by linarith)⟩,
      ⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩
    · simpa only [Real.rpow_neg_one] using
        hBφ.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
    · intro j hj hj2
      have hjc : j=1 ∨ j=2 := by omega
      rcases hjc with rfl | rfl
      · simpa only [Function.iterate_one,Nat.cast_one,one_mul] using mono hφ1 (by positivity)
      · convert mono hφ2 (by positivity) using 1; congr 2; norm_num; ring
    · exact (mul_le_mul_of_nonneg_right hInv4 (abs_nonneg _)).trans (by
        simpa only [div_eq_mul_inv,mul_comm,one_mul] using hrL)
    · exact hrU.trans (by nlinarith [abs_nonneg u])
    · convert (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hvL using 1; congr 2; ring
    · convert hvU.trans (mul_le_mul_of_nonneg_right hCC (by positivity)) using 1; congr 2; ring
    · intro i hi hi3
      have hic : i=2 ∨ i=3 := by omega
      rcases hic with rfl | rfl
      · convert mono hr2 (by positivity) using 1; congr 2; norm_num; ring
      · convert mono hr3 (by positivity) using 1; congr 2; norm_num; ring
    · simpa only [add_sub_cancel_right] using
        (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩL
    · simpa only [add_sub_cancel_right] using
        hΩU.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · intro j hj hj2
      have hjc : j=1 ∨ j=2 := by omega
      rcases hjc with rfl | rfl
      · simpa only [Function.iterate_one,Nat.cast_one,one_mul] using mono hω1 (by positivity)
      · convert mono hω2 (by positivity) using 1; congr 2; norm_num; ring
  · intro u hu
    have hh := hP66B u hu
    exact ⟨hh.1,hh.2.2.1,hh.2.1⟩

end CriticalCollapse.P66ExtA
