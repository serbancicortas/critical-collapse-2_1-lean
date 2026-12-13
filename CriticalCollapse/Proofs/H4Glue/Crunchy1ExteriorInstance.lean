module

public import CriticalCollapse.Proofs.H4Glue.ExteriorOneSided
public import CriticalCollapse.Proofs.H4Glue.SourceRectangle
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51 B0 B0 Elem

/-- Graph node H4-EXT, analytic source-instance conversion (H4-CHECK
L227–246): retain all seventeen exterior estimate clauses while absorbing
the relative radius coefficient. The solution is only C3 on input. -/
theorem h4Ext_source_instance
    {n : ℕ} (hn : 4 ≤ n) {Λ uin b w κ CE C : ℝ}
    (huin : uin < 0) (hb : 0 < b)
    (hw : w = (2*(n:ℝ)-1)/(2*(n:ℝ))+1)
    (hκ : 0 < κ) (hCE : 0 < CE) (hC : 2 ≤ C)
    (hEC : CE ≤ C) (hκC : CE*(κ/2) ≤ C)
    (hsmall : C*|uin|^w ≤ 1/4)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (B0.b0P n uin b) Ω r φ)
    (h51 : ∀ p ∈ regionExt uin b,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uin b) φ p| ∧
        |partialU (regionExt uin b) φ p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uin b))^[j] φ) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uin b))^[j - 1]
            (partialU (regionExt uin b) (partialV (regionExt uin b) φ))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uin b) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uin b) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          CE * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uin b))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uin b) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uin b))^[i - 1]
            (partialU (regionExt uin b) (partialV (regionExt uin b) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uin b) Ω p| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uin b))^[j] (fun q => Real.log (Ω q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uin b))^[j - 1]
            (partialU (regionExt uin b)
              (partialV (regionExt uin b) (fun q => Real.log (Ω q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) :
    let Q := h4ExteriorRectangle uin b huin hb
    let K := 1+(100*C^12)/(4*w-1/2+1)+8*(max (2*C^8) ((100*C^12)/(4*w-1/2+1)))^3;
      0 < K ∧
      ContinuousOn (fun p : ℝ × ℝ => ∫ t in p.1..0, v Q 3
        (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,p.2)) Q.domain ∧
      ∀ u ∈ Ico uin 0,
        ContDiffOn ℝ 4 (fun V => φ (u,V)) (Icc 0 b) ∧
        ContinuousOn (iteratedDerivWithin 4 (fun V => φ (u,V)) (Icc 0 b)) (Icc 0 b) ∧
        ∀ V ∈ Icc 0 b,
          (iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V =
              ∫ t in u..0, v Q 3
                (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V)) ∧
          |iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V| ≤
              K*|u|^(4*w+1/2) ∧
          |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc 0 b) V| ≤ K*|u|^(4*w) ∧
          HasDerivWithinAt
            (iteratedDerivWithin 2
              (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b))
            (∫ t in u..0, v Q 3
              (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V))
            (Icc 0 b) V := by
  let Q := h4ExteriorRectangle uin b huin hb
  have hDE : Q.domain = B0.regionExt uin b := by
    ext p
    simp only [Q,Rectangle.domain,h4ExteriorRectangle,B0.regionExt,mem_prod,mem_Ico,mem_Icc,mem_ofPred_eq]
    tauto
  have hEP : Q.domain ⊆ B0.b0P n uin b := by
    intro p hp
    have h := (show p.1 ∈ Ico uin 0 ∧ p.2 ∈ Icc 0 b from hp)
    exact ⟨h.1.1,h.1.2,(B0.b0Vchart_neg h.1.2).le.trans h.2.1,h.2.2⟩
  apply h4Ext_full_from_background_of_inputs (Λ := Λ)
    (Ω := Ω) (Ωminus := Ω) (rminus := r) (φminus := φ)
    (κ := κ) hn hw huin hb rfl rfl hC hsmall
  refine ⟨Model2.isDoubleNullSolution_mono hsol hEP Q.unique,
    (fun _ _ => rfl),(fun _ _ => rfl),(fun _ _ => rfl),?_⟩
  intro p hp
  have h := h51 p (hDE ▸ hp)
  rw [← hDE] at h
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_two hC
  have hc2 := Elem.b0c_sq_eq n hn
  have hα : Elem.b0alpha n = (w-1)*w := by
    change Elem.b0c n^2*(Elem.b0c n^2+1) = (w-1)*w
    rw [hc2]
    rw [hw]
    ring
  have hexp : Elem.b0c n^2+2 = w+1 := by rw [hc2,hw]; ring
  have hw' : Elem.b0c n^2+1 = w := by rw [hc2,hw]
  have he0 : Elem.b0c n^2 = w-1 := by rw [hc2,hw]; ring
  have he1 : Elem.b0c n^2-1 = w-2 := by rw [hc2,hw]; ring
  have he2 : w-1+2 = w+1 := by ring
  have he3 : w-1-1 = w-2 := by ring
  simp only [he0,hα,he2,he3,sub_add_cancel] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := h
  have hi : C⁻¹ ≤ CE⁻¹ := (inv_le_inv₀ hCpos hCE).mpr hEC
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans h1
  · exact h2.trans (by gcongr)
  · exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans h3
  · exact h4.trans (by gcongr)
  · intro j hj hj3
    exact (h5 j hj hj3).trans (mul_le_mul_of_nonneg_right hEC (by positivity))
  · intro j hj hj3
    exact (h6 j hj hj3).trans (by gcongr)
  · simpa only [neg_div,sub_neg_eq_add] using h7.trans (by gcongr : CE*|p.1|^(w+1) ≤ C*|p.1|^(w+1))
  · exact h8.trans (by gcongr)
  · have hk : |κ/2| = κ/2 := abs_of_pos (half_pos hκ)
    rw [abs_mul,hk,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at h9
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκC (by positivity : 0 ≤ |p.1|^(w+1)))
      (by positivity : 0 ≤ |p.1|^(2-(w-1)*w))
    exact h9.trans (by nlinarith only [hprod])
  · intro i hi4
    exact (h10 i hi4).trans (by gcongr)
  · exact h11.trans hEC
  · intro i hi1 hi4
    exact (h12 i hi1 hi4).trans (by gcongr)
  · exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans h13
  · exact h14.trans (by gcongr)
  · exact h15.trans (by gcongr)
  · intro j hj hj3
    exact (h16 j hj hj3).trans (by gcongr)
  · intro j hj hj3
    exact (h17 j hj hj3).trans (by gcongr)

end CriticalCollapse.H4Glue
