module

public import CriticalCollapse.Proofs.ExtOwnerD.TraceTransport
public import CriticalCollapse.Proofs.ExtOwnerD.ClosedChain

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P:main-proposition-exterior-region, Prop. 5.1 (L1837–1843),
raw-source to carrier conversion: the complete
seventeen background clauses, the classical equations and the source
collars imply all carrier fields, including top slice differentiability.
No extra normal or mixed derivative is assumed. -/
theorem exteriorBackground_of_source {k n : ℕ} {Λ κ C_H a : ℝ}
    {Sminus : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (ha : a < 0) (hCH : 0 < C_H) (hκ : 0 < κ)
    (hsmall : C_H * |a|^(Elem.b0c n^2+1) ≤ 1/4)
    (hpast : Sminus ⊆ {p | p.2 ≤ 0})
    (hcone : ∀ u ∈ Ico a 0, (u,0) ∈ Sminus)
    (hcollar : ∀ b ∈ Ico a 0, ∃ S > 0, Icc a b ×ˢ Icc (-S) 0 ⊆ Sminus)
    (hs : IsDoubleNullSolution k Λ Sminus Ω2 r φ)
    (hbg : ∀ u ∈ Ico a 0,
          -- `phi on C0-` (L.1839)
          C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
          C_H⁻¹ * |u|⁻¹ ≤ |partialU Sminus φ (u, 0)| ∧
          |partialU Sminus φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j] φ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (Elem.b0c n ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus φ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (Elem.b0c n ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ C_H * |u| ^ (Elem.b0c n ^ 2 + 2) ∧
          |partialU Sminus r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (Elem.b0c n ^ 2 + 1) ∧
          |partialV Sminus r (u, 0) - κ / 2 * |u| ^ (Elem.b0c n ^ 2 + 2)| ≤
            C_H * (|κ / 2 * |u| ^ (Elem.b0c n ^ 2 + 2)| * |u| ^ (2 - Elem.b0alpha n)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ k + 1 →
            |((partialV Sminus)^[i] r) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (Elem.b0c n ^ 2 + 1) + 1)) ∧
          |partialU Sminus r (u, 0)| ≤ C_H ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
            |((partialV Sminus)^[i - 1] (partialU Sminus (partialV Sminus r))) (u, 0)| ≤
              C_H * |u| ^ ((i : ℝ) * (Elem.b0c n ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          C_H⁻¹ * |u| ^ (Elem.b0c n ^ 2) ≤ Ω2 (u, 0) ∧ Ω2 (u, 0) ≤ C_H * |u| ^ (Elem.b0c n ^ 2) ∧
          |partialU Sminus Ω2 (u, 0)| ≤ C_H * |u| ^ (Elem.b0c n ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j] (fun q => Real.log (Ω2 q))) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (Elem.b0c n ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus (fun q => Real.log (Ω2 q))))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (Elem.b0c n ^ 2 + 1) - 1)) ) :
    ∃ B : ExteriorBackground k n Λ κ C_H a,
      B.domain = Sminus ∧ B.lapse = Ω2 ∧ B.radius = r ∧ B.scalar = φ := by
  have hlog : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) Sminus :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hposCone (u : ℝ) (hu : u ∈ Ico a 0) : 0 < r (u,0) := by
    obtain ⟨_,_,_,_,_,_,h5,h6,_⟩ := hbg u hu
    have hule : |u| ≤ |a| := by rw [abs_of_neg hu.2,abs_of_neg ha]; linarith [hu.1]
    have hsmallu : C_H*|u|^(Elem.b0c n^2+1) ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg u) hule (by positivity)) hCH.le).trans hsmall
    have he : Elem.b0c n^2+2 = (Elem.b0c n^2+1)+1 := by ring
    simp only [neg_div,sub_neg_eq_add,he] at h5
    have hlo := (p51e3Rpos_pointwise hu.2 h5 h6 hsmallu).1
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hu.2.ne) (by norm_num)) hlo
  obtain ⟨O,hO,hOm,hφM,hlM,hrM⟩ := SealP52.positive_mixed_neighborhood hs
  have ht {N j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f Sminus)
      (hM : ContDiffOn ℝ (N-1 : ℕ) (partialU Sminus (partialV Sminus f)) (Sminus ∩ O))
      (hN : 2 ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) (u : ℝ) (hu : u ∈ Ico a 0) :
      HasDerivWithinAt (fun s => ((partialV Sminus)^[j] f) (s,0))
        (((partialV Sminus)^[j-1] (partialU Sminus (partialV Sminus f))) (u,0)) (Ico a 0) u := by
    have hub : u < u/2 := by linarith [hu.2]
    have hb : u/2 ∈ Ico a 0 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    obtain ⟨S,hS,hsub⟩ := hcollar (u/2) hb
    obtain ⟨t,ht0,hsubt,hpost⟩ := SealP52.positive_collar (hu.1.trans_lt hub) hS hsub
      hs.2.2.2.1.continuousOn (fun s hs' => hposCone s ⟨hs'.1,hs'.2.trans_lt hb.2⟩)
    have hsubO : Icc a (u/2) ×ˢ Icc (-t) 0 ⊆ Sminus ∩ O :=
      fun p hp => ⟨hsubt hp,(hOm p (hsubt hp)).mpr (hpost p hp)⟩
    exact normalTrace_hasDeriv_of_collar (hu.1.trans_lt hub) hub hu ht0 hO hsubO
      hs.2.1 hf hM hN hj hjN
  have htφ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (u : ℝ) (hu : u ∈ Ico a 0) :=
    ht hs.2.2.2.2.1 hφM hs.1 hj hjk u hu
  have htl (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (u : ℝ) (hu : u ∈ Ico a 0) :=
    ht hlog hlM hs.1 hj hjk u hu
  have htr (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k+1) (u : ℝ) (hu : u ∈ Ico a 0) :=
    ht hs.2.2.2.1 (by simpa only [Nat.add_sub_cancel] using hrM) (by have := hs.1; omega) hj hjk u hu
  have hI : UniqueDiffOn ℝ (Ico a 0) := uniqueDiffOn_Ico a 0
  have eφ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (u : ℝ) (hu : u ∈ Ico a 0) :=
    (htφ j hj hjk u hu).derivWithin (hI u hu)
  have el (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (u : ℝ) (hu : u ∈ Ico a 0) :=
    (htl j hj hjk u hu).derivWithin (hI u hu)
  have er (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k+1) (u : ℝ) (hu : u ∈ Ico a 0) :=
    (htr j hj hjk u hu).derivWithin (hI u hu)
  let B : ExteriorBackground k n Λ κ C_H a := {
    domain := Sminus, lapse := Ω2, radius := r, scalar := φ
    past := hpast, cone := hcone, collar := hcollar, solution := hs
    h1 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact ⟨h1,h2⟩
    h2 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact ⟨h3,h4⟩
    h3 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact h5
    h4 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      intro j hj hjk
      change |derivWithin _ _ _| ≤ _
      rw [eφ j hj hjk u hu]
      exact h6 j hj hjk
    h5 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      simpa only [neg_div,sub_neg_eq_add] using h7
    h6 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact h8
    h7 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      simpa only [abs_of_nonneg (show 0 ≤ κ/2*|u|^(Elem.b0c n^2+2) by positivity),mul_assoc] using h9
    h8 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact h10
    h9 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      intro j hjk
      by_cases hj : j = 0
      · subst j
        rw [mixedV_eq_partialU_on_trace hs.2.1 hI 0
          (hs.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k+1 by omega))) hu hcone]
        simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] using h11
      · change |derivWithin _ _ _| ≤ _
        rw [er j (by omega) hjk u hu]
        exact h12 j (by omega) hjk
    h10 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact ⟨h13,h14⟩
    h11 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact h15
    h12 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      exact h16
    h13 := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hbg u hu
      intro j hj hjk
      change |derivWithin _ _ _| ≤ _
      rw [el j hj hjk u hu]
      exact h17 j hj hjk
    scalar_top := by
      intro u hu
      have hh := htφ k (by have := hs.1; omega) le_rfl u hu
      exact hh.congr_deriv (hh.derivWithin (hI u hu)).symm
    lapse_top := by
      intro u hu
      have hh := htl k (by have := hs.1; omega) le_rfl u hu
      exact hh.congr_deriv (hh.derivWithin (hI u hu)).symm
    radius_top := by
      intro u hu
      have hh := htr (k+1) (by omega) le_rfl u hu
      exact hh.congr_deriv (hh.derivWithin (hI u hu)).symm }
  exact ⟨B,rfl,rfl,rfl,rfl⟩

end CriticalCollapse.ExtOwnerD
