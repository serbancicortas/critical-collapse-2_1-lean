module

public import CriticalCollapse.Proofs.SealP52.DomainTransport
public import CriticalCollapse.Proofs.ExtOwnerC.CharacteristicCarrier

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.SealP52
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
the full source background estimates supply the landed characteristic
carrier on a positive compact collar. Top mixed jets come from the PDE;
no extra differentiability premise is introduced. -/
theorem characteristicData_of_background {k n : ℕ} {Λ κ C_H H a ε S : ℝ}
    {Sminus : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hCH : 0 < C_H) (hκ : 0 < κ) (hH : C_H ≤ H) (hHκ : C_H*(κ/2) ≤ H)
    (_hε : 0 < ε) (hεin : ε < -a) (hS : 0 < S)
    (hsub : Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ Sminus)
    (hpos : ∀ p ∈ Icc a (-ε) ×ˢ Icc (-S) 0, 0 < r p)
    (hs : IsDoubleNullSolution k Λ Sminus Ω2 r φ)
    (hest : ∀ u ∈ Icc a (-ε),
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
              C_H * |u| ^ ((j : ℝ) * (Elem.b0c n ^ 2 + 1) - 1))) :
    ∃ b : ExteriorCharacteristicData n k Λ κ H a ε S,
      b.lapse = Ω2 ∧ b.radius = r ∧ b.scalar = φ := by
  have ha : a < -ε := by linarith
  let Q := Icc a (-ε) ×ˢ Icc (-S) 0
  have hI := uniqueDiffOn_Icc ha
  have hQ : UniqueDiffOn ℝ Q := hI.prod (uniqueDiffOn_Icc (by linarith))
  have hsQ := Model2.isDoubleNullSolution_mono hs hsub hQ
  have hIn : (Icc a (-ε)).Nontrivial := ⟨a,⟨le_rfl,ha.le⟩,-ε,⟨ha.le,le_rfl⟩,ha.ne⟩
  have hJn : (Icc (-S) 0).Nontrivial :=
    ⟨-S,⟨le_rfl,by linarith⟩,0,⟨by linarith,le_rfl⟩,by linarith⟩
  have h0 : (0:ℝ) ∈ Icc (-S) 0 := ⟨by linarith,le_rfl⟩
  have hp0 (u : ℝ) (hu : u ∈ Icc a (-ε)) : (u,0) ∈ Q := ⟨hu,h0⟩
  obtain ⟨O,hO,hOm,hφH,hlH,hrH⟩ := positive_mixed_neighborhood hs
  have hQO : Q ⊆ Sminus ∩ O := fun p hp => ⟨hsub hp,(hOm p (hsub hp)).mpr (hpos p hp)⟩
  have hM := P51x289.p51e3Mix ordConnected_Icc ordConnected_Icc hIn hJn hsQ hpos
  obtain ⟨_,_,_,heφ,hel,her⟩ := Bnc04b.auxiliarySources hsQ hpos
  have hnrm (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f Sminus) (hj : j ≤ N)
      (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      ((partialV Q)^[j] f) (u,0) = ((partialV Sminus)^[j] f) (u,0) :=
    P51x289.normal_subset hsub hQ hs.2.1 j (hf.of_le (by exact_mod_cast hj)) (hp0 u hu)
  have hφmix (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      Cm232.mixedV (Icc a (-ε)) Q j φ (u,0) =
      ((partialV Sminus)^[j-1] (partialU Sminus (partialV Sminus φ))) (u,0) := by
    have he := (hM.1 j hj hjk (u,0) (hp0 u hu)).1.derivWithin (hI u hu)
    change Cm232.mixedV (Icc a (-ε)) Q j φ (u,0) = _ at he
    rw [he,← Calc.iterate_partialV_congr (j-1) heφ (hp0 u hu)]
    exact mixedWord_subset hO hQO hs.2.1 hQ
      (hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)) hφH (by omega) (hp0 u hu)
  have hrmix (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k+1) (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      Cm232.mixedV (Icc a (-ε)) Q j r (u,0) =
      ((partialV Sminus)^[j-1] (partialU Sminus (partialV Sminus r))) (u,0) := by
    have he := (hM.2.1 j hj hjk (u,0) (hp0 u hu)).derivWithin (hI u hu)
    change Cm232.mixedV (Icc a (-ε)) Q j r (u,0) = _ at he
    rw [he,← Calc.iterate_partialV_congr (j-1) her (hp0 u hu)]
    exact mixedWord_subset hO hQO hs.2.1 hQ
      (hs.2.2.2.1.of_le (by norm_cast; have := hs.1; omega)) hrH (by omega) (hp0 u hu)
  let b : ExteriorCharacteristicData n k Λ κ H a ε S := {
    lapse := Ω2
    radius := r
    scalar := φ
    solution := hsQ
    scalarJets := by
      intro u hu j hj hjk
      rw [hnrm k j φ hs.2.2.2.2.1 hjk u hu]
      exact ((hest u hu).2.2.2.2.1 j hj hjk).trans
        (mul_le_mul_of_nonneg_right hH (by positivity))
    scalarMixedJets := by
      intro u hu j hj
      by_cases hj0 : j = 0
      · subst j
        rw [Cm232.mixedV_eq_partialU hI hQ
          (hsQ.2.2.2.2.1.of_le (by norm_cast; have := hs.1; omega)) (hp0 u hu)]
        simp only [Function.iterate_zero_apply]
        rw [Model2.partialU_subset hsub hQ (hp0 u hu)
          (hs.2.2.2.2.1.differentiableOn (by norm_cast; have := hs.1; omega) _ (hsub (hp0 u hu)))]
        simpa only [Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one] using
          ((hest u hu).2.2.2.1.trans (mul_le_mul_of_nonneg_right hH (by positivity)))
      · rw [hφmix j (by omega) hj u hu]
        exact ((hest u hu).2.2.2.2.2.1 j (by omega) hj).trans
          (mul_le_mul_of_nonneg_right hH (by positivity))
    radiusValue := by
      intro u hu
      have hh := (hest u hu).2.2.2.2.2.2.1
      have he : Elem.b0c n^2+2 = Elem.b0c n^2+1+1 := by ring
      rw [he] at hh
      simpa only [neg_div,sub_neg_eq_add] using hh.trans (mul_le_mul_of_nonneg_right hH (by positivity))
    radiusU := by
      intro u hu
      rw [Model2.partialU_subset hsub hQ (hp0 u hu)
        (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) _ (hsub (hp0 u hu)))]
      exact ((hest u hu).2.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hH (by positivity))
    radiusV := by
      intro u hu
      have he := hnrm (k+1) 1 r hs.2.2.2.1 (by omega) u hu
      simp only [Function.iterate_one] at he
      rw [he]
      have hh := (hest u hu).2.2.2.2.2.2.2.2.1
      have hexp : Elem.b0c n^2+2 = Elem.b0c n^2+1+1 := by ring
      rw [hexp] at hh
      have hkap : 0 ≤ κ/2*|u|^(Elem.b0c n^2+1+1) := by positivity
      rw [abs_of_nonneg hkap] at hh
      calc
        _ ≤ C_H*((κ/2*|u|^(Elem.b0c n^2+1+1))*|u|^(2-Elem.b0alpha n)) := hh
        _ = (C_H*(κ/2))*|u|^(Elem.b0c n^2+1+1)*|u|^(2-Elem.b0alpha n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hHκ (by positivity)) (by positivity)
    radiusJets := by
      intro u hu j hj
      rw [hnrm (k+1) j r hs.2.2.2.1 hj u hu]
      exact ((hest u hu).2.2.2.2.2.2.2.2.2.1 j hj).trans
        (mul_le_mul_of_nonneg_right hH (by positivity))
    radiusMixedJets := by
      intro u hu j hj
      by_cases hj0 : j = 0
      · subst j
        simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one]
        rw [Model2.partialU_subset hsub hQ (hp0 u hu)
          (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) _ (hsub (hp0 u hu)))]
        exact ((hest u hu).2.2.2.2.2.2.2.2.2.2.1).trans hH
      · have hd := hM.2.1 j (by omega) hj (u,0) (hp0 u hu)
        have hd' := hd.congr_deriv (hd.derivWithin (hI u hu)).symm
        have hh := ExtOwnerC.partialU_abs_le_slice hI (fun s hs => hp0 s hs) hu hd'
        change |partialU Q ((partialV Q)^[j] r) (u,0)| ≤
          |Cm232.mixedV (Icc a (-ε)) Q j r (u,0)| at hh
        rw [hrmix j (by omega) hj u hu] at hh
        exact hh.trans (((hest u hu).2.2.2.2.2.2.2.2.2.2.2.1 j (by omega) hj).trans
          (mul_le_mul_of_nonneg_right hH (by positivity)))
    lapseValue := by
      intro u hu
      have hh := (hest u hu).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hh' := (hest u hu).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨?_,hh'.trans (mul_le_mul_of_nonneg_right hH (by positivity))⟩
      exact (mul_le_mul_of_nonneg_right
        (inv_le_inv₀ (hCH.trans_le hH) hCH |>.mpr hH) (by positivity)).trans hh
    logLapseJets := by
      intro u hu j hj hjk
      rw [hnrm k j _ (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) hjk u hu]
      exact ((hest u hu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj hjk).trans
        (mul_le_mul_of_nonneg_right hH (by positivity)) }
  exact ⟨b,rfl,rfl,rfl⟩

end CriticalCollapse.SealP52
