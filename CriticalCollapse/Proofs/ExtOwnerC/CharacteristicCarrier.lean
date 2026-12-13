module

public import CriticalCollapse.Proofs.ExtOwnerC.BackgroundBounds
public import CriticalCollapse.Proofs.P5a288.Characteristic

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Source H9, compact-carrier comparison (main-2026-12-04.tex
L1841): a frozen tangential partial is bounded by the actual
classical slice derivative. At top order the witness is the slice
witness; no joint differentiability of the top normal jet is assumed. -/
theorem partialU_abs_le_slice {I : Set ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {u V v : ℝ} (hI : UniqueDiffOn ℝ I)
    (htrace : ∀ s ∈ I, (s,V) ∈ D) (hu : u ∈ I)
    (hd : HasDerivWithinAt (fun s => f (s,V)) v I u) :
    |partialU D f (u,V)| ≤ |v| := by
  by_cases hf : DifferentiableWithinAt ℝ f D (u,V)
  · have ht : HasDerivWithinAt (fun s => f (s,V)) (partialU D f (u,V)) I u :=
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt u
        ((hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I V)) htrace
    rw [(ht.derivWithin (hI u hu)).symm.trans (hd.derivWithin (hI u hu))]
  · simp only [partialU,fderivWithin_zero_of_not_differentiableWithinAt hf,zero_apply,abs_zero]
    exact abs_nonneg _

/-- Source background-carrier identification (main-2026-12-04.tex
L1833–1843,L1948): restrict the actual background to any compact past
collar to obtain the landed characteristic-data carrier. The uniform
coefficient accommodates the relative kappa/2 factor in H7. All top
mixed bounds follow from the source slice witnesses. -/
theorem exteriorBackground_characteristicData {k n : ℕ} {Λ κ C_H H a ε S : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a)
    (hε : 0 < ε) (hεin : ε < -a) (hS : 0 < S)
    (hsub : Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ B.domain)
    (hCH : 0 < C_H) (hH : C_H ≤ H) (hHκ : C_H*(κ/2) ≤ H) :
    ∃ b : ExteriorCharacteristicData n k Λ κ H a ε S,
      b.lapse = B.lapse ∧ b.radius = B.radius ∧ b.scalar = B.scalar := by
  have ha : a < -ε := by linarith
  let Q := Icc a (-ε) ×ˢ Icc (-S) 0
  let w := Elem.b0c n^2+1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (by linarith))
  have hin (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Ico a 0 :=
    ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have hp0 (u : ℝ) (hu : u ∈ Icc a (-ε)) : (u,0) ∈ Q :=
    ⟨hu,by constructor <;> linarith⟩
  have hnrm (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f B.domain) (hj : j ≤ N)
      (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      ((partialV Q)^[j] f) (u,0) = ((partialV B.domain)^[j] f) (u,0) :=
    normal_subset hsub hQ B.solution.2.1 j (hf.of_le (by exact_mod_cast hj)) (hp0 u hu)
  have hradmixed : ∀ u ∈ Icc a (-ε), ∀ j ≤ k+1,
      |partialU Q ((partialV Q)^[j] B.radius) (u,0)| ≤ H*|u|^((j:ℝ)*w) := by
    intro u hu j hj
    have hd : HasDerivWithinAt (fun s => ((partialV B.domain)^[j] B.radius) (s,0))
        (Cm232.mixedV (Ico a 0) B.domain j B.radius (u,0)) (Ico a 0) u := by
      by_cases hjtop : j = k+1
      · subst j
        exact B.radius_top u (hin u hu)
      · have hh := normalJet_hasDeriv_on_trace B.solution.2.1 B.solution.2.2.2.1
          (by omega : j+1 ≤ k+1) B.cone (hin u hu)
        exact hh.congr_deriv (hh.derivWithin ((uniqueDiffOn_Ico a 0) u (hin u hu))).symm
    have hI : Icc a (-ε) ⊆ Ico a 0 := fun s hs => hin s hs
    have he := fun s hs => hnrm (k+1) j B.radius B.solution.2.2.2.1 hj s hs
    have hdQ := (hd.mono hI).congr_of_mem he hu
    exact (partialU_abs_le_slice (uniqueDiffOn_Icc ha) (fun s hs => hp0 s hs) hu hdQ).trans
      ((B.h9 u (hin u hu) j hj).trans (mul_le_mul_of_nonneg_right hH (by positivity)))
  let b : ExteriorCharacteristicData n k Λ κ H a ε S := {
    lapse := B.lapse, radius := B.radius, scalar := B.scalar,
    solution := Model2.isDoubleNullSolution_mono B.solution hsub hQ,
    scalarJets := by
      intro u hu j hj hjk
      rw [hnrm k j B.scalar B.solution.2.2.2.2.1 hjk u hu]
      exact (B.h3 u (hin u hu) j hj hjk).trans (mul_le_mul_of_nonneg_right hH (by positivity)),
    scalarMixedJets := by
      intro u hu j hj
      exact (exteriorBackground_scalarMixed_on_collar B hε hεin hS hsub u hu j hj).trans
        (mul_le_mul_of_nonneg_right hH (by positivity)),
    radiusValue := by
      intro u hu
      have hh := B.h5 u (hin u hu)
      have he : Elem.b0c n^2+2 = Elem.b0c n^2+1+1 := by ring
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hH (by positivity)),
    radiusU := by
      intro u hu
      rw [Model2.partialU_subset hsub hQ (hp0 u hu)
        (B.solution.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) _ (hsub (hp0 u hu)))]
      exact (B.h6 u (hin u hu)).trans (mul_le_mul_of_nonneg_right hH (by positivity)),
    radiusV := by
      intro u hu
      have he := hnrm (k+1) 1 B.radius B.solution.2.2.2.1 (by omega) u hu
      simp only [Function.iterate_one] at he
      rw [he]
      have hh := B.h7 u (hin u hu)
      have hexp : Elem.b0c n^2+2 = Elem.b0c n^2+1+1 := by ring
      rw [hexp] at hh
      calc
        _ ≤ C_H*((κ/2)*|u|^(Elem.b0c n^2+1+1))*|u|^(2-Elem.b0alpha n) := hh
        _ = (C_H*(κ/2))*|u|^(Elem.b0c n^2+1+1)*|u|^(2-Elem.b0alpha n) := by ring
        _ ≤ H*|u|^(Elem.b0c n^2+1+1)*|u|^(2-Elem.b0alpha n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHκ (by positivity)) (by positivity),
    radiusJets := by
      intro u hu j hj
      rw [hnrm (k+1) j B.radius B.solution.2.2.2.1 hj u hu]
      exact (B.h8 u (hin u hu) j hj).trans (mul_le_mul_of_nonneg_right hH (by positivity)),
    radiusMixedJets := hradmixed,
    lapseValue := by
      intro u hu
      have hh := B.h10 u (hin u hu)
      refine ⟨?_,hh.2.trans (mul_le_mul_of_nonneg_right hH (by positivity))⟩
      exact (mul_le_mul_of_nonneg_right
        (inv_le_inv₀ (hCH.trans_le hH) hCH |>.mpr hH) (Real.rpow_nonneg (abs_nonneg u) _)).trans hh.1,
    logLapseJets := by
      intro u hu j hj hjk
      rw [hnrm k j _ (B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')) hjk u hu]
      exact (B.h12 u (hin u hu) j hj hjk).trans (mul_le_mul_of_nonneg_right hH (by positivity)) }
  exact ⟨b,rfl,rfl,rfl⟩

end CriticalCollapse.ExtOwnerC
