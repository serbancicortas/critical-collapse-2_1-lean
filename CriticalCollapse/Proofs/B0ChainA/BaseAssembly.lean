module

public import CriticalCollapse.Proofs.B0ChainA.ScalarWeights
public import CriticalCollapse.Proofs.B0ChainA.TransportPhysical

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51 Elem

/-- Graph node B0-HYP51: assemble the
canonical B0-WEIGHT base bounds from the source cone limits. The two mixed
radius entries and every square-root removal are derived inside the proof.
C0 is chosen before u_in and all fields; no BaseBounds premise is assumed.
This is a source-data helper pending the full IN41 producer. -/
theorem hyp51_baseBounds (n : ℕ) (hn : 4 ≤ n) (Λ κ C : ℝ) (hC : 0 < C) :
    ∃ C0 > 0, ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ 1 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let q := b0c n ^ 2
      let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ u ∈ Ico uIn 0,
        |u|/2 ≤ r (u,0) ∧ r (u,0) ≤ C*|u| ∧
        |partialU D r (u,0)+1/2| ≤ C*|u|^2 ∧
        |partialV D r (u,0)-κ/2*|u|^(q+2)| ≤ C*(|κ/2*|u|^(q+2)| * |u|^(2-b0alpha n)) ∧
        |partialU D φ (u,0)-b0c n/(|u|)| ≤ C*|u|^(1-b0alpha n) ∧
        Ω (u,0) ≤ C*|u|^q ∧
        |partialV D φ (u,0)| ≤ C*|u|^(q+1) ∧
        |partialU D (partialV D φ) (u,0)| ≤ C*|u|^q ∧
        |partialV D l (u,0)| ≤ C*|u|^(q+1) ∧
        |partialV D (partialV D r) (u,0)| ≤ C*|u|^(2*q+3) ∧
        |Real.sqrt (r (u,0))*partialV D (partialV D φ) (u,0)| ≤ C*|u|^(2*q+5/2) ∧
        |partialU D (partialV D (partialV D φ)) (u,0)| ≤ C*|u|^(2*q+1) ∧
        |partialV D (partialV D l) (u,0)| ≤ C*|u|^(2*q+2) ∧
        |partialU D (partialV D (partialV D r)) (u,0)| ≤ C*|u|^(2*q+2) ∧
        |partialV D (partialV D (partialV D r)) (u,0)| ≤ C*|u|^(3*q+4) ∧
        |Real.sqrt (r (u,0))*partialV D (partialV D (partialV D φ)) (u,0)| ≤ C*|u|^(3*q+7/2) ∧
        |partialV D (partialV D (partialV D l)) (u,0)| ≤ C*|u|^(3*q+3)) →
      (actualJetOn D (Ico uIn 0) r l φ (fun u => (u,0))).BaseBounds uIn (q+1) C0 := by
  let C0 := max C (max (C+1) (max (C+b0c n) (max (2*C)
    (max (|κ|/2*(C+1)) (|Λ|/2*C*C)))))
  have hCC : C ≤ C0 := le_max_left _ _
  have hC1 : C+1 ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCc : C+b0c n ≤ C0 := le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have hC2 : 2*C ≤ C0 := le_trans (le_max_left _ _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCκ : |κ|/2*(C+1) ≤ C0 := le_trans (le_max_left _ _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hCΛ : |Λ|/2*C*C ≤ C0 := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨C0,hC.trans_le hCC,?_⟩
  intro uIn huIn hU Ω r φ
  dsimp only
  intro hsol hrows
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  let q := b0c n ^ 2
  let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
  have hc := b0Par_c_pos n hn
  have hβ := (b0Par_two_sub_alpha n hn).2.1
  have hpoint (u : ℝ) (hu : u ∈ Ico uIn 0) :
      PtBase (actualJetOn D (Ico uIn 0) r l φ (fun u => (u,0))) (q+1) C0 u := by
    obtain ⟨hrlo,hrup,hru,hrv,hpu,hΩ,hp1,hpu1,hl1,hr2,hp2,hpu2,hl2,hru2,hr3,hp3,hl3⟩ := hrows u hu
    have hu0 := abs_pos.mpr hu.2.ne
    have hu1 : |u| ≤ 1 := by
      have hh : |u| ≤ |uIn| := by rw [abs_of_neg hu.2,abs_of_neg huIn]; linarith [hu.1]
      exact hh.trans hU
    have hrpos : 0 < r (u,0) := by linarith
    have hpow0 := Real.rpow_le_one hu0.le hu1 hβ.le
    have hpow2 : |u|^2 ≤ (1 : ℝ) := by nlinarith [abs_nonneg u]
    have hpu' : |partialU D φ (u,0)| ≤ (C+b0c n)*|u|^(-1 : ℝ) := by
      have hp : |u|^(1-b0alpha n) ≤ |u|^(-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      have he := abs_add_le (partialU D φ (u,0)-b0c n/|u|) (b0c n/|u|)
      rw [sub_add_cancel,abs_of_pos (div_pos hc hu0),div_eq_mul_inv] at he
      rw [Real.rpow_neg_one]
      have hh := hpu.trans (mul_le_mul_of_nonneg_left hp hC.le)
      rw [Real.rpow_neg_one] at hh
      rw [div_eq_mul_inv] at hh
      dsimp only [D] at he ⊢
      linarith only [he,hh]
    have hru' : |partialU D r (u,0)| ≤ C+1 := by
      have he := abs_add_le (partialU D r (u,0)+1/2) (-(1/2 : ℝ))
      norm_num only [add_neg_cancel_right,abs_neg,abs_of_pos (by norm_num : (0 : ℝ)<1/2)] at he
      have hh := hru.trans (mul_le_mul_of_nonneg_left hpow2 hC.le)
      dsimp only [D] at he ⊢
      linarith only [he,hh]
    have hrv' : |partialV D r (u,0)| ≤ (|κ|/2*(C+1))*|u|^(q+2) := by
      have hm : |κ/2*|u|^(q+2)| = |κ|/2*|u|^(q+2) := by
        rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2),
          abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
      have hh := hrv.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) hpow0) hC.le)
      have he := abs_add_le (partialV D r (u,0)-κ/2*|u|^(q+2)) (κ/2*|u|^(q+2))
      rw [sub_add_cancel] at he
      dsimp only [D,q] at he hh hm ⊢
      calc
        _ ≤ |partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) r (u,0) -
            κ/2*|u|^(b0c n^2+2)| + |κ/2*|u|^(b0c n^2+2)| := he
        _ ≤ C*|κ/2*|u|^(b0c n^2+2)| + |κ/2*|u|^(b0c n^2+2)| := add_le_add hh le_rfl
        _ = _ := by rw [hm]; ring
    have hp2' : |partialV D (partialV D φ) (u,0)| ≤ (2*C)*|u|^(2*q+2) := by
      apply hyp51_remove_sqrt hu0 hrlo
      simpa only [show 2*q+2+1/2 = 2*q+5/2 by ring] using hp2
    have hp3' : |partialV D (partialV D (partialV D φ)) (u,0)| ≤ (2*C)*|u|^(3*q+3) := by
      apply hyp51_remove_sqrt hu0 hrlo
      simpa only [show 3*q+3+1/2 = 3*q+7/2 by ring] using hp3
    have hrUV : |partialU D (partialV D r) (u,0)| ≤ (|Λ|/2*C*C)*|u|^(q+1) := by
      have he := (hsol.2.2.2.2.2.2 (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩)).2.1
      have hE : partialU D (partialV D r) (u,0) = Λ/2*Ω (u,0)*r (u,0) := by linarith only [he]
      have hΩpos := hsol.2.2.2.2.2.1 (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩)
      rw [hE,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2),
        abs_of_pos hΩpos,abs_of_pos hrpos]
      have hh := mul_le_mul hΩ hrup hrpos.le (mul_nonneg hC.le (Real.rpow_nonneg hu0.le q))
      calc
        _ ≤ |Λ|/2*((C*|u|^q)*(C*|u|)) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (div_nonneg (abs_nonneg Λ) (by norm_num))
        _ = _ := by rw [Real.rpow_add hu0,Real.rpow_one]; ring
    have widen {A t x : ℝ} (hA : A ≤ C0) (hx : |x| ≤ A*|u|^t) : WB C0 t u x :=
      hx.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hu0.le t))
    have hOm : (actualJetOn D (Ico uIn 0) r l φ (fun u => (u,0))).Om u = Ω (u,0) := by
      exact (omega_entries_log (Ico uIn 0) hsol.2.2.2.2.2.1 (fun u => (u,0))
        (Or.inr ⟨hu.1,hu.2,rfl⟩)).1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [actualJetOn] using widen (t := 1) hCC (by simpa only [Real.rpow_one,abs_of_pos hrpos] using hrup)
    · simpa only [actualJetOn,Real.rpow_zero,mul_one] using widen (t := 0) hC1 (by simpa using hru')
    · simpa only [actualJetOn,Function.iterate_one,show 1+(q+1)=q+2 by ring] using widen hCκ hrv'
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 1+2*(q+1)=2*q+3 by ring] using widen hCC hr2
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 1+3*(q+1)=3*q+4 by ring] using widen hCC hr3
    · simpa only [actualJetOn,Function.iterate_one] using widen hCΛ hrUV
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 2*(q+1)=2*q+2 by ring] using widen hCC hru2
    · simpa only [actualJetOn] using widen hCc hpu'
    · simpa only [actualJetOn,Function.iterate_one] using widen hCC hp1
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 2*(q+1)=2*q+2 by ring] using widen hC2 hp2'
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 3*(q+1)=3*q+3 by ring] using widen hC2 hp3'
    · simpa only [actualJetOn,Function.iterate_one,add_sub_cancel_right] using widen hCC hpu1
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 2*(q+1)-1=2*q+1 by ring] using widen hCC hpu2
    · simpa only [actualJetOn,Function.iterate_one] using widen hCC hl1
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 2*(q+1)=2*q+2 by ring] using widen hCC hl2
    · simpa only [actualJetOn,Function.iterate_succ_apply',Function.iterate_zero_apply,
        show 3*(q+1)=3*q+3 by ring] using widen hCC hl3
    · rw [hOm,add_sub_cancel_right]
      exact widen hCC (by rwa [abs_of_pos (hsol.2.2.2.2.2.1 _ (Or.inr ⟨hu.1,hu.2,rfl⟩))])
    · exact WB.inv_of_lower hu.2.ne hrlo
  constructor
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).r
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).rU
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).rV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).rVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).rVVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).rUV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).rUVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).phiU
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).phiV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).phiVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).phiVVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).phiUV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).phiUVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).ellV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).ellVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).ellVVV
  · intro u hu
    simpa [D,q,l,wtR,wtPhi,wtOm,WB] using (hpoint u hu).Om
  · intro u hu
    exact (hrows u hu).1

end CriticalCollapse.B0ChainA
