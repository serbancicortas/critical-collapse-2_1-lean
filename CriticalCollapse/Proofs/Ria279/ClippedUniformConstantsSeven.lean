module

public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Riabc272

/-- R63B-3-SRC-CLIPPED L157 and RR-63A-U: all three explicit clipped
energy coefficients have a common bound on the compact parameter box.
C0 is the source pointwise coefficient, fixed before any admissible parameter. -/
theorem r63b3srcClipped_coefficients7 {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ Q > 0, ∀ p ∈ campaignParameters n Λ,
      16*C0*p.2^(-p.1) ≤ Q ∧ 48*C0 ≤ Q ∧ 8*C0 ≤ Q := by
  obtain ⟨hSc,hSA⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  let S := campaignParameters n Λ
  let B := fun p : ℝ × ℝ => p.2^(-p.1)
  have hBc : ContinuousOn B S :=
    continuousOn_snd.rpow continuousOn_fst.neg (fun p hp => Or.inl (hSA hp).2.2.ne')
  by_cases hne : S.Nonempty
  · obtain ⟨p0,hp0,hmax⟩ := hSc.exists_isMaxOn hne hBc
    let Q := 1+|16*C0*B p0|+48*C0
    have hQ : 0 < Q := by dsimp [Q]; positivity
    refine ⟨Q,hQ,?_⟩
    intro p hp
    have hm := mul_le_mul_of_nonneg_left (hmax hp) (show 0 ≤ 16*C0 by positivity)
    have ha := le_abs_self (16*C0*B p0)
    dsimp only [B,Q] at hm ha ⊢
    exact ⟨by linarith only [hm,ha,hC0],by linarith only [abs_nonneg (16*C0*p0.2^(-p0.1))],
      by linarith only [abs_nonneg (16*C0*p0.2^(-p0.1)),hC0]⟩
  · exact ⟨1,by norm_num,fun p hp => (hne ⟨p,hp⟩).elim⟩

end CriticalCollapse.Ria279
