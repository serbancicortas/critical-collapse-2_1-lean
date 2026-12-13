module

public import CriticalCollapse.Proofs.NonColl.ExteriorIncomingComparison

@[expose] public section

namespace CriticalCollapse.NonColl

open Set P66ExtA

/-- Proposition 6.2 and BN-05e, exterior size inputs (TeX L.2799–2812,
EXTE-CLOSE §§2–3). The printed size bounds on the full exterior for
one solution give the comparison size bounds on its closed restriction.
The radius lower bound follows by shrinking the incoming label cutoff.
The constants and this cutoff are independent of the restricted width. -/
theorem exteriorComparison_sizeFromPrintedRows
    {q C κ : ℝ} (hq : 0 ≤ q) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ S > 0,
    ∀ {a b W : ℝ}, a < b → b < 0 → |a| ≤ U → 0 < W →
    ∀ {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
    let Q := exteriorRectangle a b W
    Q ⊆ D →
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D,
      |r p + p.1/2| ≤ C * |p.1|^(q+2) ∧
      |partialU D r p + 1/2| ≤ C * |p.1|^(q+1) ∧
      κ * |p.1|^(q+2) ≤ partialV D r p ∧
      (∀ i : ℕ, i ≤ 2 →
        |((partialV D)^[i] r) p| ≤ C * |p.1|^((i : ℝ)*(q+1)+1)) ∧
      Ω p ≤ C * |p.1|^q ∧
      |partialV D (fun z => Real.log (Ω z)) p| ≤ C * |p.1|^(q+1) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((partialV D)^[j] φ) p| ≤ C * |p.1|^((j : ℝ)*(q+1))) ∧
      |partialU D φ p| ≤ C * |p.1|^(-1 : ℝ)) →
    ∀ p ∈ Q,
      |p.1| / S ≤ r p ∧ |r p| ≤ S * |p.1| ∧
      |p.1|^(q+2) / S ≤ partialV Q r p ∧ |partialV Q r p| ≤ S * |p.1|^(q+2) ∧
      |partialV Q (partialV Q r) p| ≤ S * |p.1|^(2*(q+1)+1) ∧
      |Ω p| ≤ S * |p.1|^q ∧
      |partialV Q φ p| ≤ S * |p.1|^(q+1) ∧
      |partialV Q (partialV Q φ) p| ≤ S * |p.1|^(2*(q+1)) ∧
      |partialU Q φ p| ≤ S / |p.1| ∧ |partialU Q r p| ≤ S ∧
      |partialV Q (fun z => Real.log (Ω z)) p| ≤ S * |p.1|^(q+1) := by
  let U := min 1 (1 / (4*C))
  let S := max (C+4) κ⁻¹
  have hU : 0 < U := lt_min one_pos (by positivity)
  have hU₁ : U ≤ 1 := min_le_left _ _
  have hUC : U ≤ 1 / (4*C) := min_le_right _ _
  have hSC : C+4 ≤ S := le_max_left _ _
  have hSκ : κ⁻¹ ≤ S := le_max_right _ _
  have hS : 0 < S := by linarith only [hSC,hC]
  have hCS : C ≤ S := by linarith only [hSC]
  have hS₄ : 4 ≤ S := by linarith only [hSC,hC]
  refine ⟨U,⟨hU,hU₁⟩,S,hS,?_⟩
  intro a b W hab hb ha hW D Λ Ω r φ Q hSub hSol hRows p hp
  have hDQ := hSol.2.1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have hpD := hSub hp
  have hpneg : p.1 < 0 := hp.1.2.trans_lt hb
  let x := |p.1|
  have hx : 0 < x := abs_pos.mpr hpneg.ne
  have hxU : x ≤ U :=
    (abs_le_abs_of_nonpos hpneg.le hp.1.1).trans ha
  have hx₁ := hxU.trans hU₁
  have hxC : C*x ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < 4*C by positivity)).mp (hxU.trans hUC)
    nlinarith only [h]
  have hxPow : x^(q+2) ≤ x^((2 : ℕ)) := by
    rw [← Real.rpow_natCast]
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx₁
      (show (2 : ℝ) ≤ q+2 by linarith only [hq])
  have hRerr : C*x^(q+2) ≤ x/4 := by
    calc
      C*x^(q+2) ≤ C*x^((2 : ℕ)) := mul_le_mul_of_nonneg_left hxPow hC.le
      _ = (C*x)*x := by ring
      _ ≤ x/4 := by
        have h := mul_le_mul_of_nonneg_right hxC hx.le
        linarith only [h]
  obtain ⟨hr,hrU,hrV,hrJets,hΩ,hlog,hφJets,hφU⟩ := hRows p hpD
  have hp_eq : p.1 = -x := by simp [x,abs_of_neg hpneg]
  have hrLower : x/4 ≤ r p := by
    have h := (abs_le.mp hr).1
    change -(C * x^(q+2)) ≤ r p + p.1/2 at h
    rw [hp_eq] at h
    linarith only [h,hRerr]
  have hrUpp : |r p| ≤ S*x := by
    have h := (abs_le.mp hr).2
    change r p + p.1/2 ≤ C * x^(q+2) at h
    rw [hp_eq] at h
    rw [abs_of_nonneg ((by positivity : 0 ≤ x/4).trans hrLower)]
    have hSx := mul_le_mul_of_nonneg_right hS₄ hx.le
    linarith only [h,hRerr,hSx,hx]
  have hRestrictU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
      partialU Q f p = partialU D f p := by
    have hd := ((hf p hpD).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    unfold partialU
    rw [(hd.mono hSub).fderivWithin (hQ p hp)]
  have hRestrictV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
      partialV Q f p = partialV D f p ∧
      partialV Q (partialV Q f) p = partialV D (partialV D f) p := by
    have h := exterior_iterate_partialV_subset hSub hQ hDQ hf
    exact ⟨by simpa only [Function.iterate_one] using h 1 (by decide) hp,
      by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using h 2 le_rfl hp⟩
  have hrReg : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hφReg : ContDiffOn ℝ 2 φ D := hSol.2.2.2.2.1.of_le (by norm_num)
  have hlogReg : ContDiffOn ℝ 2 (fun z => Real.log (Ω z)) D :=
    (hSol.2.2.1.of_le (by norm_num)).log (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
  rw [← (hRestrictV hrReg).1] at hrV
  have widen {y z : ℝ} (hy : 0 ≤ y) (hz : z ≤ C*y) : z ≤ S*y :=
    hz.trans (mul_le_mul_of_nonneg_right hCS hy)
  have hrUabs : |partialU Q r p| ≤ S := by
    rw [← hRestrictU hrReg] at hrU
    have hxPow₁ := Real.rpow_le_one hx.le hx₁ (by linarith only [hq] : 0 ≤ q+1)
    have h := mul_le_mul_of_nonneg_left hxPow₁ hC.le
    rw [mul_one] at h
    calc
      |partialU Q r p| = |(partialU Q r p+1/2)-1/2| := by ring_nf
      _ ≤ |partialU Q r p+1/2| + |(1/2 : ℝ)| := abs_sub _ _
      _ ≤ S := by
        rw [abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
        linarith only [hrU,h,hSC]
  refine ⟨(div_le_div_of_nonneg_left hx.le (by norm_num) hS₄).trans hrLower,
    hrUpp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrUabs, ?_⟩
  · have hκS : S⁻¹ ≤ κ := by simpa using inv_anti₀ (inv_pos.mpr hκ) hSκ
    rw [div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_right hκS (by positivity)).trans hrV
  · rw [(hRestrictV hrReg).1]
    exact widen (by positivity) (by
      simpa only [Function.iterate_one, Nat.cast_one, one_mul,
        show q+1+1 = q+2 by ring] using hrJets 1 (by decide))
  · rw [(hRestrictV hrReg).2]
    exact widen (by positivity) (by
      simpa [x,Function.iterate_succ_apply',Function.iterate_zero_apply] using hrJets 2 le_rfl)
  · rw [abs_of_pos (hSol.2.2.2.2.2.1 _ hpD)]
    exact widen (by positivity) hΩ
  · rw [(hRestrictV hφReg).1]
    exact widen (by positivity) (by simpa [x,one_mul] using hφJets 1 (by norm_num))
  · rw [(hRestrictV hφReg).2]
    exact widen (by positivity) (by
      simpa [x,Function.iterate_succ_apply',Function.iterate_zero_apply] using hφJets 2 (by norm_num))
  · rw [hRestrictU hφReg,div_eq_mul_inv,← Real.rpow_neg_one]
    exact widen (by positivity) hφU
  · rw [(hRestrictV hlogReg).1]
    exact widen (by positivity) hlog

end CriticalCollapse.NonColl
