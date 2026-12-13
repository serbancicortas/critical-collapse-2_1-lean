module

public import CriticalCollapse.Proofs.NonColl.RealScalarLeading
public import CriticalCollapse.Proofs.NonColl.RealCovariance

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4; source L.1645–1675):
the actual approximate scalar derivatives have the uniform leading bounds
needed in the real energy error. The constant and cutoff precede all fields. -/
theorem l94Audit_realScalarBounds {c Λ : ℝ}
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        ∀ p ∈ R,
          |partialU R φa p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
          |2 * m * |l94VChart m p.2| ^ (2 * m - 1) * partialV R φa p| ≤
            C * (|p.1| ^ (-(1 / 2 : ℝ)) * |l94VChart m p.2| ^ (m - 1)) := by
  intro m
  obtain ⟨_,hm,_,_⟩ := l94Audit_sourceParameters hc1 hc2
  obtain ⟨US,hUS,CS,hCS,HS⟩ := l94Audit_realScalarLeading hc1 hc2 hΛ A hA
  let U := min 1 US
  let C := max (1 + CS) (2 * m * (1 + CS))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨U,lt_min one_pos hUS,C,hC,?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa hSol hData p hp
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,min_le_right 1 US],huIn.2⟩
  obtain ⟨_,hV,hU⟩ := HS uIn huS Ω2 r φ hSol hData p hp
  obtain ⟨eV,heV,hdv⟩ := hV
  obtain ⟨eU,heU,hdu⟩ := hU
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hy : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.2.1]; linarith [hp.1,huIn.1,min_le_left 1 US]
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc2) (show 0 < c ^ 2 + 2 by positivity)]
  have hpow : |p.1| ^ (2 - alphaC c) ≤ 1 := Real.rpow_le_one hx.le hx1 hβ.le
  have h1U : |1 + eU| ≤ 1 + CS := (abs_add_le _ _).trans (by
    norm_num
    exact heU.trans (mul_le_of_le_one_right hCS.le hpow))
  have h1V : |1 + eV| ≤ 1 + CS := (abs_add_le _ _).trans (by
    norm_num
    exact heV.trans (mul_le_of_le_one_right hCS.le hpow))
  have hcabs : |c| ≤ 1 := by nlinarith [sq_abs c,sq_nonneg (|c| - 1),abs_nonneg c]
  have hUb : |partialU R φa p| ≤ (1 + CS) * |p.1| ^ (-1 : ℝ) := by
    rw [hdu,abs_mul,abs_div,abs_abs,Real.rpow_neg_one]
    calc
      _ ≤ (1 / |p.1|) * (1 + CS) := by gcongr
      _ = _ := by ring
  let W := l94VChart m p.2
  have hW : 0 < |W| := abs_pos.mpr ((l94Audit_chartInverse hm).1 hp.2.2.2).ne
  have hvpow : |p.2| = |W| ^ (2 * m) := by
    have hv := (l94Audit_chartInverse hm).2.2.1 p.2 hp.2.2.2
    apply_fun abs at hv
    have hv' : |p.2| = abs (|W| ^ (2 * m)) := by
      simpa only [RiiX2.inverseVChart,abs_neg] using hv.symm
    rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg W) _)] at hv'
  have hsqrt : Real.sqrt (p.1 * p.2) = |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) := by
    have heq : p.1 * p.2 = |p.1| * |p.2| := by
      rw [abs_of_neg hp.2.1,abs_of_neg hp.2.2.2]; ring
    rw [heq,Real.sqrt_mul hx.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  have hdiv : 1 / Real.sqrt (p.1 * p.2) = |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrt,Real.rpow_neg hx.le,Real.rpow_neg hy.le]
    simp only [one_div,mul_inv_rev,mul_comm]
  have hVb : |partialV R φa p| ≤
      (1 + CS) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    rw [hdv,abs_mul,abs_div,abs_of_pos (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hp.2.1 hp.2.2.2))]
    have H := mul_le_mul (div_le_div_of_nonneg_right hcabs (Real.sqrt_nonneg _)) h1V
      (abs_nonneg _) (by positivity : 0 ≤ 1 / Real.sqrt (p.1 * p.2))
    rw [hdiv] at H
    nlinarith only [H]
  have hp₁ : |W| ^ (2 * m - 1) * |p.2| ^ (-(1 / 2 : ℝ)) = |W| ^ (m - 1) := by
    rw [hvpow,← Real.rpow_mul hW.le,← Real.rpow_add hW]
    congr 1
    ring
  have hVw : |2 * m * |W| ^ (2 * m - 1) * partialV R φa p| ≤
      (2 * m * (1 + CS)) * (|p.1| ^ (-(1 / 2 : ℝ)) * |W| ^ (m - 1)) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * m * |W| ^ (2 * m - 1))]
    refine (mul_le_mul_of_nonneg_left hVb (by positivity : 0 ≤ 2 * m * |W| ^ (2 * m - 1))).trans_eq ?_
    calc
      _ = (2 * m * (1 + CS)) * (|p.1| ^ (-(1 / 2 : ℝ)) *
          (|W| ^ (2 * m - 1) * |p.2| ^ (-(1 / 2 : ℝ)))) := by ring
      _ = _ := by rw [hp₁]
  exact ⟨hUb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hVw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CriticalCollapse.NonColl
