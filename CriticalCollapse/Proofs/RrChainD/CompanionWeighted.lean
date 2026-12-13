module

public import CriticalCollapse.Proofs.RrChainD.ScalarWeighted

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2, S1): the exact
companion transport gives the ingoing scalar bound from the absorbed
square-root scalar estimate. Both allowed edge data and the actual radius
rows are used; no ingoing scalar conclusion is assumed. -/
theorem strip2G_scalarCompanionBound {Λ uIn uEnd wEnd K B C M a m : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hEnd : uEnd < 0) (hw : wEnd < 0) (hIn1 : |uIn| ≤ 1)
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p)
    (hwidth : |wEnd| ≤ K*|uEnd|^((a+2)/(2*m)))
    (hRadius : ∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ B*r p)
    (hRu : ∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ B)
    (hYdata : ∀ u ∈ Icc uIn uEnd,
      |Real.sqrt (r (u,wEnd))*partialU (strip2 uIn uEnd wEnd) φ (u,wEnd)| ≤ C*|u|^(-(1 : ℝ)/2))
    (hXbound : ∀ p ∈ strip2 uIn uEnd wEnd,
      |Real.sqrt (r p)*partialV (strip2 uIn uEnd wEnd) φ p| ≤
        M*(|p.1|^(a+(3 : ℝ)/2)+|p.2|^(m-1))) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialU (strip2 uIn uEnd wEnd) φ p| ≤
        (C+M*B^2*(K+K^m))*Real.sqrt B*|p.1|^(-1 : ℝ) := by
  let D := strip2 uIn uEnd wEnd
  have hB0 : 0 ≤ B := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hT : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hWe : 0 < |wEnd| := abs_pos.mpr hw.ne
  intro p hp
  rcases p with ⟨u,w⟩
  have huI : u ∈ Icc uIn uEnd := ⟨hp.1,hp.2.1⟩
  have hU : 0 < |u| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hU1 : |u| ≤ 1 := by
    have H := hIn1
    rw [abs_of_neg (hu.trans hEnd)] at H
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,H]
  have hT1 := hTU.trans hU1
  have hWeK : |wEnd| ≤ K := hwidth.trans
    (mul_le_of_le_one_right hK0
      (Real.rpow_le_one hT.le hT1 (by positivity : 0 ≤ (a+2)/(2*m))))
  have hhalf := strip2G_scalarWidthHalfBound hT hT1 hWe.le hK0 ha hm hwidth
  have hHalfU : |wEnd|^m*|u|^(-(1 : ℝ)/2) ≤ K^m :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hT hTU (by norm_num : -(1 : ℝ)/2 ≤ 0))
      (Real.rpow_nonneg hWe.le m)).trans hhalf
  have hUsq : |u|^(-(1 : ℝ)/2)*|u|^(-(1 : ℝ)/2) = |u|^(-1 : ℝ) := by
    rw [← Real.rpow_add hU]
    norm_num
  have hGain1 : |wEnd| *|u|^(a+(1 : ℝ)/2) ≤ K*|u|^(-(1 : ℝ)/2) :=
    mul_le_mul hWeK (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity) hK0
  have hGain2 : |wEnd|^m*|u|^(-1 : ℝ) ≤ K^m*|u|^(-(1 : ℝ)/2) := by
    have H := mul_le_mul_of_nonneg_right hHalfU (Real.rpow_nonneg hU.le (-(1 : ℝ)/2))
    rw [mul_assoc,hUsq] at H
    exact H
  let Q := B^2*|u|^(-1 : ℝ)*M*(|u|^(a+(3 : ℝ)/2)+|wEnd|^(m-1))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hnorm : ∀ z ∈ uIoc wEnd w,
      ‖-(partialU D r (u,z)*partialV D φ (u,z))/(2*Real.sqrt (r (u,z)))‖ ≤ Q := by
    intro z hz
    rw [uIoc_of_le hp.2.2.1] at hz
    have hzP : (u,z) ∈ D := ⟨hp.1,hp.2.1,hz.1.le,hz.2.trans hp.2.2.2⟩
    have hzW : |z| ≤ |wEnd| := by
      rw [abs_of_nonpos (hz.2.trans hp.2.2.2),abs_of_neg hw]
      linarith only [hz.1]
    have hE := (strip2G_radiusKernels (a := 0) (m := 4) (V := 1) (rv := 0)
      hU (by norm_num) hB (hrpos (u,z) hzP) (hRadius (u,z) hzP) (hRu (u,z) hzP)
      (by simp; positivity)).2
    have hX : |Real.sqrt (r (u,z))*partialV D φ (u,z)| ≤
        M*(|u|^(a+(3 : ℝ)/2)+|wEnd|^(m-1)) :=
      (hXbound (u,z) hzP).trans (by gcongr; linarith)
    rw [Real.norm_eq_abs,strip2G_scalarKernelAbs (hrpos (u,z) hzP)]
    have H := mul_le_mul hE hX (abs_nonneg _) (by positivity)
    exact H.trans_eq (by dsimp [Q]; ring)
  have HI := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.2.1)] at HI
  have hlen : w-wEnd ≤ |wEnd| := by rw [abs_of_neg hw]; linarith only [hp.2.2.2]
  have HI' := HI.trans (mul_le_mul_of_nonneg_left hlen hQ)
  have he : Q*|wEnd| = M*B^2*(|wEnd| *|u|^(a+(1 : ℝ)/2)+|wEnd|^m*|u|^(-1 : ℝ)) := by
    have t : |u|^(-1 : ℝ)*|u|^(a+(3 : ℝ)/2) = |u|^(a+(1 : ℝ)/2) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    have heW : |wEnd| *|wEnd|^(m-1) = |wEnd|^m := by
      calc
        _ = |wEnd|^(1 : ℝ)*|wEnd|^(m-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hWe]; congr 1; ring
    dsimp only [Q]
    calc
      _ = M*B^2*(|wEnd| *(|u|^(-1 : ℝ)*|u|^(a+(3 : ℝ)/2))+
        (|wEnd| *|wEnd|^(m-1))*|u|^(-1 : ℝ)) := by ring
      _ = _ := by rw [t,heW]
  rw [he] at HI'
  have HI'' : |∫ z in wEnd..w, -(partialU D r (u,z)*partialV D φ (u,z))/(2*Real.sqrt (r (u,z)))| ≤
      M*B^2*(K+K^m)*|u|^(-(1 : ℝ)/2) := by
    have H := mul_le_mul_of_nonneg_left (add_le_add hGain1 hGain2) (by positivity : 0 ≤ M*B^2)
    nlinarith only [HI',H]
  have HY := strip2G_scalarSqrtCompanionIntegral hu hw hsol hrpos hp
  have HT := abs_add_le (Real.sqrt (r (u,wEnd))*partialU D φ (u,wEnd))
    (∫ z in wEnd..w, -(partialU D r (u,z)*partialV D φ (u,z))/(2*Real.sqrt (r (u,z))))
  have hY : |Real.sqrt (r (u,w))*partialU D φ (u,w)| ≤
      (C+M*B^2*(K+K^m))*|u|^(-(1 : ℝ)/2) := by
    rw [HY]
    nlinarith only [HT,hYdata u huI,HI'']
  have hs : 0 < Real.sqrt (r (u,w)) := Real.sqrt_pos.mpr (hrpos (u,w) hp)
  rw [abs_mul,abs_of_pos hs] at hY
  have hSQ := Real.sqrt_le_sqrt (hRadius (u,w) hp)
  rw [Real.sqrt_mul hB0] at hSQ
  have heU : |u|^(-(1 : ℝ)/2) = Real.sqrt |u| *|u|^(-1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU]
    norm_num
  rw [heU] at hY
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    Real.sqrt (r (u,w))*|partialU D φ (u,w)| ≤
        (C+M*B^2*(K+K^m))*(Real.sqrt |u| *|u|^(-1 : ℝ)) := hY
    _ ≤ (C+M*B^2*(K+K^m))*(Real.sqrt B*Real.sqrt (r (u,w))*|u|^(-1 : ℝ)) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RrChainD
