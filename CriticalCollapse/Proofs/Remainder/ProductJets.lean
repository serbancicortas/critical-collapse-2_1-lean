module

public import CriticalCollapse.Proofs.Remainder.Trans4

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285

/-- Graph node R1F-INIT, native-v part (REGION-I-FOURTH L296–301):
all four actual product jets on the transport region, hence on C.
The full TRANS4 theorem supplies its fourth scalar clause internally. -/
theorem r1fInit_native (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let δ := Strip294.r1fDeltaS
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ p ∈ R, p.2/p.1 ≤ 1-δ → ∀ k ≤ 3,
          |((partialV R)^[k] (fun q => Real.sqrt (r q)*partialV R φ q)) p| ≤
            C*|p.2|^(-(1/2:ℝ)-(k:ℝ)) := by
  intro U_F δ
  obtain ⟨hδ,hδ1,_⟩ := R1fo298.r1fStrip4_on_regionI Λ hΛ c hc₁ hc₂
  obtain ⟨Cx,hCx,HX⟩ := r1fTrans4 Λ hΛ c hc₁ hc₂
  obtain ⟨Ct,hCt,HT⟩ := r1fT Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cg,hCg,HG⟩ := Ri4293.r1fRi4c_garfinkleSize Λ hΛ c hc₁ hc₂
  refine ⟨8*(1+Ct)*(Cg+Cx),by positivity,?_⟩
  intro uIn huIn R Ω r φ hs hd p hp hx
  obtain ⟨hall,hcl,hpos⟩ := regionI_calculus hΛ hc₁ hc₂ huIn hs hd
  have hs4 := hall 4 (by norm_num)
  have hf4 : ContDiffOn ℝ 4 φ R := hs4.2.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r R := hs4.2.2.2.1.of_le (by norm_num)
  obtain ⟨hu,hv,hVU,_⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hpc : p.1 < p.2 := by
    have H := (div_le_iff_of_neg hu).mp hx
    nlinarith only [H,hu,hδ]
  obtain ⟨hR,_,_,_,hS⟩ := HT uIn huIn Ω r φ hs hd p hp hx
  obtain ⟨hf1,hf2,hf3,_⟩ := HG uIn huIn Ω r φ hs hd p hp
  have hf4B := (HX uIn huIn Ω r φ hs hd p hp hx).2
  let O := {q : ℝ × ℝ | q.1 < q.2}
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hroot : ContDiffOn ℝ 3 (fun q => Real.sqrt (r q)) (R ∩ O) :=
    (hr3.mono inter_subset_left).sqrt (fun q hq => (hpos q hq.1 hq.2).ne')
  have hg : ContDiffOn ℝ 3 (partialV R φ) (R ∩ O) :=
    (Calc.contDiffOn_partialV hs.2.1 hf4).mono inter_subset_left
  have hsB : ∀ i ≤ 3, |((partialV R)^[i] (fun q => Real.sqrt (r q))) p| ≤
      (1+Ct)*(|p.1|^((1/2:ℝ))*|p.2|^(-(i:ℝ))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      simp only [Function.iterate_zero_apply,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have H := Real.sqrt_le_sqrt hR.2
      simp only [Real.sqrt_eq_rpow] at H ⊢
      calc _ ≤ |p.1|^((1/2:ℝ)) := H
           _ ≤ (1+Ct)*|p.1|^(1/2:ℝ) := by nlinarith [Real.rpow_nonneg hU.le (1/2)]
    · have hsj : |((partialV R)^[i] (fun q => Real.sqrt (r q))) p| ≤
          Ct*(|p.1|^(-(1/2:ℝ))*|p.2|^(1-(i:ℝ))) := by
        have hi1 : 1 ≤ i := by omega
        interval_cases i <;> simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
        · simpa using hS.1
        · convert hS.2.1 using 1 <;> norm_num
        · convert hS.2.2 using 1 <;> norm_num
      have hw := scale_weight_compare hU hV hVU
        (a := -(1/2)) (b := 1-(i:ℝ)) (A := 1/2) (B := -(i:ℝ))
        (by norm_num) (by ring)
      exact hsj.trans ((mul_le_mul_of_nonneg_left hw hCt.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : Ct ≤ 1+Ct) (by positivity)))
  have hfB : ∀ i ≤ 3, |((partialV R)^[i] (partialV R φ)) p| ≤
      (Cg+Cx)*(|p.1|^(-(1/2:ℝ))*|p.2|^(-(1/2:ℝ)-(i:ℝ))) := by
    intro i hi
    interval_cases i <;> simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    · have H := hf1.trans (mul_le_mul_of_nonneg_right (show Cg ≤ Cg+Cx by linarith) (by positivity))
      simpa using H
    · have H := hf2.trans (mul_le_mul_of_nonneg_right (show Cg ≤ Cg+Cx by linarith) (by positivity))
      convert H using 1 <;> norm_num
    · have H := hf3.trans (mul_le_mul_of_nonneg_right (show Cg ≤ Cg+Cx by linarith) (by positivity))
      convert H using 1 <;> norm_num
    · have H := hf4B.trans (mul_le_mul_of_nonneg_right (show Cx ≤ Cg+Cx by linarith) (by positivity))
      convert H using 1 <;> norm_num [R,Function.iterate_succ_apply',Function.iterate_zero_apply]
  have H := weighted_leibniz_open hs.2.1 hO hroot hg ⟨hp,hpc⟩ hU hV hVU
    (a := 1/2) (b := 0) (c := -(1/2)) (d := -(1/2))
    (by positivity : 0 ≤ 1+Ct) (by positivity : 0 ≤ Cg+Cx)
    (fun i hi => by simpa only [zero_sub] using hsB i hi) hfB
  intro k hk
  simpa only [show (1/2:ℝ)+ -(1/2) = 0 by norm_num, Real.rpow_zero,one_mul,zero_add] using H k hk

end CriticalCollapse.Remainder
