module

public import CriticalCollapse.Proofs.Remainder.TransportCalculus

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285

/-- R1F-TRANS4 / R1F-INIT localization of the weighted product
rule: only regularity on the open positive-radius portion is required. -/
theorem weighted_leibniz_open {D O : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (hO : IsOpen O)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D ∩ O)) (hg : ContDiffOn ℝ 3 g (D ∩ O))
    {p : ℝ × ℝ} (hp : p ∈ D ∩ O) {U V A B a b c d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ i ≤ 3, |((partialV D)^[i] f) p| ≤ A*(U^a*V^(b-(i:ℝ))))
    (hG : ∀ i ≤ 3, |((partialV D)^[i] g) p| ≤ B*(U^c*V^(d-(i:ℝ)))) :
    ∀ i ≤ 3, |((partialV D)^[i] (fun q => f q*g q)) p| ≤
      8*A*B*(U^(a+c)*V^(b+d-(i:ℝ))) := by
  have H := weighted_leibniz (hD.inter hO) hf hg hp hU hV hVU hA hB
    (fun i hi => by rw [Ria279.iteratedV_inter_open6 hO f i hp]; exact hF i hi)
    (fun i hi => by rw [Ria279.iteratedV_inter_open6 hO g i hp]; exact hG i hi)
  intro i hi
  rw [← Ria279.iteratedV_inter_open6 hO _ i hp]
  exact H i hi

/-- R1F-TRANS4 (REGION-I-FOURTH L288): the start value at the
literal centre-strip edge, from the full landed STRIP4 theorem. -/
theorem r1fTrans4_start (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let δ := Strip294.r1fDeltaS
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ p ∈ R, p.2/p.1 = 1-δ →
          |((partialV R)^[3] (fun q => Real.sqrt (r q)*partialV R φ q)) p| ≤
            C*|p.2|^(-(7/2:ℝ)) := by
  intro U_F δ
  obtain ⟨hδ,hδ1,hCs,HS⟩ := R1fo298.r1fStrip4_on_regionI Λ hΛ c hc₁ hc₂
  obtain ⟨Ct,hCt,HT⟩ := r1fT Λ hΛ c hc₁ hc₂ δ hδ hδ1
  let Cs := Loc4Thm171.mainC4 1536
  refine ⟨8*(2+Ct)*Cs,by positivity,?_⟩
  intro uIn huIn R Ω r φ hs hd p hp hx
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have hs4 := (Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2
    hmem.2.2.2.1 hs hd).1 4 (by norm_num)
  have hf4 : ContDiffOn ℝ 4 φ R := hs4.2.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r R := hs4.2.2.2.1.of_le (by norm_num)
  obtain ⟨hu,hv,hVU,_⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hpc : p.1 < p.2 := by
    have H := (div_eq_iff hu.ne).mp hx
    nlinarith only [H,hu,hδ]
  have hUV : |p.1| ≤ 2*|p.2| := by
    have H := (div_eq_iff hu.ne).mp hx
    rw [abs_of_neg hu,abs_of_neg hv]
    nlinarith only [H,hu,hδ1]
  obtain ⟨hR,_,_,_,hS⟩ := HT uIn huIn Ω r φ hs hd p hp hx.le
  have hsφ := (HS uIn huIn Ω r φ hs hd p hp hx.ge).1
  let O := {q : ℝ × ℝ | q.1 < q.2}
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hpos : ∀ q ∈ R ∩ O, 0 < r q := by
    intro q hq
    exact lt_of_le_of_ne (hd.1 q hq.1).1 (fun he => hq.2.ne ((hd.1 q hq.1).2.mp he.symm))
  have hroot : ContDiffOn ℝ 3 (fun q => Real.sqrt (r q)) (R ∩ O) :=
    (hr3.mono inter_subset_left).sqrt (fun q hq => (hpos q hq).ne')
  have hg : ContDiffOn ℝ 3 (partialV R φ) (R ∩ O) :=
    (Calc.contDiffOn_partialV hs.2.1 hf4).mono inter_subset_left
  have hsB : ∀ i ≤ 3, |((partialV R)^[i] (fun q => Real.sqrt (r q))) p| ≤
      (2+Ct)*(|p.2|^(0:ℝ)*|p.2|^((1/2:ℝ)-(i:ℝ))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      simp only [Function.iterate_zero_apply,Nat.cast_zero,sub_zero,Real.rpow_zero,one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq := Real.sq_sqrt (hpos p ⟨hp,hpc⟩).le
      have hvSq := Real.sq_sqrt hV.le
      have hh : Real.sqrt (r p) ≤ 2*Real.sqrt |p.2| := by
        nlinarith [Real.sqrt_nonneg (r p),Real.sqrt_nonneg |p.2|,hR.2,hUV]
      simp only [Real.sqrt_eq_rpow] at hh ⊢
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 2+Ct) (by positivity))
    · have hsj : |((partialV R)^[i] (fun q => Real.sqrt (r q))) p| ≤
          Ct*(|p.1|^(-(1/2:ℝ))*|p.2|^(1-(i:ℝ))) := by
        have hi1 : 1 ≤ i := by omega
        interval_cases i <;> simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
        · simpa using hS.1
        · convert hS.2.1 using 1 <;> norm_num
        · convert hS.2.2 using 1 <;> norm_num
      have hw := scale_weight_compare hU hV hVU
        (a := -(1/2)) (b := 1-(i:ℝ)) (A := 0) (B := (1/2)-(i:ℝ))
        (by norm_num) (by ring)
      simp only [Real.rpow_zero,one_mul] at hw ⊢
      exact hsj.trans ((mul_le_mul_of_nonneg_left hw hCt.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : Ct ≤ 2+Ct)
          (Real.rpow_nonneg (abs_nonneg p.2) _)))
  have hfB : ∀ i ≤ 3, |((partialV R)^[i] (partialV R φ)) p| ≤
      Cs*(|p.2|^(0:ℝ)*|p.2|^(-1-(i:ℝ))) := by
    intro i hi
    have hh := hsφ (i+1) (by omega) (by omega) (fun _ => 1)
    rw [Loc4D3.fieldPartial_t hs.2.1 (i+1) (hf4.of_le (by exact_mod_cast (show i+1 ≤ 4 by omega))) hp] at hh
    rw [Function.iterate_succ_apply] at hh
    rw [← Real.rpow_intCast] at hh
    have he : ((-(i+1:ℕ):ℤ):ℝ) = -1-(i:ℝ) := by push_cast; ring
    rw [he] at hh
    simp only [Real.rpow_zero,one_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hV hVU (by linarith [show (0:ℝ) ≤ (i:ℝ) from Nat.cast_nonneg i] : -1-(i:ℝ) ≤ 0)) hCs.le)
  have H := weighted_leibniz_open hs.2.1 hO hroot hg ⟨hp,hpc⟩ hV hV le_rfl
    (by positivity : 0 ≤ 2+Ct) hCs.le hsB hfB 3 (by norm_num)
  simpa only [zero_add,Real.rpow_zero,one_mul,Nat.cast_ofNat,
    show (1/2:ℝ)+ -1-3 = -(7/2) by norm_num] using H

end CriticalCollapse.Remainder
