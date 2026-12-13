module

public import CriticalCollapse.Proofs.Remainder.Trans4Source
public import CriticalCollapse.Proofs.Remainder.TransportIntegral
public import CriticalCollapse.Proofs.Remainder.TransportStart
public import CriticalCollapse.Proofs.Remainder.FourthExtraction

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285 MeasureTheory

/-- Graph node R1F-TRANS4 (REGION-I-FOURTH L278–290): both
the transported third jet of sqrt(r) phi_v and the fourth scalar
derivative on the actual Region I transport region. All predecessors
are discharged, and the constant depends only on c and |Λ|. -/
theorem r1fTrans4 (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let δ := Strip294.r1fDeltaS
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ p ∈ R, p.2/p.1 ≤ 1-δ →
          |((partialV R)^[3] (fun q => Real.sqrt (r q)*partialV R φ q)) p| ≤
            C*|p.2|^(-(7/2:ℝ)) ∧
          |((partialV R)^[4] φ) p| ≤ C*(|p.1|^(-(1/2:ℝ))*|p.2|^(-(7/2:ℝ))) := by
  intro U_F δ
  obtain ⟨hδ,hδ1,_⟩ := R1fo298.r1fStrip4_on_regionI Λ hΛ c hc₁ hc₂
  obtain ⟨Cq,hCq,HQ⟩ := r1fTrans4_source Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cs,hCs,HS⟩ := r1fTrans4_start Λ hΛ c hc₁ hc₂
  obtain ⟨Ct,hCt,HT⟩ := r1fT Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cg,hCg,HG⟩ := Ri4293.r1fRi4c_garfinkleSize Λ hΛ c hc₁ hc₂
  let CY := Cs+2*Cq
  let CF := (CY+7*Ct*Cg)*Ct
  have hCY : 0 < CY := by dsimp [CY]; positivity
  have hCF : 0 < CF := by dsimp [CF]; positivity
  refine ⟨CY+CF,by positivity,?_⟩
  intro uIn huIn R Ω r φ hs hd p hp hx
  obtain ⟨hall,hcl,hpos⟩ := regionI_calculus hΛ hc₁ hc₂ huIn hs hd
  have hs5 := hall 5 (by norm_num)
  have hr4 : ContDiffOn ℝ 4 r R := hs5.2.2.2.1.of_le (by norm_num)
  have hf4 : ContDiffOn ℝ 4 φ R := hs5.2.2.2.2.1.of_le (by norm_num)
  obtain ⟨hu,hv,hVU,_⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hK : 0 < R1fu287.r1fK c |Λ| := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  let a := p.2/(1-δ)
  obtain ⟨hua,hav,haratio,hseg⟩ := transport_segment (by linarith only [hc₁]) hK hδ hδ1 hp hv hx
  have ha : a < 0 := hav.trans hv
  have hamem := (hseg a ⟨hua,le_rfl⟩).1
  have htr := transport_offcentre hs5 hcl hpos hua hav
    (fun x hx => (hseg x hx).1)
  have hQc := transport_source_continuous hs.2.1 hr4 hf4 hpos hav
    (fun x hx => (hseg x hx).1)
  have hI := transport_integral_bound hua ha hV
    (by rw [abs_of_neg ha,abs_of_neg hv]; linarith only [hav]) hCq.le hQc
    (fun x hx => HQ uIn huIn Ω r φ hs hd (x,p.2) (hseg x hx).1 (hseg x hx).2)
  have hStart := HS uIn huIn Ω r φ hs hd (a,p.2) hamem haratio
  have hY : |((partialV R)^[3] (fun q => Real.sqrt (r q)*partialV R φ q)) p| ≤
      CY*|p.2|^(-(7/2:ℝ)) := by
    have heP : (p.1,p.2) = p := Prod.eta p
    rw [heP] at htr
    rw [htr]
    have H := abs_add_le
      (((partialV R)^[3] (fun q => Real.sqrt (r q)*partialV R φ q)) (a,p.2))
      (∫ x in p.1..a, ((partialV R)^[3]
        (fun q => partialV R r q*partialU R φ q/(2*Real.sqrt (r q)))) (x,p.2))
    dsimp only [CY]
    linarith only [H,hStart,hI]
  obtain ⟨_,_,_,hZ,hS⟩ := HT uIn huIn Ω r φ hs hd p hp hx
  obtain ⟨hf1,hf2,hf3,_⟩ := HG uIn huIn Ω r φ hs hd p hp
  have hpc : p.1 < p.2 := lt_of_le_of_lt hua hav
  let O := {q : ℝ × ℝ | q.1 < q.2}
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hroot : ContDiffOn ℝ 3 (fun q => Real.sqrt (r q)) (R ∩ O) :=
    ((hr4.of_le (by norm_num)).mono inter_subset_left).sqrt
      (fun q hq => (hpos q hq.1 hq.2).ne')
  have hg : ContDiffOn ℝ 3 (partialV R φ) (R ∩ O) :=
    (Calc.contDiffOn_partialV hs.2.1 hf4).mono inter_subset_left
  have hprod := leib3_open hs.2.1 hO hroot hg ⟨hp,hpc⟩
  have hFourth := fourth_extraction_scale hU hV hVU hCt.le hCg.le hCY.le
    (Real.sqrt_pos.mpr (hpos p hp hpc)) hY hZ.1 hS.1 hS.2.1 hS.2.2 hf1 hf2 hf3 hprod
  refine ⟨hY.trans (mul_le_mul_of_nonneg_right (show CY ≤ CY+CF by linarith) (by positivity)),?_⟩
  exact hFourth.trans (mul_le_mul_of_nonneg_right
    (show CF ≤ CY+CF by linarith) (by positivity))

end CriticalCollapse.Remainder
