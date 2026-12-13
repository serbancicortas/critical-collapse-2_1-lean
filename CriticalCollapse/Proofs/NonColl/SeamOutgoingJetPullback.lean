module

public import CriticalCollapse.Proofs.DoubleNull.Diffeo

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The true within-domain outgoing jets of a pulled-back field satisfy
the cubic chain rule. The incoming mixed first jet and its outgoing
derivative use the same Jacobian. Multiplying the field by that
Jacobian gives the second-order metric lapse conversion. -/
theorem seamC3S1_outgoingJetPullback
    {S T : Set (ℝ × ℝ)} {J : Set ℝ} {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hJ : UniqueDiffOn ℝ J) (hg : ContDiffOn ℝ 3 g J)
    (hV : MapsTo Prod.snd S J) (hf : ContDiffOn ℝ 3 f T) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    let j := derivWithin g J
    let j₁ := derivWithin j J
    let j₂ := derivWithin j₁ J
    let v := partialV S
    let V := partialV T
    let u := partialU S
    let U := partialU T
    let fP := f ∘ F
    let oP := fun p => j p.2 * fP p
    MapsTo F S T → ∀ p ∈ S,
      u fP p = U f (F p) ∧ v fP p = j p.2 * V f (F p) ∧
      v (v fP) p = j p.2^2 * V (V f) (F p) + j₁ p.2 * V f (F p) ∧
      v (v (v fP)) p = j p.2^3 * V (V (V f)) (F p) +
        3*j p.2*j₁ p.2 * V (V f) (F p) + j₂ p.2 * V f (F p) ∧
      u (v fP) p = j p.2 * U (V f) (F p) ∧
      v (u (v fP)) p = j p.2^2 * V (U (V f)) (F p) + j₁ p.2 * U (V f) (F p) ∧
      v oP p = j p.2^2 * V f (F p) + j₁ p.2 * f (F p) ∧
      v (v oP) p = j p.2^3 * V (V f) (F p) +
        3*j p.2*j₁ p.2 * V f (F p) + j₂ p.2 * f (F p) := by
  intro F j j₁ j₂ v V u U fP oP hF
  dsimp only [v,u]
  have hg₁ : ContDiffOn ℝ 1 g J := hg.of_le (by norm_num)
  have hj : ContDiffOn ℝ 2 j J := hg.derivWithin hJ (by norm_num)
  have hj₁ : ContDiffOn ℝ 1 j₁ J := hj.derivWithin hJ (by norm_num)
  have hjLow : ContDiffOn ℝ 1 j J := hj.of_le (by norm_num)
  let jSq := fun w => j w*j w
  have hjSq : ContDiffOn ℝ 1 jSq J := hjLow.mul hjLow
  have hjSq' (w : ℝ) (hw : w ∈ J) : derivWithin jSq J w = 2*j w*j₁ w := by
    have h := hjLow.differentiableOn (by norm_num) w hw
    change derivWithin (fun z => j z*j z) J w = _
    rw [derivWithin_fun_mul h h]
    change j₁ w*j w+j w*j₁ w = _
    ring
  have hfV : ContDiffOn ℝ 2 (V f) T := contDiffOn_partialV hf hT
  have hfVV : ContDiffOn ℝ 1 (V (V f)) T := contDiffOn_partialV hfV hT
  have hfUV : ContDiffOn ℝ 1 (U (V f)) T := contDiffOn_partialU hfV hT
  have hfVLow : ContDiffOn ℝ 1 (V f) T := hfV.of_le (by norm_num)
  have hfLow : ContDiffOn ℝ 1 f T := hf.of_le (by norm_num)
  have hChart : ContDiffOn ℝ 1 F S :=
    contDiffOn_fst.prodMk (hg₁.comp contDiffOn_snd hV)
  have weightedCD {a : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
      (ha : ContDiffOn ℝ 1 a J) (hG : ContDiffOn ℝ 1 G T) :
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a p.2 * G (F p)) S :=
    (ha.comp contDiffOn_snd hV).mul (hG.comp hChart hF)
  have chain {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ 1 G T)
      (p : ℝ × ℝ) (hp : p ∈ S) :
      partialU S (G ∘ F) p = U G (F p) ∧ partialV S (G ∘ F) p = j p.2 * V G (F p) := by
    have h := partial_comp_reparam (hS p hp) (mapsTo_univ Prod.fst S) hV hF
      ((hasDerivAt_id p.1).hasDerivWithinAt (s := univ))
      (hg₁.differentiableOn (by norm_num) _ (hV hp)).hasDerivWithinAt
      (hG.differentiableOn (by norm_num) _ (hF hp))
    simpa only [one_mul,id_eq,F,j,U,V,Function.comp_def] using h
  have weight {a : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
      (ha : ContDiffOn ℝ 1 a J) (hG : ContDiffOn ℝ 1 G T)
      (p : ℝ × ℝ) (hp : p ∈ S) :
      partialU S (fun q => a q.2 * G (F q)) p = a p.2 * U G (F p) ∧
      partialV S (fun q => a q.2 * G (F q)) p =
        derivWithin a J p.2 * G (F p) + a p.2 * (j p.2 * V G (F p)) := by
    have haD := ha.differentiableOn (by norm_num) _ (hV hp)
    have hA : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => a q.2) S p :=
      (ha.comp contDiffOn_snd hV).differentiableOn (by norm_num) p hp
    have hG' : DifferentiableWithinAt ℝ (fun q => G (F q)) S p :=
      (hG.comp hChart hF).differentiableOn (by norm_num) p hp
    obtain ⟨hGu,hGv⟩ := chain hG p hp
    change partialU S (fun q => G (F q)) p = _ at hGu
    change partialV S (fun q => G (F q)) p = _ at hGv
    have hParts := partialV_comp_snd (hS p hp) hV haD.hasDerivWithinAt
    constructor
    · rw [partialU_mul (hS p hp) hA hG',hParts.1,hGu,zero_mul,zero_add]
    · rw [partialV_mul (hS p hp) hA hG',hParts.2,hGv]
  have hFirst : EqOn (partialV S fP) (fun q => j q.2 * V f (F q)) S :=
    fun p hp => (chain hfLow p hp).2
  have hSecond : EqOn (partialV S (partialV S fP))
      (fun q => jSq q.2 * V (V f) (F q) + j₁ q.2 * V f (F q)) S := by
    intro p hp
    rw [partialV_congr hFirst hp,(weight hjLow hfVLow p hp).2]
    dsimp only [jSq,j₁]
    ring
  have hMixed : EqOn (partialU S (partialV S fP)) (fun q => j q.2 * U (V f) (F q)) S := by
    intro p hp
    rw [partialU_congr hFirst hp,(weight hjLow hfVLow p hp).1]
  have hLapse : EqOn (partialV S oP) (fun q => jSq q.2 * V f (F q) + j₁ q.2 * f (F q)) S := by
    intro p hp
    change partialV S (fun q => j q.2 * f (F q)) p = _
    rw [(weight hjLow hfLow p hp).2]
    dsimp only [jSq,j₁]
    ring
  have sumWeight {G₁ G₂ : ℝ × ℝ → ℝ}
      (h₁ : ContDiffOn ℝ 1 G₁ T) (h₂ : ContDiffOn ℝ 1 G₂ T)
      (p : ℝ × ℝ) (hp : p ∈ S) :
      partialV S (fun q => jSq q.2 * G₂ (F q) + j₁ q.2 * G₁ (F q)) p =
        j p.2^3 * V G₂ (F p) + 2*j p.2*j₁ p.2 * G₂ (F p) +
          j p.2*j₁ p.2 * V G₁ (F p) + j₂ p.2 * G₁ (F p) := by
    rw [partialV_add (hS p hp)
      ((weightedCD hjSq h₂).differentiableOn (by norm_num) p hp)
      ((weightedCD hj₁ h₁).differentiableOn (by norm_num) p hp),
      (weight hjSq h₂ p hp).2,(weight hj₁ h₁ p hp).2,hjSq' _ (hV hp)]
    dsimp only [jSq,j₂]
    ring
  intro p hp
  refine ⟨(chain hfLow p hp).1,hFirst hp,?_,?_,hMixed hp,?_,?_,?_⟩
  · simpa only [jSq,pow_two] using hSecond hp
  · rw [partialV_congr hSecond hp, sumWeight hfVLow hfVV p hp]
    ring
  · rw [partialV_congr hMixed hp,(weight hjLow hfUV p hp).2]
    dsimp only [j₁]
    ring
  · simpa only [jSq,pow_two] using hLapse hp
  · rw [partialV_congr hLapse hp,sumWeight hfLow hfVLow p hp]
    ring

end CriticalCollapse.NonColl
