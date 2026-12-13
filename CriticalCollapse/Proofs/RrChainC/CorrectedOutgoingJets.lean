module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set DoubleNull

private theorem expAnomalyPartial {B : Set (ℝ × ℝ)} {J : Set ℝ}
    {H : ℝ → ℝ} (hB : UniqueDiffOn ℝ B)
    (hMap : MapsTo Prod.snd B J) (hH : ContDiffOn ℝ 1 H J)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    partialV B (fun q => Real.exp (-H q.2)) p =
      -Real.exp (-H p.2)*derivWithin H J p.2 := by
  have h := ((hH.differentiableOn (by norm_num) _ (hMap hp)).hasDerivWithinAt.neg.exp)
  have hd := h.hasFDerivWithinAt.comp p
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := B) (p := p)) hMap
  change HasFDerivWithinAt (fun q => Real.exp (-H q.2)) _ B p at hd
  rw [partialV_eq_of_hasFDerivWithinAt hd (hB p hp)]
  simp [mul_neg, neg_mul]

/-- RR-64-B2-SEAM and RR-F1-CH (C23 §5.5 and T5). The first three
outgoing derivatives in each smooth side chart have the literal
chain-rule pullbacks on the physical side domain. -/
theorem rr64b2Seam_correctedOutgoingJets
    {B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi H : ℝ → ℝ} {f fHat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hB : UniqueDiffOn ℝ B) (hH : ContDiffOn ℝ 2 H J)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hf : ContDiffOn ℝ 3 f B)
    (hData : ∀ p ∈ B, fHat (p.1,F p.2) = f p)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let g := Real.exp (-H p.2)
    let j := derivWithin H J p.2
    let k := derivWithin (derivWithin H J) J p.2
    let f₁ := partialV B f
    let f₂ := partialV B f₁
    let f₃ := partialV B f₂
    partialV D fHat (p.1,F p.2) = g*f₁ p ∧
    partialV D (partialV D fHat) (p.1,F p.2) = g^2*(f₂ p-j*f₁ p) ∧
    partialV D (partialV D (partialV D fHat)) (p.1,F p.2) =
      g^3*(f₃ p-3*j*f₂ p+(2*j^2-k)*f₁ p) := by
  let g := fun v => Real.exp (-H v)
  let j := derivWithin H J
  let k := derivWithin j J
  let G := fun p : ℝ × ℝ => g p.2
  let E := fun p : ℝ × ℝ => j p.2
  let f₁ := partialV B f
  let f₂ := partialV B f₁
  let f₃ := partialV B f₂
  let fHat₁ := partialV D fHat
  let fHat₂ := partialV D fHat₁
  let fHat₃ := partialV D fHat₂
  change fHat₁ (p.1,F p.2) = G p*f₁ p ∧
    fHat₂ (p.1,F p.2) = (G p)^2*(f₂ p-E p*f₁ p) ∧
    fHat₃ (p.1,F p.2) = (G p)^3*(f₃ p-3*E p*f₂ p+(2*(E p)^2-k p.2)*f₁ p)
  have hMap : MapsTo Prod.snd B J := fun q hq => (C.sub hq).2
  have hG : ContDiffOn ℝ 1 G B :=
    (hH.neg.exp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp contDiffOn_snd hMap
  have hJ : ContDiffOn ℝ 1 j J := hH.derivWithin C.hg.uniqueDiffOn (by norm_num)
  have hE : ContDiffOn ℝ 1 E B := hJ.comp contDiffOn_snd hMap
  have h₁ : ContDiffOn ℝ 2 f₁ B := contDiffOn_partialV hf hB
  have h₂ : ContDiffOn ℝ 1 f₂ B := contDiffOn_partialV h₁ hB
  have hV {a aHat : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a B)
      (hValue : ∀ q ∈ B, aHat (q.1,F q.2) = a q) (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV D aHat (q.1,F q.2) = G q*partialV B a q := by
    have hd := (partials_r_of_reparam (k := 3) C (by norm_num) hB ha hValue hq).2
    have hInv := C.hg.derivWithin_inv_mul (by norm_num) (hMap hq)
    rw [hJac _ (hMap hq)] at hInv
    have hFactor : derivWithin Fi K (F q.2) = g q.2 := by
      dsimp only [g]
      rw [Real.exp_neg,← one_div]
      exact (eq_div_iff (Real.exp_ne_zero _)).2 hInv
    simpa only [id_eq,hFactor] using hd
  have hGv (q : ℝ × ℝ) (hq : q ∈ B) : partialV B G q = -G q*E q :=
    expAnomalyPartial hB hMap (hH.of_le (by norm_num)) hq
  have hEv (q : ℝ × ℝ) (hq : q ∈ B) : partialV B E q = k q.2 := by
    have hd := (hJ.differentiableOn (by norm_num) _ (hMap hq)).hasDerivWithinAt.hasFDerivWithinAt.comp q
      (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := B) (p := q)) hMap
    change HasFDerivWithinAt E _ B q at hd
    rw [partialV_eq_of_hasFDerivWithinAt hd (hB q hq)]
    simp [k]
  have hFirst : ∀ q ∈ B, fHat₁ (q.1,F q.2) = G q*f₁ q :=
    hV (hf.of_le (by norm_num)) hData
  have hSecond : ∀ q ∈ B, fHat₂ (q.1,F q.2) = (G q)^2*(f₂ q-E q*f₁ q) := by
    intro q hq
    change partialV D fHat₁ (q.1,F q.2) = _
    rw [hV (hG.mul (h₁.of_le (by norm_num))) hFirst q hq]
    rw [partialV_mul (hB q hq) (hG.differentiableOn (by norm_num) _ hq)
      (h₁.differentiableOn (by norm_num) _ hq), hGv q hq]
    change G q * (-G q * E q * f₁ q + G q * f₂ q) = _
    ring
  have hBase := h₂.sub (hE.mul (h₁.of_le (by norm_num)))
  have hGsq : ContDiffOn ℝ 1 (fun q => G q*G q) B := hG.mul hG
  have hSecond' : ∀ q ∈ B, fHat₂ (q.1,F q.2) = (G q*G q)*(f₂ q-E q*f₁ q) := by
    intro q hq
    simpa only [pow_two] using hSecond q hq
  refine ⟨hFirst p hp,hSecond p hp,?_⟩
  change partialV D fHat₂ (p.1,F p.2) = _
  rw [hV (hGsq.mul hBase) hSecond' p hp]
  rw [partialV_mul (hB p hp) (hGsq.differentiableOn (by norm_num) _ hp)
      (hBase.differentiableOn (by norm_num) _ hp),
    partialV_mul (hB p hp) (hG.differentiableOn (by norm_num) _ hp)
      (hG.differentiableOn (by norm_num) _ hp),
    partialV_sub (hB p hp) (h₂.differentiableOn (by norm_num) _ hp)
      ((hE.mul (h₁.of_le (by norm_num))).differentiableOn (by norm_num) _ hp),
    partialV_mul (hB p hp) (hE.differentiableOn (by norm_num) _ hp)
      (h₁.differentiableOn (by norm_num) _ hp), hGv p hp, hEv p hp]
  change G p*((-G p*E p*G p + G p*(-G p*E p))*(f₂ p-E p*f₁ p) +
    G p*G p*(f₃ p-(k p.2*f₁ p+E p*f₂ p))) = _
  ring

private theorem outgoingRestriction {E B : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hSub : B ⊆ E) (hE : UniqueDiffOn ℝ E) (hB : UniqueDiffOn ℝ B)
    (hf : ContDiffOn ℝ 3 f E) :
    EqOn (partialV B f) (partialV E f) B ∧
      EqOn (partialV B (partialV B f)) (partialV E (partialV E f)) B ∧
      EqOn (partialV B (partialV B (partialV B f)))
        (partialV E (partialV E (partialV E f))) B := by
  have h₁ : ContDiffOn ℝ 2 (partialV E f) E := contDiffOn_partialV hf hE
  have h₂ : ContDiffOn ℝ 1 (partialV E (partialV E f)) E := contDiffOn_partialV h₁ hE
  have hEq₁ : EqOn (partialV B f) (partialV E f) B := fun q hq =>
    Model2.partialV_subset hSub hB hq (hf.differentiableOn (by norm_num) _ (hSub hq))
  have hEq₂ : EqOn (partialV B (partialV B f)) (partialV E (partialV E f)) B := by
    intro q hq
    rw [partialV_congr hEq₁ hq]
    exact Model2.partialV_subset hSub hB hq (h₁.differentiableOn (by norm_num) _ (hSub hq))
  refine ⟨hEq₁,hEq₂,?_⟩
  intro q hq
  rw [partialV_congr hEq₂ hq]
  exact Model2.partialV_subset hSub hB hq (h₂.differentiableOn (by norm_num) _ (hSub hq))

/-- RR-64-B2-SEAM (C23 §5.5(i)–(ii)). The second and third outgoing
radius or scalar derivatives have joint traces on each smooth side,
including at an endpoint of the matching curve. The physical field is
the same throughout the full strip. -/
theorem rr64b2Seam_outgoingJointTraces
    {E B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi H : ℝ → ℝ} {f fHat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hE : UniqueDiffOn ℝ E) (hB : UniqueDiffOn ℝ B)
    (hH : ContDiffOn ℝ 2 H J)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hf : ContDiffOn ℝ 3 f E)
    (hData : ∀ q ∈ B, fHat (q.1,F q.2) = f q)
    {p : ℝ × ℝ} (hp : p ∈ E) (hpJ : p.2 ∈ J) :
    let g := Real.exp (-H p.2)
    let j := derivWithin H J p.2
    let k := derivWithin (derivWithin H J) J p.2
    let f₁ := partialV E f
    let f₂ := partialV E f₁
    let f₃ := partialV E f₂
    Filter.Tendsto (fun q : ℝ × ℝ => partialV D (partialV D fHat) (q.1,F q.2))
      (nhdsWithin p B) (nhds (g^2*(f₂ p-j*f₁ p))) ∧
    Filter.Tendsto (fun q : ℝ × ℝ => partialV D (partialV D (partialV D fHat)) (q.1,F q.2))
      (nhdsWithin p B) (nhds (g^3*(f₃ p-3*j*f₂ p+(2*j^2-k)*f₁ p))) := by
  intro g j k f₁ f₂ f₃
  have hMap : MapsTo Prod.snd B J := fun q hq => (C.sub hq).2
  have hProj : Filter.Tendsto Prod.snd (nhdsWithin p B) (nhdsWithin p.2 J) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin hMap
  have hG := (hH.neg.exp.continuousOn p.2 hpJ).tendsto.comp hProj
  have hH₁ : ContDiffOn ℝ 1 (derivWithin H J) J :=
    hH.derivWithin C.hg.uniqueDiffOn (by norm_num)
  have hJ := (hH₁.continuousOn p.2 hpJ).tendsto.comp hProj
  have hK := ((hH₁.continuousOn_derivWithin C.hg.uniqueDiffOn (by norm_num)) p.2 hpJ).tendsto.comp hProj
  have h₁ : ContDiffOn ℝ 2 f₁ E := contDiffOn_partialV hf hE
  have h₂ : ContDiffOn ℝ 1 f₂ E := contDiffOn_partialV h₁ hE
  have h₃ : ContDiffOn ℝ 0 f₃ E := contDiffOn_partialV h₂ hE
  have t₁ := ((h₁.continuousOn p hp).mono hSub).tendsto
  have t₂ := ((h₂.continuousOn p hp).mono hSub).tendsto
  have t₃ := ((h₃.continuousOn p hp).mono hSub).tendsto
  obtain ⟨hEq₁,hEq₂,hEq₃⟩ := outgoingRestriction hSub hE hB hf
  have hCalc (q : ℝ × ℝ) (hq : q ∈ B) :=
    rr64b2Seam_correctedOutgoingJets C hB hH hJac (hf.mono hSub) hData hq
  refine ⟨?_,?_⟩
  · apply ((hG.pow 2).mul (t₂.sub (hJ.mul t₁))).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    have he := (hCalc q hq).2.1
    rw [hEq₁ hq,hEq₂ hq] at he
    exact he.symm
  · apply ((hG.pow 3).mul ((t₃.sub ((tendsto_const_nhds.mul hJ).mul t₂)).add
      (((tendsto_const_nhds.mul (hJ.pow 2)).sub hK).mul t₁))).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    have he := (hCalc q hq).2.2
    rw [hEq₁ hq,hEq₂ hq,hEq₃ hq] at he
    exact he.symm

/-- RR-64-B2-SEAM (C23 §5.5(ii)). The normalized logarithmic
lapse has a joint second outgoing trace on each smooth side. Its
contribution from the second anomaly derivative has a negative sign. -/
theorem rr64b2Seam_lapseSecondJointTrace
    {E B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi H : ℝ → ℝ} {L LHat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hE : UniqueDiffOn ℝ E) (hB : UniqueDiffOn ℝ B)
    (hH : ContDiffOn ℝ 3 H J)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hL : ContDiffOn ℝ 3 L E)
    (hData : ∀ q ∈ B, LHat (q.1,F q.2) = L q - H q.2)
    {p : ℝ × ℝ} (hp : p ∈ E) (hpJ : p.2 ∈ J) :
    let g := Real.exp (-H p.2)
    let j := derivWithin H J p.2
    let k := derivWithin (derivWithin H J) J p.2
    let L₁ := partialV E L
    let L₂ := partialV E L₁
    Filter.Tendsto (fun q : ℝ × ℝ => partialV D (partialV D LHat) (q.1,F q.2))
      (nhdsWithin p B) (nhds (g^2*(L₂ p-k-j*(L₁ p-j)))) := by
  intro g j k L₁ L₂
  let A := fun q : ℝ × ℝ => H q.2
  let A₁ := fun q : ℝ × ℝ => derivWithin H J q.2
  let A₂ := fun q : ℝ × ℝ => derivWithin (derivWithin H J) J q.2
  have hMap : MapsTo Prod.snd B J := fun q hq => (C.sub hq).2
  have hProj : Filter.Tendsto Prod.snd (nhdsWithin p B) (nhdsWithin p.2 J) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin hMap
  have hG := (hH.neg.exp.continuousOn p.2 hpJ).tendsto.comp hProj
  have hH₁ : ContDiffOn ℝ 2 (derivWithin H J) J :=
    hH.derivWithin C.hg.uniqueDiffOn (by norm_num)
  have hJ := (hH₁.continuousOn p.2 hpJ).tendsto.comp hProj
  have hK := ((hH₁.continuousOn_derivWithin C.hg.uniqueDiffOn (by norm_num)) p.2 hpJ).tendsto.comp hProj
  have h₁ : ContDiffOn ℝ 2 L₁ E := contDiffOn_partialV hL hE
  have h₂ : ContDiffOn ℝ 1 L₂ E := contDiffOn_partialV h₁ hE
  have t₁ := ((h₁.continuousOn p hp).mono hSub).tendsto
  have t₂ := ((h₂.continuousOn p hp).mono hSub).tendsto
  obtain ⟨hEq₁,hEq₂,_⟩ := outgoingRestriction hSub hE hB hL
  have hA : ContDiffOn ℝ 3 A B := hH.comp contDiffOn_snd hMap
  have hA₁ : ContDiffOn ℝ 2 A₁ B := hH₁.comp contDiffOn_snd hMap
  have derivativeSnd {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a J)
      {q : ℝ × ℝ} (hq : q ∈ B) :
      partialV B (fun z : ℝ × ℝ => a z.2) q = derivWithin a J q.2 := by
    have hd := (ha.differentiableOn (by norm_num) _ (hMap hq)).hasDerivWithinAt.hasFDerivWithinAt.comp q
      (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := B) (p := q)) hMap
    change HasFDerivWithinAt (fun z => a z.2) _ B q at hd
    rw [partialV_eq_of_hasFDerivWithinAt hd (hB q hq)]
    simp
  have hFirst : EqOn (partialV B (fun z => L z-A z)) (fun q => partialV B L q-A₁ q) B := by
    intro q hq
    rw [partialV_sub (hB q hq) ((hL.mono hSub).differentiableOn (by norm_num) _ hq)
      (hA.differentiableOn (by norm_num) _ hq),
      derivativeSnd (hH.of_le (by norm_num)) hq]
  have hSide₁ : ContDiffOn ℝ 2 (partialV B L) B := contDiffOn_partialV (hL.mono hSub) hB
  have hSecond (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV B (partialV B (fun z => L z-A z)) q = L₂ q-A₂ q := by
    rw [partialV_congr hFirst hq,
      partialV_sub (hB q hq) (hSide₁.differentiableOn (by norm_num) _ hq)
        (hA₁.differentiableOn (by norm_num) _ hq),
      hEq₂ hq, derivativeSnd (hH₁.of_le (by norm_num)) hq]
  apply ((hG.pow 2).mul ((t₂.sub hK).sub (hJ.mul (t₁.sub hJ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have he := (rr64b2Seam_correctedOutgoingJets C hB (hH.of_le (by norm_num)) hJac
    ((hL.mono hSub).sub hA) hData hq).2.1
  simp only [hSecond q hq,hFirst hq,hEq₁ hq] at he
  exact he.symm

end CriticalCollapse.RrChainC
