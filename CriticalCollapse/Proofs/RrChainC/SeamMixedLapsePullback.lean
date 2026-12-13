module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set DoubleNull

private theorem outgoingScalePartials {B : Set (ℝ × ℝ)} {J : Set ℝ}
    {h : ℝ → ℝ} (hB : UniqueDiffOn ℝ B) (hJ : MapsTo Prod.snd B J)
    {p : ℝ × ℝ} (hp : p ∈ B) (hh : DifferentiableWithinAt ℝ h J p.2) :
    partialU B (h ∘ Prod.snd) p = 0 ∧
    partialV B (h ∘ Prod.snd) p = derivWithin h J p.2 := by
  have hd := hh.hasDerivWithinAt.hasFDerivWithinAt.comp p
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := B) (p := p)) hJ
  rw [partialU_eq_of_hasFDerivWithinAt hd (hB p hp),
    partialV_eq_of_hasFDerivWithinAt hd (hB p hp)]
  simp

/-- RR-64-B2-SEAM (C23 §5.5). The mixed lapse jet in the corrected chart
pulls back to the second corrected outgoing derivative of the physical
incoming lapse jet. It contains only the first anomaly derivative,
which has the same limit at the seam from both sides. -/
theorem rr64b2Seam_mixedLapseNormalized
    {B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi H : ℝ → ℝ} {L Lhat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hB : UniqueDiffOn ℝ B) (hH : ContDiffOn ℝ 1 H J)
    (hL : ContDiffOn ℝ 3 L B)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hLhat : ∀ p ∈ B, Lhat (p.1,F p.2) = L p-H p.2)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    partialV D (partialV D (partialU D Lhat)) (p.1,F p.2) =
      Real.exp (-H p.2)^2 *
        (partialV B (partialV B (partialU B L)) p -
          derivWithin H J p.2 * partialV B (partialU B L) p) := by
  have hMap : MapsTo Prod.snd B J := fun q hq => (C.sub hq).2
  have hHcomp : ContDiffOn ℝ 1 (H ∘ Prod.snd) B :=
    hH.comp contDiffOn_snd hMap
  have hU q (hq : q ∈ B) :
      partialU D Lhat (q.1,F q.2) = partialU B L q := by
    have hL₁ : ContDiffOn ℝ 1 L B := hL.of_le (by norm_num)
    have hd := (partials_r_of_reparam (k := 3) C (by norm_num) hB (hL₁.sub hHcomp)
      hLhat hq).1
    have hId := (hasDerivWithinAt_id q.1 I).derivWithin (C.hf.uniqueDiffOn _ (C.sub hq).1)
    have hZero := (outgoingScalePartials hB hMap hq
      (hH.differentiableOn (by norm_num) _ (hMap hq))).1
    simpa only [id_eq,hId,one_mul,partialU_sub (hB q hq)
      (hL₁.differentiableOn (by norm_num) _ hq)
      (hHcomp.differentiableOn (by norm_num) _ hq),hZero,sub_zero] using hd
  have hV {f fhat : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f B)
      (hdata : ∀ q ∈ B, fhat (q.1,F q.2) = f q) (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV D fhat (q.1,F q.2) = Real.exp (-H q.2)*partialV B f q := by
    have hd := (partials_r_of_reparam (k := 3) C (by norm_num) hB hf hdata hq).2
    have hInv := C.hg.derivWithin_inv_mul (by norm_num) (hMap hq)
    rw [hJac _ (hMap hq)] at hInv
    have hFactor : derivWithin Fi K (F q.2) = Real.exp (-H q.2) := by
      rw [Real.exp_neg,← one_div]
      exact (eq_div_iff (Real.exp_ne_zero _)).2 hInv
    simpa only [id_eq,hFactor] using hd
  have hLu : ContDiffOn ℝ 2 (partialU B L) B := contDiffOn_partialU hL hB
  have hLuv : ContDiffOn ℝ 1 (partialV B (partialU B L)) B := contDiffOn_partialV hLu hB
  let g := fun v => Real.exp (-H v)
  have hg : ContDiffOn ℝ 1 g J := hH.neg.exp
  have hgB : ContDiffOn ℝ 1 (g ∘ Prod.snd) B := hg.comp contDiffOn_snd hMap
  have hUV := hV (hLu.of_le (by norm_num)) hU
  have hSecond := hV (hgB.mul hLuv) hUV p hp
  change _ = g p.2*partialV B (fun q => (g ∘ Prod.snd) q*partialV B (partialU B L) q) p at hSecond
  rw [partialV_mul (hB p hp) (hgB.differentiableOn (by norm_num) _ hp)
    (hLuv.differentiableOn (by norm_num) _ hp),
    (outgoingScalePartials hB hMap hp (hg.differentiableOn (by norm_num) _ (hMap hp))).2]
    at hSecond
  have hg' : derivWithin g J p.2 = g p.2 * (-derivWithin H J p.2) := by
    have hd := ((hH.differentiableOn (by norm_num) _ (hMap hp)).hasDerivWithinAt.neg.exp)
    exact hd.derivWithin (C.hg.uniqueDiffOn _ (hMap hp))
  rw [hg'] at hSecond
  rw [hSecond]
  dsimp only [Function.comp_apply,g]
  ring

/-- RR-64-B2-SEAM (C23 §5.5(ii)). On a smooth normalized side,
the mixed lapse jet converges jointly to a common physical expression.
The same expression applies to either side, including at a seam point
where its fixed outgoing fibre has no points on the left. -/
theorem rr64b2Seam_mixedLapseJointTrace
    {E B D : Set (ℝ × ℝ)} {I J K Wide : Set ℝ}
    {F Fi H : ℝ → ℝ} {L Lhat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hE : UniqueDiffOn ℝ E) (hB : UniqueDiffOn ℝ B)
    (hWide : UniqueDiffOn ℝ Wide) (hI : J ⊆ Wide)
    (hMap : MapsTo Prod.snd E Wide)
    (hH : ContDiffOn ℝ 1 H Wide) (hL : ContDiffOn ℝ 3 L E)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hLhat : ∀ p ∈ B, Lhat (p.1,F p.2) = L p-H p.2)
    {p : ℝ × ℝ} (hp : p ∈ E) :
    let G := fun q : ℝ × ℝ => Real.exp (-H q.2)^2 *
      (partialV E (partialV E (partialU E L)) q -
        derivWithin H Wide q.2 * partialV E (partialU E L) q)
    Filter.Tendsto (fun q : ℝ × ℝ => partialV D (partialV D (partialU D Lhat)) (q.1,F q.2))
      (nhdsWithin p B) (nhds (G p)) := by
  intro G
  have hLu : ContDiffOn ℝ 2 (partialU E L) E := contDiffOn_partialU hL hE
  have hLuv : ContDiffOn ℝ 1 (partialV E (partialU E L)) E := contDiffOn_partialV hLu hE
  have hLuvv : ContDiffOn ℝ 0 (partialV E (partialV E (partialU E L))) E :=
    contDiffOn_partialV hLuv hE
  have hG : ContinuousOn G E :=
    ((hH.neg.exp.continuousOn.comp continuous_snd.continuousOn hMap).pow 2).mul
      (hLuvv.continuousOn.sub (((hH.continuousOn_derivWithin hWide (by norm_num)).comp
        continuous_snd.continuousOn hMap).mul hLuv.continuousOn))
  have hU : EqOn (partialU B L) (partialU E L) B := fun q hq =>
    Model2.partialU_subset hSub hB hq (hL.differentiableOn (by norm_num) _ (hSub hq))
  have hV : EqOn (partialV B (partialU B L)) (partialV E (partialU E L)) B := by
    intro q hq
    rw [partialV_congr hU hq]
    exact Model2.partialV_subset hSub hB hq (hLu.differentiableOn (by norm_num) _ (hSub hq))
  have hVV : EqOn (partialV B (partialV B (partialU B L)))
      (partialV E (partialV E (partialU E L))) B := by
    intro q hq
    rw [partialV_congr hV hq]
    exact Model2.partialV_subset hSub hB hq (hLuv.differentiableOn (by norm_num) _ (hSub hq))
  have hAgree (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV D (partialV D (partialU D Lhat)) (q.1,F q.2) = G q := by
    rw [rr64b2Seam_mixedLapseNormalized C hB (hH.mono hI) (hL.mono hSub) hJac hLhat hq]
    change _ = Real.exp (-H q.2)^2 * _
    rw [hV hq,hVV hq,derivWithin_subset hI (C.hg.uniqueDiffOn _ (C.sub hq).2)
      (hH.differentiableOn (by norm_num) _ (hMap (hSub hq)))]
  exact ((hG p hp).mono hSub).tendsto.congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun q hq => (hAgree q hq).symm)

end CriticalCollapse.RrChainC
