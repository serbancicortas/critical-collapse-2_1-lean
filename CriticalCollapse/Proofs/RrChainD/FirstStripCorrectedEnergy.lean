module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedFlux
public import CriticalCollapse.Proofs.RrChainB.FirstStripFibreEnergy

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set DoubleNull MeasureTheory

/-- RR-64-B §3.5 (B1-A1 and B1-A2). On a closed test past of the raw
strip the outgoing energy increases by at most a factor of two and
the incoming energy is unchanged. The corrected test past and fields
are the actual chart images. -/
theorem rr64b1_correctedEnergy {a b l r t : ℝ} {H base weight incoming : ℝ → ℝ}
    {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hab : a < b) (hlr : l ≤ r)
    (hH : ContDiffOn ℝ 1 H (Icc a b)) (hP : UniqueDiffOn ℝ P)
    (hJ : MapsTo Prod.snd P (Icc a b)) (hf : ContDiffOn ℝ 1 f P)
    (hb : Continuous base) (ht : t ∈ Icc a b)
    (hbt : ∀ u ∈ Icc l r, base u ≤ t)
    (hPast : ∀ u ∈ Icc l r, ∀ V ∈ Icc (base u) t, (u,V) ∈ P)
    (hLow : ∀ V ∈ Icc a b, (1/2:ℝ) ≤ Real.exp (-H V))
    (hHigh : ∀ V ∈ Icc a b, Real.exp (-H V) ≤ 2)
    (hWeight : ContinuousOn weight (Icc l r)) (hw₀ : ∀ u ∈ Icc l r, 0 ≤ weight u) :
    let J := Icc a b
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    let w := fun q : ℝ × ℝ => (q.1,gi q.2)
    let Q := {q : ℝ × ℝ | q.1 ∈ Icc l r ∧ q.2 ∈ Icc (base q.1) t}
    let Q' := F '' Q
    let f' := f ∘ w
    (∫ V in g (base l)..g t, (partialV E f' (l,V))^2) +
      (∫ q in Q', weight q.1*(partialV E f' q)^2 ∂(volume.prod volume)) ≤
        2*((∫ V in base l..t, (partialV P f (l,V))^2) +
          (∫ q in Q, weight q.1*(partialV P f q)^2 ∂(volume.prod volume))) ∧
    (∫ u in l..r, incoming u*(partialU E f' (u,g t))^2) =
      (∫ u in l..r, incoming u*(partialU P f (u,t))^2) := by
  intro J g gi F E w Q Q' f'
  have hDeriv (V : ℝ) (hV : V ∈ J) : HasDerivWithinAt g (Real.exp (H V)) J V :=
    RrChainB.rrF1ChDef_hasDerivWithinAt hH.continuousOn hV
  let K := Icc (g a) (g b)
  have hd : IsIncrDiffeoOn 2 g gi J K :=
    RrChainB.rrF1ChDef_subintervalDiffeomorphism hab 1 hH hDeriv
  have hQp : Q ⊆ P := fun q hq => hPast q.1 hq.1 q.2 hq.2
  have hBase (u : ℝ) (hu : u ∈ Icc l r) : base u ∈ J :=
    hJ (hPast u hu (base u) ⟨le_rfl,hbt u hu⟩)
  have hdQ : IsCompact Q := by
    have hc : IsClosed Q := isClosed_Icc.preimage continuous_fst |>.inter
      ((isClosed_le (hb.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
      (fun q hq => ⟨hq.1,hJ (hQp hq)⟩)
  have hdQ' : IsCompact Q' := hdQ.image_of_continuousOn
    (continuous_fst.continuousOn.prodMk
      (hd.contDiffOn.continuousOn.comp continuous_snd.continuousOn (fun q hq => hJ (hQp hq))))
  obtain ⟨hED,hBack,_,HFirst⟩ := rr64b1_correctedPartials hab hH hP hJ
  have hQ'E : Q' ⊆ E := image_mono hQp
  have hBackK : MapsTo Prod.snd E K := by
    rintro q ⟨p,hp,rfl⟩
    exact hd.mapsTo (hJ hp)
  have hf' : ContDiffOn ℝ 1 f' E :=
    hf.comp (contDiffOn_fst.prodMk
      ((hd.contDiffOn_inv.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
        contDiffOn_snd hBackK)) (fun q hq => (hBack q hq).1)
  have hVCont {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
      (hφ : ContDiffOn ℝ 1 φ D) : ContinuousOn (partialV D φ) D := by
    have h := hφ.continuousOn_fderivWithin hD (by norm_num : (1:WithTop ℕ∞) ≤ 1)
    exact h.clm_apply continuousOn_const
  have hI : IntegrableOn (fun q => weight q.1*(partialV P f q)^2) Q (volume.prod volume) :=
    ((hWeight.comp continuous_fst.continuousOn (fun q hq => hq.1)).mul
      ((hVCont hP hf).mono hQp |>.pow 2)).integrableOn_compact hdQ
  have hI' : IntegrableOn (fun q => weight q.1*(partialV E f' q)^2) Q' (volume.prod volume) :=
    ((hWeight.comp continuous_fst.continuousOn (by
      rintro q ⟨p,hp,rfl⟩
      exact hp.1)).mul ((hVCont hED hf').mono hQ'E |>.pow 2)).integrableOn_compact hdQ'
  let base' := fun u => max a (min b (base u))
  have hBase' (u : ℝ) : base' u ∈ J :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hEqBase (u : ℝ) (hu : u ∈ Icc l r) : base' u = base u := by
    have h := hBase u hu
    dsimp only [base']
    rw [min_eq_right h.2,max_eq_right h.1]
  have hBaseMeas : Measurable (g ∘ base') :=
    (continuousOn_univ.mp (hd.contDiffOn.continuousOn.comp
      (continuous_const.max (continuous_const.min hb)).continuousOn
      (fun u _ => hBase' u))).measurable
  have hShape : Q' = {p : ℝ × ℝ | p.1 ∈ Icc l r ∧ p.2 ∈ Icc (g (base' p.1)) (g t)} := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      change p.1 ∈ Icc l r ∧ g p.2 ∈ Icc (g (base' p.1)) (g t)
      rw [hEqBase _ hp.1]
      exact ⟨hp.1,hd.strictMonoOn.monotoneOn (hBase _ hp.1) (hJ (hQp hp)) hp.2.1,
        hd.strictMonoOn.monotoneOn (hJ (hQp hp)) ht hp.2.2⟩
    · rintro ⟨hu,hv⟩
      rw [hEqBase _ hu] at hv
      have hK : q.2 ∈ K := ⟨(hd.strictMonoOn.monotoneOn ⟨le_rfl,hab.le⟩ (hBase _ hu)
          (hBase _ hu).1).trans hv.1,(hv.2.trans (hd.strictMonoOn.monotoneOn ht
            ⟨hab.le,le_rfl⟩ ht.2))⟩
      have hBackV := hd.mapsTo_inv hK
      have hInv := hd.rightInvOn hK
      refine ⟨(q.1,gi q.2),⟨hu,?_,?_⟩,Prod.ext rfl hInv⟩
      · exact (hd.strictMonoOn.le_iff_le (hBase _ hu) hBackV).1 (by rw [hInv]; exact hv.1)
      · exact (hd.strictMonoOn.le_iff_le hBackV ht).1 (by rw [hInv]; exact hv.2)
  have hSlice (u : ℝ) (hu : u ∈ Icc l r) :=
    rr64b1_correctedStripFlux hab (hbt u hu) hH hP hJ hf (hPast u hu)
      (fun V hV => hLow V (hJ (hPast u hu V hV))) (fun V hV => hHigh V (hJ (hPast u hu V hV)))
  obtain ⟨hBulkI,hBulk⟩ := RrChainB.rr64B1_testPastIntegral hlr hb.measurable hbt _ hI
  rw [hShape] at hI'
  obtain ⟨hBulkI',hBulk'⟩ := RrChainB.rr64B1_testPastIntegral hlr hBaseMeas
    (fun u hu => by
      change g (base' u) ≤ g t
      rw [hEqBase u hu]
      exact hd.strictMonoOn.monotoneOn (hBase u hu) ht (hbt u hu)) _ hI'
  simp only [Function.comp_apply] at hBulk' hBulkI'
  change (∫ p in Q, weight p.1*(partialV P f p)^2 ∂(volume.prod volume)) = _ at hBulk
  have hBulkComp :
      (∫ p in Q', weight p.1*(partialV E f' p)^2 ∂(volume.prod volume)) ≤
        2*(∫ p in Q, weight p.1*(partialV P f p)^2 ∂(volume.prod volume)) := by
    rw [hShape,hBulk',hBulk,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr hBulkI' (hBulkI.const_mul _)
    intro u hu
    change (∫ V in g (base' u)..g t, weight u*(partialV E f' (u,V))^2) ≤
      2*(∫ V in base u..t, weight u*(partialV P f (u,V))^2)
    rw [hEqBase u hu,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hSlice u hu).2.2 (hw₀ u hu)
  constructor
  · rw [mul_add]
    exact add_le_add (hSlice l ⟨le_rfl,hlr⟩).2.2 hBulkComp
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hlr] at hu
    have hP' : (u,t) ∈ P := hPast u hu t ⟨hbt u hu,le_rfl⟩
    have h := ((HFirst f hf).1 (u,t) hP').1
    change partialU E f' (u,g t) = partialU P f (u,t) at h
    change incoming u*(partialU E f' (u,g t))^2 = incoming u*(partialU P f (u,t))^2
    rw [h]

end CriticalCollapse.RrChainD
