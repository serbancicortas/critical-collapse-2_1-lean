module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials
public import CriticalCollapse.Proofs.RrChainB.FirstStripEnergyChart

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set DoubleNull MeasureTheory

/-- RR-64-B §3.5, (B1-A1). The outgoing flux of the actual pulled-back
scalar error on a closed strip fibre transforms with the inverse
Jacobian. The derivatives are taken on the two-dimensional strips.
The fibre only needs to lie inside the strip over the integration
interval. -/
theorem rr64b1_correctedStripFlux {a b u s t : ℝ} {H : ℝ → ℝ}
    {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hab : a < b) (hst : s ≤ t)
    (hH : ContDiffOn ℝ 1 H (Icc a b)) (hP : UniqueDiffOn ℝ P)
    (hJ : MapsTo Prod.snd P (Icc a b)) (hf : ContDiffOn ℝ 1 f P)
    (hSlice : ∀ V ∈ Icc s t, (u,V) ∈ P)
    (hLow : ∀ V ∈ Icc s t, (1/2:ℝ) ≤ Real.exp (-H V))
    (hHigh : ∀ V ∈ Icc s t, Real.exp (-H V) ≤ 2) :
    let J := Icc a b
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    let w := fun q : ℝ × ℝ => (q.1,gi q.2)
    let Raw := ∫ V in s..t, (partialV P f (u,V))^2
    let Corrected := ∫ V in g s..g t, (partialV E (f ∘ w) (u,V))^2
    Corrected = (∫ V in s..t, Real.exp (-H V)*(partialV P f (u,V))^2) ∧
      (1/2:ℝ)*Raw ≤ Corrected ∧ Corrected ≤ 2*Raw := by
  intro J g gi F E w Raw Corrected
  have hSub : Icc s t ⊆ J := fun V hV => hJ (hSlice V hV)
  have hDeriv (V : ℝ) (hV : V ∈ J) : HasDerivWithinAt g (Real.exp (H V)) J V :=
    RrChainB.rrF1ChDef_hasDerivWithinAt hH.continuousOn hV
  let K := Icc (g a) (g b)
  have hd : IsIncrDiffeoOn 2 g gi J K :=
    RrChainB.rrF1ChDef_subintervalDiffeomorphism hab 1 hH hDeriv
  obtain ⟨_,_,_,HF⟩ := rr64b1_correctedPartials hab hH hP hJ
  have hExact (V : ℝ) (hV : V ∈ Icc s t) :
      partialV E (f ∘ w) (u,g V) = Real.exp (-H V)*partialV P f (u,V) :=
    ((HF f hf).1 (u,V) (hSlice V hV)).2
  have hFirst : ContinuousOn (partialV P f) P := by
    have hd' := hf.continuousOn_fderivWithin hP (by norm_num : (1:WithTop ℕ∞) ≤ 1)
    exact hd'.clm_apply continuousOn_const
  have hRaw : ContinuousOn (fun V : ℝ => partialV P f (u,V)) (Icc s t) :=
    hFirst.comp (by fun_prop) hSlice
  have hRawSq := hRaw.pow 2
  have hImg : MapsTo gi (g '' uIcc s t) (Icc s t) := by
    rintro V ⟨W,hW,rfl⟩
    rw [uIcc_of_le hst] at hW
    rwa [hd.leftInvOn (hSub hW)]
  have hgi : ContinuousOn gi (g '' uIcc s t) := hd.contDiffOn_inv.continuousOn.mono (by
    rintro V ⟨W,hW,rfl⟩
    rw [uIcc_of_le hst] at hW
    exact hd.mapsTo (hSub hW))
  have hCorr : ContinuousOn (fun V : ℝ => (partialV E (f ∘ w) (u,V))^2) (g '' uIcc s t) := by
    apply (((hH.continuousOn.mono hSub).neg.rexp.mul hRaw).comp hgi hImg).pow 2 |>.congr
    rintro V ⟨W,hW,rfl⟩
    rw [uIcc_of_le hst] at hW
    change (partialV E (f ∘ w) (u,g W))^2 =
      (Real.exp (-H (gi (g W)))*partialV P f (u,gi (g W)))^2
    rw [hd.leftInvOn (hSub hW),hExact W hW]
  have hs := hSub ⟨le_rfl,hst⟩
  have ht := hSub ⟨hst,le_rfl⟩
  have hCV := intervalIntegral.integral_comp_mul_deriv''
    (f := g) (f' := fun V => Real.exp (H V))
    (g := fun V => (partialV E (f ∘ w) (u,V))^2)
    (by rw [uIcc_of_le hst]; exact hd.contDiffOn.continuousOn.mono hSub)
    (by
      rw [min_eq_left hst,max_eq_right hst]
      intro V hV
      have hV' : V ∈ Ioo a b := ⟨hs.1.trans_lt hV.1,hV.2.trans_le ht.2⟩
      exact ((hDeriv V ⟨hV'.1.le,hV'.2.le⟩).hasDerivAt
        (Icc_mem_nhds hV'.1 hV'.2)).hasDerivWithinAt)
    (by rw [uIcc_of_le hst]; exact hH.continuousOn.rexp.mono hSub) hCorr
  have hEq : Corrected = ∫ V in s..t, Real.exp (-H V)*(partialV P f (u,V))^2 := by
    change (∫ V in g s..g t, (partialV E (f ∘ w) (u,V))^2) = _
    rw [← hCV]
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hst] at hV
    change (partialV E (f ∘ w) (u,g V))^2*Real.exp (H V) = _
    rw [hExact V hV,mul_pow]
    calc
      _ = (Real.exp (-H V)*Real.exp (H V))*Real.exp (-H V)*(partialV P f (u,V))^2 := by ring
      _ = _ := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hI : IntervalIntegrable (fun V => Real.exp (-H V)*(partialV P f (u,V))^2) volume s t :=
    ((hH.continuousOn.mono hSub).neg.rexp.mul hRawSq).intervalIntegrable_of_Icc hst
  have hScaled (C : ℝ) :
      IntervalIntegrable (fun V => C*(partialV P f (u,V))^2) volume s t :=
    (hRawSq.const_mul C).intervalIntegrable_of_Icc hst
  refine ⟨hEq,?_,?_⟩
  · rw [hEq,show Raw = ∫ V in s..t, (partialV P f (u,V))^2 from rfl,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hst (hScaled _) hI
      (fun V hV => mul_le_mul_of_nonneg_right (hLow V hV) (sq_nonneg _))
  · rw [hEq,show Raw = ∫ V in s..t, (partialV P f (u,V))^2 from rfl,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hst hI (hScaled _)
      (fun V hV => mul_le_mul_of_nonneg_right (hHigh V hV) (sq_nonneg _))


/-- RR-64-B §3.5, (B1-A1). The same flux conversion bounds the
weighted integral of the closed outgoing fibres in a test past. -/
theorem rr64b1_correctedStripBulk {a b l r t : ℝ} {H base weight : ℝ → ℝ}
    {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hab : a < b) (hlr : l ≤ r)
    (hH : ContDiffOn ℝ 1 H (Icc a b)) (hP : UniqueDiffOn ℝ P)
    (hJ : MapsTo Prod.snd P (Icc a b)) (hf : ContDiffOn ℝ 1 f P)
    (hSlice : ∀ u ∈ Icc l r, base u ≤ t ∧ ∀ V ∈ Icc (base u) t, (u,V) ∈ P)
    (hLow : ∀ V ∈ Icc a b, (1/2:ℝ) ≤ Real.exp (-H V))
    (hHigh : ∀ V ∈ Icc a b, Real.exp (-H V) ≤ 2)
    (hWeight : ∀ u ∈ Icc l r, 0 ≤ weight u) :
    let J := Icc a b
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    let w := fun q : ℝ × ℝ => (q.1,gi q.2)
    let Raw := fun u => ∫ V in base u..t, (partialV P f (u,V))^2
    let Corrected := fun u => ∫ V in g (base u)..g t, (partialV E (f ∘ w) (u,V))^2
    IntervalIntegrable (fun u => weight u*Raw u) volume l r →
    IntervalIntegrable (fun u => weight u*Corrected u) volume l r →
    (1/2:ℝ)*(∫ u in l..r, weight u*Raw u) ≤ (∫ u in l..r, weight u*Corrected u) ∧
    (∫ u in l..r, weight u*Corrected u) ≤ 2*(∫ u in l..r, weight u*Raw u) := by
  intro J g gi F E w Raw Corrected hI hI'
  have hLine (u : ℝ) (hu : u ∈ Icc l r) : (1/2:ℝ)*Raw u ≤ Corrected u ∧ Corrected u ≤ 2*Raw u :=
    (rr64b1_correctedStripFlux hab (hSlice u hu).1 hH hP hJ hf (hSlice u hu).2
      (fun V hV => hLow V (hJ ((hSlice u hu).2 V hV)))
      (fun V hV => hHigh V (hJ ((hSlice u hu).2 V hV)))).2
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr (hI.const_mul _) hI'
    intro u hu
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hLine u hu).1 (hWeight u hu)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr hI' (hI.const_mul _)
    intro u hu
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hLine u hu).2 (hWeight u hu)

end CriticalCollapse.RrChainD
