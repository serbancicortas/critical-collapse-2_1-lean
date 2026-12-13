module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarIdentities
public import CriticalCollapse.Proofs.MiscBGB.ReflectedSlice

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData

/-- IIF-PHI multiplier regularity (II-F-CLOSE section 1.1).
The literal outgoing multiplier is smooth on any negative common chart.
No regularity of a difference operator is an additional premise. -/
theorem firstStrip_multiplier_contDiffOn {D : Set (ℝ × ℝ)}
    (hneg : ∀ p ∈ D, p.2 < 0) (n : ℕ) (eps : ℝ) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun p : ℝ × ℝ => vEpsFactor n eps p.2) D := by
  have habs : ContDiffOn ℝ k (fun p : ℝ × ℝ => |p.2|) D :=
    contDiff_snd.neg.contDiffOn.congr (fun p hp => abs_of_neg (hneg p hp))
  have hpow : ContDiffOn ℝ k (fun p : ℝ × ℝ => |p.2|^(2*(n:ℝ))) D := habs.rpow_const_of_ne
    (fun p hp => (abs_pos.mpr (hneg p hp).ne).ne')
  have houter : ContDiffOn ℝ k (fun p : ℝ × ℝ => (|p.2|^(2*(n:ℝ)))^((1-1/(2*(n:ℝ)))*eps*(eps-2))) D := hpow.rpow_const_of_ne
    (fun p hp => (Real.rpow_pos_of_pos (abs_pos.mpr (hneg p hp).ne) _).ne')
  have hfinal : ContDiffOn ℝ k (fun p : ℝ × ℝ => (nEps n eps/(n:ℝ)) *
      (|p.2|^(2*(n:ℝ)))^((1-1/(2*(n:ℝ)))*eps*(eps-2))) D := contDiffOn_const.mul houter
  simpa only [vEpsFactor,B0.b0vOfV,Real.rpow_eq_pow,abs_neg,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hfinal

/-- IIF-PHI scalar regularity (II-F-CLOSE section 4.2).
The frozen incoming and outgoing differences are C1 on the closed
negative chart, as a consequence of the two C2 scalar fields. -/
theorem firstStrip_scalar_differences_contDiffOn {n : ℕ} {eps : ℝ}
    {D : Set (ℝ × ℝ)} {phi phie : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hneg : ∀ p ∈ D, p.2 < 0)
    (hphi : ContDiffOn ℝ 2 phi D) (hphie : ContDiffOn ℝ 2 phie D) :
    ContDiffOn ℝ 1 (differenceV D n eps phie (fun p => (1-eps)*phi p)) D ∧
    ContDiffOn ℝ 1 (differenceU D phie (fun p => (1-eps)*phi p)) D := by
  have hscaled : ContDiffOn ℝ 2 (fun p => (1-eps)*phi p) D := contDiffOn_const.mul hphi
  exact ⟨((firstStrip_multiplier_contDiffOn hneg n eps 1).mul
      (Calc.contDiffOn_partialV hD hphie)).sub (Calc.contDiffOn_partialV hD hscaled),
    (Calc.contDiffOn_partialU hD hphie).sub (Calc.contDiffOn_partialU hD hscaled)⟩

/-- IIF-PHI characteristic calculus (II-F-CLOSE section 4.5).
Reflection in the incoming coordinate changes partialU to its negative.
The derivative and its integrability follow on the entire closed slice. -/
theorem reflected_incoming_slice_REG {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {V s t : ℝ} (hst : s ≤ t) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc s t, (-x,V) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) :
    ContinuousOn (fun x => f (-x,V)) (Icc s t) ∧
      (∀ x ∈ Ioo s t, HasDerivWithinAt (fun y => f (-y,V))
        (-partialU D f (-x,V)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => -partialU D f (-x,V)) MeasureTheory.volume s t := by
  have hc : ContinuousOn (fun x : ℝ => (-x,V)) (Icc s t) :=
    (continuous_neg.prodMk continuous_const).continuousOn
  refine ⟨hf.continuousOn.comp hc hDomain,?_,?_⟩
  · intro x hx
    have hd := (hf.differentiableOn one_ne_zero (-x,V)
      (hDomain x ⟨hx.1.le,hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_id x (Icc s t)).neg.prodMk (hasDerivWithinAt_const x (Icc s t) V))
      hDomain
    have hd' : HasDerivWithinAt (fun y => f (-y,V))
        (-partialU D f (-x,V)) (Icc s t) x := by
      convert hd using 1
      · rfl
      · change -(fderivWithin ℝ f D (-x,V) (1,0)) =
          fderivWithin ℝ f D (-x,V) (-1,0)
        simpa only [Prod.neg_mk,neg_zero] using
          (map_neg (fderivWithin ℝ f D (-x,V)) (1,0)).symm
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · have hd := Calc.contDiffOn_partialU hD hf
    exact ((hd.continuousOn.comp hc hDomain).neg).intervalIntegrable_of_Icc hst

end CriticalCollapse.MiscBGB
