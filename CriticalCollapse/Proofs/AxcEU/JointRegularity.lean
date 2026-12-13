module

public import CriticalCollapse.Proofs.AxcEU.PrimitiveDerivative
public import CriticalCollapse.Proofs.AxcEU.PrimitiveRegularity

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
the metric reconstruction has the explicit within-domain first derivative,
even when its mixed source has no limit at c. -/
theorem reconstructedOmega_hasFDerivWithinAt {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    HasFDerivWithinAt (reconstructedOmega e U)
      ((derivWithin e.ω₁ (Icc 0 ηe) z.1 + primitiveY (representative U.gω) z) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (derivWithin e.ω₂ (Icc 0 ηe) z.2 + primitiveX (representative U.gω) z) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (quadrant η) z := by
  have hx := (he.ω₁_regular.differentiableOn (by norm_num) z.1
    ⟨hz.1.1, hz.1.2.trans hηe⟩).hasDerivWithinAt
  have hy := (he.ω₂_regular.differentiableOn (by norm_num) z.2
    ⟨hz.2.1, hz.2.2.trans hηe⟩).hasDerivWithinAt
  have hdx := hx.comp_hasFDerivWithinAt z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun (w : ℝ × ℝ) (hw : w ∈ quadrant η) => ⟨hw.1.1, hw.1.2.trans hηe⟩)
  have hdy := hy.comp_hasFDerivWithinAt z
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun (w : ℝ × ℝ) (hw : w ∈ quadrant η) => ⟨hw.2.1, hw.2.2.trans hηe⟩)
  have hd := rectangleIntegral_hasFDerivWithinAt hη (representative_measurable hη.le U.gω)
    (representative_sourceField U.gω).1 (representative_abs_le_norm U.gω) hz
  have hh := (((hdx.add hdy).sub_const (e.ω₁ 0)).add hd)
  convert hh using 1
  · rfl
  · simp only [add_smul]
    abel

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
the frozen vertical metric derivative is the edge derivative plus its
horizontal source primitive. -/
theorem reconstructedOmega_A {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    partialV (quadrant η) (reconstructedOmega e U) z =
      derivWithin e.ω₂ (Icc 0 ηe) z.2 + primitiveX (representative U.gω) z := by
  have hd := reconstructedOmega_hasFDerivWithinAt he hη hηe U hz
  have hh := hd.fderivWithin (((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)) z hz)
  change fderivWithin ℝ (reconstructedOmega e U) (quadrant η) z (0, 1) = _
  rw [hh]
  simp

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(b), L.294,L.332):
the joint IF metric field satisfies W-omega at every punctured point,
in the frozen within-domain mixed-derivative convention. -/
theorem gtAxcExistence_omega_equation {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (z : Domain η) :
    HasDerivWithinAt
      (fun x => partialV (quadrant η) (reconstructedOmega e U) (x, z.1.2))
      (U.p z * Q z + |Λ| / 2 * Real.exp (reconstructedOmega e U z.1))
      (Icc 0 η) z.1.1 := by
  have hd := (primitiveX_hasDerivWithinAt hη U.gω z.2.1 z.2.2).const_add
    (derivWithin e.ω₂ (Icc 0 ηe) z.1.2)
  have hh := hd.congr_of_mem (fun x hx => reconstructedOmega_A he hη hηe U (z := (x, z.1.2))
    ⟨hx, z.2.1.2⟩) z.2.1.1
  have hrep : representative U.gω z.1 = U.gω z := by
    classical
    unfold representative
    rw [dite_eq_left z.2]
  rw [hrep, h.source_omega z] at hh
  exact hh

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(b), L.294,L.332):
the radius mixed equation W-r holds on the full closed quadrant,
including c, because its source extends as a C1 function there. -/
theorem gtAxcExistence_radius_equation {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    HasDerivWithinAt
      (fun x => partialV (quadrant η) (reconstructedR e U) (x, z.2))
      (|Λ| / 2 * Real.exp (reconstructedOmega e U z) * reconstructedR e U z)
      (Icc 0 η) z.1 := by
  have hg := ifSystem_radiusSource_C1 he hη hηe U Q h
  have hc : ContinuousOn (representative U.gr) (quadrant η) := hg.1.continuousOn.congr hg.2
  have hi : IntervalIntegrable (fun t => representative U.gr (t, z.2)) volume 0 η :=
    bounded_intervalIntegrable ((representative_measurable hη.le U.gr).comp
      (measurable_id.prodMk measurable_const)) (fun _ => representative_abs_le_norm U.gr _)
  have hd := (primitive_hasDerivWithinAt hη.le hz.1 hi
    ((hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hz.2⟩)) z.1 hz.1)).const_add
      (derivWithin e.r₂ (Icc 0 ηe) z.2)
  have hh := hd.congr_of_mem (fun x hx => reconstructedR_A he hη hηe U (z := (x, z.2)) ⟨hx, hz.2⟩) hz.1
  rw [hg.2 hz] at hh
  exact hh

end CriticalCollapse.AxcEU
