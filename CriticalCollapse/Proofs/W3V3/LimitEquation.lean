module

public import CriticalCollapse.Proofs.W3V3.QuotientEstimates
public import CriticalCollapse.Proofs.W3V3.LinearVolterra
public import CriticalCollapse.Proofs.W3V3.Stability

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- MG-W3V#dv3phi/route-difference-quotients:
restriction of a jointly continuous function to a horizontal characteristic. -/
theorem continuousOn_box_slice {U lo hi v : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 U ×ˢ Icc lo hi)) (hv : v ∈ Icc lo hi) :
    ContinuousOn (fun s => f (s,v)) (Icc 0 U) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,hv⟩)

/-- The exact forcing `∂ᵥa · Z + ∂ᵥS` in the limit equation. Both partials are taken
within the full closed box. -/
noncomputable def limitForcing {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (p : ℝ × ℝ) : ℝ :=
  partialV (Icc 0 U ×ˢ Icc lo hi) B.a p * B.Z p +
    partialV (Icc 0 U ×ˢ Icc lo hi) B.S p

/-- MG-W3V#dv3phi/route-difference-quotients:
the forcing in the limit equation is jointly continuous on the full closed box. -/
theorem continuousOn_limitForcing {U lo hi : ℝ} (B : VolterraBox U lo hi) :
    ContinuousOn (limitForcing B) (Icc 0 U ×ˢ Icc lo hi) := by
  have hK := (uniqueDiffOn_Icc B.u₁_positive).prod (uniqueDiffOn_Icc B.v_bounds)
  have ha := DoubleNull.contDiffOn_partialV (n := 0)
    (B.a_reg.of_le (by norm_num)) hK
  have hS := DoubleNull.contDiffOn_partialV (n := 0) B.S_reg hK
  exact (ha.continuousOn.mul B.Z_cont).add hS.continuousOn

/-- MG-W3V#dv3phi/route-difference-quotients:
construct the continuous solution of the source's exact equation on the full closed
box; its within-interval time derivative is the source transport right side. -/
theorem mgW3v_dv3phi_exists_limitEquation {U lo hi : ℝ} (B : VolterraBox U lo hi) :
    ∃ W : ℝ × ℝ → ℝ, satisfiesDifferenceQuotientLimitEquation B W ∧
      (∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
        HasDerivWithinAt (fun s => W (s,v))
          (B.a (u,v) * W (u,v) + limitForcing B (u,v)) (Icc 0 U) u) ∧
      ∀ V, satisfiesDifferenceQuotientLimitEquation B V →
        EqOn V W (Icc 0 U ×ˢ Icc lo hi) := by
  have hy := B.z0_reg.continuousOn_derivWithin (uniqueDiffOn_Icc B.v_bounds) le_rfl
  obtain ⟨W, hWc, hWe, hWd⟩ := exists_linearVolterra_closedBox
    B.u₁_positive.le B.v_bounds.le B.a_reg.continuousOn (continuousOn_limitForcing B) hy
  have hW : satisfiesDifferenceQuotientLimitEquation B W := by
    refine ⟨hWc, ?_⟩
    intro u hu v hv
    simpa only [limitForcing, add_assoc] using hWe u hu v hv
  refine ⟨W, hW, hWd, ?_⟩
  intro V hV p hp
  have hVe : ∀ u ∈ Icc 0 U, V (u,p.2) =
      derivWithin B.z0 (Icc lo hi) p.2 + ∫ s in 0..u,
        (B.a (s,p.2) * V (s,p.2) + limitForcing B (s,p.2)) := by
    intro u hu
    simpa only [limitForcing, add_assoc] using hV.2 u hu p.2 hp.2
  have he := linearVolterra_uniqueness_on
    (continuousOn_box_slice B.a_reg.continuousOn hp.2)
    (continuousOn_box_slice (continuousOn_limitForcing B) hp.2)
    (continuousOn_box_slice hV.1 hp.2) (continuousOn_box_slice hW.1 hp.2)
    hVe (fun u hu => hWe u hu p.2 hp.2)
  exact he hp.1

end CriticalCollapse.W3V3
