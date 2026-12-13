module

public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.Eps290
open Set

/-- Definition 6.1, source L2330, graph reading VP-15: the model scalar
datum as a function of area radius, psi_eps(rho)=(1-eps)phi(xi), where
r(xi)=rho on the prescribed cone. Values outside r '' I are immaterial. -/
noncomputable def coneAreaScalar (eps : ℝ) (I : Set ℝ) (r phi : ℝ → ℝ) (rho : ℝ) : ℝ :=
  (1-eps) * phi (Function.invFunOn r I rho)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (source
L2330, VP-15): the area scalar reproduces exactly the source scalar data,
provided area radius is injective along the cone. -/
theorem coneAreaScalar_on_cone {I : Set ℝ} {r phi : ℝ → ℝ}
    (hinj : InjOn r I) (eps : ℝ) {t : ℝ} (ht : t ∈ I) :
    coneAreaScalar eps I r phi (r t) = (1-eps)*phi t := by
  unfold coneAreaScalar
  rw [hinj.leftInvOn_invFunOn ht]

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (source
L2330, VP-15): on a regular cone interval, the model area datum has exactly
the same classical C3 regularity, using the landed within-interval inverse
function theorem and the source positive radius derivative. -/
theorem coneAreaScalar_contDiffOn {I : Set ℝ} (hI : I.OrdConnected)
    (hnt : I.Nontrivial) {r phi : ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r I) (hphi : ContDiffOn ℝ 3 phi I)
    (hpos : ∀ t ∈ I, 0 < derivWithin r I t) (eps : ℝ) :
    ContDiffOn ℝ 3 (coneAreaScalar eps I r phi) (r '' I) := by
  have h := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos hI hnt hr (by norm_num) hpos
  exact contDiffOn_const.mul (hphi.comp h.contDiffOn_inv h.mapsTo_inv)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (source
L2330, VP-15): a finite regular cone from zero area radius has a positive
outer radius and a unique C3 model scalar datum on [0,R_eps]. No existence
of a maximal development is inferred; the frozen IsMaximalDevelopment
predicate can be applied to this explicit scalar datum and outer radius. -/
theorem coneAreaScalar_finiteCone {a b : ℝ} (hab : a < b) {r phi : ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hphi : ContDiffOn ℝ 3 phi (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < derivWithin r (Icc a b) t) (ha : r a = 0) (eps : ℝ) :
    0 < r b ∧ ContDiffOn ℝ 3 (coneAreaScalar eps (Icc a b) r phi) (Icc 0 (r b)) ∧
      (∀ t ∈ Icc a b, coneAreaScalar eps (Icc a b) r phi (r t) = (1-eps)*phi t) ∧
      (∀ other : ℝ → ℝ, (∀ t ∈ Icc a b, other (r t) = (1-eps)*phi t) →
        EqOn other (coneAreaScalar eps (Icc a b) r phi) (Icc 0 (r b))) := by
  have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hr.continuousOn hpos
  have hnt : (Icc a b).Nontrivial := ⟨a, left_mem_Icc.mpr hab.le, b,
    right_mem_Icc.mpr hab.le, hab.ne⟩
  have him : r '' Icc a b = Icc 0 (r b) := by
    rw [hr.continuousOn.image_Icc_of_monotoneOn hab.le hm.monotoneOn, ha]
  refine ⟨by have := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab; rwa [ha] at this,
    ?_, fun t ht => coneAreaScalar_on_cone hm.injOn eps ht, ?_⟩
  · rw [← him]
    exact coneAreaScalar_contDiffOn ordConnected_Icc hnt hr hphi hpos eps
  · intro other hother rho hrho
    rw [← him] at hrho
    obtain ⟨t, ht, rfl⟩ := hrho
    rw [hother t ht, coneAreaScalar_on_cone hm.injOn eps ht]

end CriticalCollapse.Eps290
