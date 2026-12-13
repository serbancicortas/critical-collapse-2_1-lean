module

public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false

@[expose] public section

namespace CriticalCollapse.NonColl
open Set DoubleNull
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1, L.2305 and L.2326): the exact inverse outgoing chart on a
closed interval at the vertex extends to a smooth increasing chart on the
full old-V cone. The transition finishes strictly before zero, so the
coordinate Jacobian remains positive on the entire cone. -/
theorem nonCollapsingDataDefinition_wholeConeChart
    {n : ℕ} (hn : 1 ≤ n) {L d V₀ : ℝ} (hLd : L < d) (hd : d < 0) (hV₀ : 0 < V₀) :
    ∃ K J : ℝ → ℝ, ContDiff ℝ 4 K ∧
      (∀ V, HasDerivAt K (J V) V) ∧ (∀ V, 0 < J V) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc L d) ∧
      EqOn J (GammaCe.outgoingJacobian n) (Icc L d) ∧
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀))
        (Icc L V₀) (Icc (GammaCe.inverseOutgoingChart n L) (K V₀)) := by
  let w : ℝ → ℝ := fun V => Real.smoothTransition ((V-d)/(-d/2))
  let J : ℝ → ℝ := fun V => (1-w V)*GammaCe.outgoingJacobian n V + w V
  let K : ℝ → ℝ := fun V => GammaCe.inverseOutgoingChart n L + ∫ s in L..V, J s
  have cw : ContDiff ℝ 3 w := by
    apply Real.smoothTransition.contDiff.comp
    dsimp [Function.comp_def]
    fun_prop
  have cj : ContDiff ℝ 3 J := by
    have cpoly : ContDiff ℝ 3 (GammaCe.outgoingJacobian n) := by
      unfold GammaCe.outgoingJacobian
      fun_prop
    exact ((contDiff_const.sub cw).mul cpoly).add cw
  have hjpos (V : ℝ) : 0 < J V := by
    by_cases hv : V < 0
    · have hw0 : 0 ≤ w V := Real.smoothTransition.nonneg _
      have hw1 : w V ≤ 1 := Real.smoothTransition.le_one _
      have hpoly := GammaCe.outgoingJacobian_pos hn hv
      by_cases he : w V = 1
      · simp [J,he]
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne hw1 he)) hpoly) hw0
    · have he : w V = 1 := by
        apply Real.smoothTransition.one_of_one_le
        rw [le_div_iff₀ (by linarith : 0 < -d/2)]
        linarith
      simp [J,he]
  have hJleft : EqOn J (GammaCe.outgoingJacobian n) (Icc L d) := by
    intro V hV
    have he : w V = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hV.2) (by linarith))
    simp [J,he]
  have hKderiv (V : ℝ) : HasDerivAt K (J V) V :=
    (intervalIntegral.integral_hasDerivAt_right (cj.continuous.intervalIntegrable L V)
      cj.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      cj.continuous.continuousAt).const_add _
  have cK : ContDiff ℝ 4 K := by
    rw [show (4 : WithTop ℕ∞) = 3+1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun V => (hKderiv V).differentiableAt, by simp, ?_⟩
    have hEq : deriv K = J := funext fun V => (hKderiv V).deriv
    rwa [hEq]
  have hKleft : EqOn K (GammaCe.inverseOutgoingChart n) (Icc L d) := by
    intro V hV
    have hInt : (∫ s in L..V, J s) = ∫ s in L..V, GammaCe.outgoingJacobian n s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hV.1]
      exact fun s hs => hJleft ⟨hs.1,hs.2.trans hV.2⟩
    have hFund := intervalIntegral.integral_deriv_eq_sub' (a := L) (b := V)
      (GammaCe.inverseOutgoingChart n)
      (funext fun s => (GammaCe.inverseOutgoingChart_hasDerivAt n s).deriv)
      (fun s _ => (GammaCe.inverseOutgoingChart_hasDerivAt n s).differentiableAt)
      ((by
        unfold GammaCe.outgoingJacobian
        fun_prop : Continuous (GammaCe.outgoingJacobian n)).continuousOn)
    dsimp only [K]
    rw [hInt,hFund]
    ring
  have hLV : L < V₀ := hLd.trans (hd.trans hV₀)
  have hD := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    (m := 4) ordConnected_Icc
    (show (Icc L V₀).Nontrivial from ⟨L,⟨le_rfl,hLV.le⟩,V₀,⟨hLV.le,le_rfl⟩,hLV.ne⟩)
    cK.contDiffOn (by norm_num)
    (fun V hV => by
      rw [(hKderiv V).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLV V hV)]
      exact hjpos V)
  have him := cK.continuous.continuousOn.image_Icc_of_monotoneOn hLV.le hD.strictMonoOn.monotoneOn
  rw [hKleft (left_mem_Icc.mpr hLd.le)] at him
  rw [him] at hD
  exact ⟨K,J,cK,hKderiv,hjpos,hKleft,hJleft,hD⟩

end CriticalCollapse.NonColl
