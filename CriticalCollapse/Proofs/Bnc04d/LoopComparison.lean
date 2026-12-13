module

public import CriticalCollapse.Proofs.Bnc04d.GeometricFlat

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Real Bnc04b Bnc04c

/-- The exact flat one-step mass profile on Q minus c,. It retains the edge-radius ratio needed for the two-step estimate. -/
noncomputable def flatProfile (uEdge : ℝ) (vertical : Bool) (p : ℝ × ℝ) : ℝ :=
  if vertical then flatMass (uEdge-p.1) (p.2-uEdge) 5 1
  else flatMass (p.2-uEdge) (uEdge-p.1) 1 5

/-- Graph node BNC09-04: both flat profiles are
nonnegative and bounded by five on the whole punctured quadrant. -/
theorem bnc0904_flatProfile_bounds {uEdge η : ℝ} (vertical : Bool)
    (p : bncPuncturedQuadrant uEdge η) :
    0 ≤ flatProfile uEdge vertical p ∧ flatProfile uEdge vertical p ≤ 5 := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hsum : (uEdge-p.val.1)+(p.val.2-uEdge)=p.val.2-p.val.1 := by ring
  have hsum' : (p.val.2-uEdge)+(uEdge-p.val.1)=p.val.2-p.val.1 := by ring
  have hgap := bnc0904_punctured_gap p.property
  cases vertical
  · have hh := bnc0904_flatMass_bounds hy hx (by rw [hsum']; exact hgap)
      (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
    simpa only [flatProfile,Bool.false_eq_true,ite_false,div_one] using hh
  · have hh := bnc0904_flatMass_bounds hx hy (by rw [hsum]; exact hgap)
      (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
    exact ⟨hh.1,hh.2.trans (by norm_num)⟩

/-- The exact flat mass profile as a bounded pointwise field,
. No value or continuity at the deleted corner is imposed. -/
noncomputable def flatProfileField (uEdge η : ℝ) (vertical : Bool) : QuadrantFields uEdge η :=
  ⟨fun p => flatProfile uEdge vertical p,(bnc0904_boundedFields_iff _).mpr
    ⟨5,fun p => by
      rw [abs_of_nonneg (bnc0904_flatProfile_bounds vertical p).1]
      exact (bnc0904_flatProfile_bounds vertical p).2⟩⟩

/-- Graph node BNC09-04: a flat mass profile
is continuous wherever the total flat radius is positive. -/
theorem bnc0904_flatMass_continuousOn {D : Set (ℝ × ℝ)} {B L : ℝ × ℝ → ℝ}
    (hB : Continuous B) (hL : Continuous L) {q lambda : ℝ} (hq : 0 < q)
    (hpos : ∀ p ∈ D, 0 < B p+L p) :
    ContinuousOn (fun p => flatMass (B p) (L p) q lambda) D := by
  have hcB : ContinuousOn (fun p => (B p)^(q/2)) D :=
    hB.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))
  have hcS : ContinuousOn (fun p => B p+L p) D :=
    fun p hp => hB.continuousAt.continuousWithinAt.add hL.continuousAt.continuousWithinAt
  have hcP := hcS.rpow_const (fun _ _ => Or.inr (show (0:ℝ)≤q/2 by linarith))
  exact (continuousOn_const.sub (hcB.div hcP (fun p hp => (rpow_pos_of_pos (hpos p hp) _).ne'))).const_mul _

/-- Graph node BNC09-04: the exact flat profile
is continuous on the punctured quadrant, including its axes. -/
theorem bnc0904_flatProfile_continuous {uEdge η : ℝ} (vertical : Bool) :
    ContinuousOn (flatProfile uEdge vertical) (bncPuncturedQuadrant uEdge η) := by
  cases vertical
  · apply bnc0904_flatMass_continuousOn (by fun_prop) (by fun_prop) (show (0:ℝ)<1 by norm_num)
    intro p hp
    have hg := bnc0904_punctured_gap hp
    linarith
  · apply bnc0904_flatMass_continuousOn (by fun_prop) (by fun_prop) (show (0:ℝ)<5 by norm_num)
    intro p hp
    have hg := bnc0904_punctured_gap hp
    linarith

/-- Graph node BNC09-04: a continuous punctured
profile pulls back continuously along every open characteristic segment. -/
theorem bnc0904_characteristicMap_continuous_field {uEdge η : ℝ} (vertical : Bool)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (bncPuncturedQuadrant uEdge η))
    (f : QuadrantFields uEdge η) (hval : ∀ p : bncPuncturedQuadrant uEdge η, f p=F p)
    (p : bncPuncturedQuadrant uEdge η) :
    ContinuousOn (fun t => f (characteristicMap uEdge η vertical p t))
      (Ioo 0 (characteristicLength uEdge vertical p)) := by
  have hc : Continuous (characteristicPoint uEdge vertical p) := by
    cases vertical
    · change Continuous (fun t : ℝ => (uEdge-t,p.val.2))
      fun_prop
    · change Continuous (fun t : ℝ => (p.val.1,uEdge+t))
      fun_prop
  have hm : MapsTo (characteristicPoint uEdge vertical p)
      (Ioo 0 (characteristicLength uEdge vertical p)) (bncPuncturedQuadrant uEdge η) :=
    fun t ht => bnc0904_characteristicPoint_punctured vertical p.property.1 ht
  apply (hF.comp hc.continuousOn hm).congr
  intro t ht
  exact (hval (characteristicMap uEdge η vertical p t)).trans
    (congrArg F (bnc0904_characteristicMap_coe vertical p ht))

/-- Graph node BNC09-04: each actual row is
pointwise bounded by its actual classical kernel mass times the input norm. -/
theorem bnc0904_geometricRow_mass_bound {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |geometricRow hη g vertical hq hlambda f p| ≤
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t)*‖f‖ := by
  have H := bnc0904_characteristicKernel_mass hη g vertical p hq hlambda
  have hL := bnc0904_characteristicLength_nonneg vertical p.property.1
  have hk := bnc0904_kernelFunctional_norm
    (volume.restrict (Ioc 0 (characteristicLength uEdge vertical p)))
    (characteristicKernel uEdge η r vertical p q lambda) H.1 H.2.1
  have hn : ‖geometricRowFunctional hη g vertical hq hlambda p‖ ≤
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t := by
    unfold geometricRowFunctional
    calc
      _ ≤ ‖kernelFunctional _ _ H.1 H.2.1‖*‖boundedPullback (characteristicMap uEdge η vertical p)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖kernelFunctional _ _ H.1 H.2.1‖*1 :=
        mul_le_mul_of_nonneg_left (bnc0904_boundedPullback_norm _) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [mul_one] using hk.trans_eq (intervalIntegral.integral_of_le hL).symm
  exact ((geometricRowFunctional hη g vertical hq hlambda p).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg f))

/-- Graph node BNC09-04: the actual vertical
loop row obeys the sharp flat mass profile with its rho^3 comparison factor. -/
theorem bnc0904_loopRow23_profile {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num) f p| ≤
      ((M/m)^3*flatProfile uEdge true p)*‖f‖ := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (uEdge-p.val.1)+(p.val.2-uEdge) := by linarith [bnc0904_punctured_gap p.property]
  have H := bnc0904_characteristicKernel_mass hη g true p (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  obtain ⟨hi,he⟩ := bnc0904_flatKernel_mass (lambda := 1) hx hy hp (show (0:ℝ)<5 by norm_num)
  have hL := bnc0904_characteristicLength_nonneg true p.property.1
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr H.1)
    (hi.const_mul ((M/m)^3)) (fun t ht => bnc0904_characteristicKernel23_flat g p ht)
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [characteristicLength,ite_true] at hmono
  rw [he] at hmono
  exact (bnc0904_geometricRow_mass_bound hη g true (show (0:ℝ)<5 by norm_num)
    (show (0:ℝ)≤1 by norm_num) f p).trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg f))

/-- Graph node BNC09-04: the actual horizontal
loop row obeys the sharp flat mass profile with its rho comparison factor. -/
theorem bnc0904_loopRow32_profile {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) f p| ≤
      ((M/m)*flatProfile uEdge false p)*‖f‖ := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (p.val.2-uEdge)+(uEdge-p.val.1) := by linarith [bnc0904_punctured_gap p.property]
  have H := bnc0904_characteristicKernel_mass hη g false p (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  obtain ⟨hi,he⟩ := bnc0904_flatKernel_mass (lambda := 5) hy hx hp (show (0:ℝ)<1 by norm_num)
  have hL := bnc0904_characteristicLength_nonneg false p.property.1
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr H.1)
    (hi.const_mul (M/m)) (fun t ht => bnc0904_characteristicKernel32_flat g p ht)
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [characteristicLength,Bool.false_eq_true,ite_false] at hmono
  rw [he] at hmono
  exact (bnc0904_geometricRow_mass_bound hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤5 by norm_num) f p).trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg f))

end CriticalCollapse.Bnc04d
