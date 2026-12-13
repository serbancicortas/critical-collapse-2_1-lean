module

public import CriticalCollapse.Proofs.Defs146.Axc2bContinuity
public import CriticalCollapse.Proofs.Defs146.Axc2bKernels
public import CriticalCollapse.Proofs.Bnc04d.Forcing

@[expose] public section

namespace CriticalCollapse.Defs146

open Set MeasureTheory Real Bnc04b Bnc04c Bnc04d AxcK3Verified

/-- GT-CENTRE-THEOREM L.760: the source change from (x,y) to (u,v). -/
def axc2bToNull (uEdge : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (uEdge-z.1,uEdge+z.2)

/-- GT-CENTRE-THEOREM L.760: x=uEdge-u, y=v-uEdge. -/
def axc2bFromNull (uEdge : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (uEdge-p.1,p.2-uEdge)

/-- Graph node GT-CT-AXC2b (L.760): the two source coordinate maps are inverse. -/
theorem gtCtAxc2b_coordinates_inverse (uEdge : ℝ) (p : ℝ × ℝ) :
    axc2bToNull uEdge (axc2bFromNull uEdge p)=p := by
  apply Prod.ext <;> dsimp [axc2bToNull,axc2bFromNull] <;> ring

/-- Graph node GT-CT-AXC2b (L.760): exact coordinate-domain correspondence. -/
theorem gtCtAxc2b_toNull_mem {uEdge η : ℝ} {z : ℝ × ℝ} :
    axc2bToNull uEdge z ∈ bncQuadrant uEdge η ↔ z ∈ quadrant η := by
  constructor
  · intro h
    change (uEdge-z.1 ∈ Icc (uEdge-η) uEdge) ∧ (uEdge+z.2 ∈ Icc uEdge (uEdge+η)) at h
    exact ⟨⟨by linarith [h.1.2],by linarith [h.1.1]⟩,
      ⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩
  · intro h
    exact ⟨⟨by dsimp [axc2bToNull]; linarith [h.1.2],by dsimp [axc2bToNull]; linarith [h.1.1]⟩,
      ⟨by dsimp [axc2bToNull]; linarith [h.2.1],by dsimp [axc2bToNull]; linarith [h.2.2]⟩⟩

/-- Graph node GT-CT-AXC2b (L.760–781): exact punctured-domain correspondence. -/
theorem gtCtAxc2b_toNull_punctured {uEdge η : ℝ} {z : ℝ × ℝ} :
    axc2bToNull uEdge z ∈ bncPuncturedQuadrant uEdge η ↔ z ∈ quadrant η \ {(0,0)} := by
  constructor
  · intro hz
    refine ⟨gtCtAxc2b_toNull_mem.mp hz.1,?_⟩
    intro h
    apply hz.2
    simp only [mem_singleton_iff] at h ⊢
    simp [h,axc2bToNull]
  · intro hz
    refine ⟨gtCtAxc2b_toNull_mem.mpr hz.1,?_⟩
    intro h
    apply hz.2
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change uEdge-z.1=uEdge at h₁
    change uEdge+z.2=uEdge at h₂
    exact Prod.ext (by linarith) (by linarith)

/-- The zero representative of a bounded field on the deleted-corner domain,
used only for the characteristic integrals of GT-CENTRE-THEOREM L.795–796. -/
noncomputable def axc2bRepresentative {uEdge η : ℝ} (f : QuadrantFields uEdge η)
    (p : ℝ × ℝ) : ℝ := by
  classical
  exact if h : p ∈ bncPuncturedQuadrant uEdge η then f ⟨p,h⟩ else 0

/-- Graph node GT-CT-AXC2b (L.795–806): the representative agrees on
its source domain and is bounded by the actual supremum norm everywhere. -/
theorem gtCtAxc2b_representative {uEdge η : ℝ} (f : QuadrantFields uEdge η) :
    (∀ p : bncPuncturedQuadrant uEdge η, axc2bRepresentative f p=f p) ∧
    (∀ p : ℝ × ℝ, |axc2bRepresentative f p| ≤ ‖f‖) := by
  classical
  constructor
  · intro p
    simp [axc2bRepresentative,p.property]
  · intro p
    by_cases hp : p ∈ bncPuncturedQuadrant uEdge η
    · simpa only [axc2bRepresentative,dite_eq_left hp,Real.norm_eq_abs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero f ⟨p,hp⟩
    · simp [axc2bRepresentative,hp]

/-- Graph node GT-CT-AXC2b (L.795–806): continuity on the actual
punctured subtype is precisely continuity of its representative there. -/
theorem gtCtAxc2b_representative_continuous {uEdge η : ℝ} {f : QuadrantFields uEdge η}
    (hf : Continuous (fun p => f p)) :
    ContinuousOn (axc2bRepresentative f) (bncPuncturedQuadrant uEdge η) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hf using 1
  funext p
  exact (gtCtAxc2b_representative f).1 p

/-- The source normalized half-power characteristic row, L.796 and (E-e).
The Boolean selects the vertical or horizontal source characteristic. -/
noncomputable def axc2bHalfRow (uEdge η : ℝ) (r F : ℝ × ℝ → ℝ)
    (vertical : Bool) (lambda : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
    lambda*characteristicCoefficient uEdge η vertical r p t *
      F (characteristicPoint uEdge vertical p t) /
        (2*sqrt (r (characteristicPoint uEdge vertical p t)))) / sqrt (r p)

/-- Graph node GT-CT-AXC2b (L.795–806): the actual half-power row
agrees with its classical integral on every continuous bounded input. -/
theorem gtCtAxc2b_halfRow_integral {uEdge η m M lambda : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hlambda : 0 ≤ lambda) {f : QuadrantFields uEdge η}
    (hf : Continuous (fun p => f p)) (p : bncPuncturedQuadrant uEdge η) :
    geometricRow hη g vertical (show (0:ℝ)<1 by norm_num) hlambda f p =
      axc2bHalfRow uEdge η r (axc2bRepresentative f) vertical lambda p := by
  have hc := bnc0904_characteristicMap_continuous_field vertical
    (gtCtAxc2b_representative_continuous hf) f
    (fun q => ((gtCtAxc2b_representative f).1 q).symm) p
  rw [bnc0904_geometricRow_integral hη g vertical (show (0:ℝ)<1 by norm_num) hlambda f p
    (bnc0904_geometricRow_integrable hη g vertical (show (0:ℝ)<1 by norm_num) hlambda f p hc)]
  unfold axc2bHalfRow
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  have hz := bnc0904_characteristicPoint_punctured vertical p.property.1 ht
  have hrz := bnc0904_radius_positive g hz
  have hv : f (characteristicMap uEdge η vertical p t) =
      axc2bRepresentative f (characteristicPoint uEdge vertical p t) := by
    rw [← bnc0904_characteristicMap_coe vertical p ht]
    exact ((gtCtAxc2b_representative f).1 _).symm
  change characteristicKernel uEdge η r vertical p 1 lambda t *
    f (characteristicMap uEdge η vertical p t) =
      (lambda*characteristicCoefficient uEdge η vertical r p t *
        axc2bRepresentative f (characteristicPoint uEdge vertical p t) /
        (2*sqrt (r (characteristicPoint uEdge vertical p t)))) / sqrt (r p)
  rw [hv]
  dsimp only [characteristicKernel]
  rw [show (1/2:ℝ)-1= -(1/2) by norm_num,(bnc0904_half_powers hrz.le).2.2,← sqrt_eq_rpow]
  ring

/-- Graph node GT-CT-AXC2b (L.795–806): normalized half-power
transport rows preserve continuity on the whole punctured quadrant. -/
theorem gtCtAxc2b_halfRow_continuous {uEdge η m M lambda : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hlambda : 0 ≤ lambda) {f : QuadrantFields uEdge η}
    (hf : Continuous (fun p => f p)) :
    Continuous (fun p => geometricRow hη g vertical (show (0:ℝ)<1 by norm_num) hlambda f p) := by
  let R := fun z => r (axc2bToNull uEdge z)
  let C := fun z => lambda*crossSlope uEdge η r vertical (axc2bToNull uEdge z)
  let F := fun z => axc2bRepresentative f (axc2bToNull uEdge z)
  have hmap : MapsTo (axc2bToNull uEdge) (quadrant η) (bncQuadrant uEdge η) :=
    fun z hz => gtCtAxc2b_toNull_mem.mpr hz
  have hpun : MapsTo (axc2bToNull uEdge) (quadrant η \ {(0,0)}) (bncPuncturedQuadrant uEdge η) :=
    fun z hz => gtCtAxc2b_toNull_punctured.mpr hz
  have hto : Continuous (axc2bToNull uEdge) := by unfold axc2bToNull; fun_prop
  have hR : ContinuousOn R (quadrant η) := g.regular.continuousOn.comp hto.continuousOn hmap
  have hR0 : R (0,0)=0 := by simpa [R,axc2bToNull] using g.corner
  have hlow : ∀ z ∈ quadrant η, m*(z.1+z.2) ≤ R z := by
    intro z hz
    have h := (bnc0904_radius_comparison g (hmap hz)).1
    dsimp [R,axc2bToNull] at h ⊢
    nlinarith only [h]
  have hCc : ContinuousOn (crossSlope uEdge η r vertical) (bncQuadrant uEdge η) := by
    cases vertical
    · exact (Calc.contDiffOn_partialV (bnc0904_closed_calculus uEdge hη).1 g.regular).continuousOn
    · exact (Calc.contDiffOn_partialU (bnc0904_closed_calculus uEdge hη).1 g.regular).continuousOn.neg
  have hC : ContinuousOn C (quadrant η) := (hCc.comp hto.continuousOn hmap).const_mul lambda
  have hF : ContinuousOn F (quadrant η \ {(0,0)}) :=
    (gtCtAxc2b_representative_continuous hf).comp hto.continuousOn hpun
  have hMM : m ≤ M := by
    have hh := g.slopes (uEdge,uEdge) (show (uEdge,uEdge) ∈ bncQuadrant uEdge η from
      ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩)
    exact hh.1.trans hh.2.1
  have hM : 0 ≤ M := g.lower_pos.le.trans hMM
  have hCb : ∀ z ∈ quadrant η, |C z| ≤ lambda*M := by
    intro z hz
    have hs : m ≤ crossSlope uEdge η r vertical (axc2bToNull uEdge z) ∧
        crossSlope uEdge η r vertical (axc2bToNull uEdge z) ≤ M := by
      cases vertical
      · exact ⟨(g.slopes _ (hmap hz)).2.2.1,(g.slopes _ (hmap hz)).2.2.2⟩
      · exact ⟨(g.slopes _ (hmap hz)).1,(g.slopes _ (hmap hz)).2.1⟩
    dsimp [C]
    rw [abs_mul,abs_of_nonneg hlambda,abs_of_pos (g.lower_pos.trans_le hs.1)]
    exact mul_le_mul_of_nonneg_left hs.2 hlambda
  have hFb : ∀ z ∈ quadrant η, |F z| ≤ ‖f‖ := fun z _ => (gtCtAxc2b_representative f).2 _
  have hraw : ContinuousOn (fun z => axc2bHalfRow uEdge η r (axc2bRepresentative f)
      vertical lambda (axc2bToNull uEdge z)) (quadrant η \ {(0,0)}) := by
    cases vertical
    · have hh := gtCtAxc2b_half_transportX_continuous hη g.lower_pos
        (mul_nonneg hlambda hM) (norm_nonneg f) hR hR0 hlow hC hF hCb hFb
      simpa only [axc2bHalfRow,characteristicLength,characteristicPoint,
        characteristicCoefficient,crossSlope,axc2bToNull,R,C,F,Bool.false_eq_true,ite_false,
        sub_sub_cancel,add_sub_cancel_left] using hh
    · have hh := gtCtAxc2b_half_transportY_continuous hη g.lower_pos
        (mul_nonneg hlambda hM) (norm_nonneg f) hR hR0 hlow hC hF hCb hFb
      simpa only [axc2bHalfRow,characteristicLength,characteristicPoint,
        characteristicCoefficient,crossSlope,axc2bToNull,R,C,F,ite_true,
        sub_sub_cancel,add_sub_cancel_left] using hh
  have hfrom : Continuous (axc2bFromNull uEdge) := by unfold axc2bFromNull; fun_prop
  have hfrommap : MapsTo (axc2bFromNull uEdge) (bncPuncturedQuadrant uEdge η)
      (quadrant η \ {(0,0)}) := by
    intro p hp
    apply (gtCtAxc2b_toNull_punctured (uEdge := uEdge) (η := η)).mp
    rw [gtCtAxc2b_coordinates_inverse]
    exact hp
  have hphysical := hraw.comp hfrom.continuousOn hfrommap
  have hpcont : ContinuousOn (fun p => axc2bHalfRow uEdge η r (axc2bRepresentative f) vertical lambda p)
      (bncPuncturedQuadrant uEdge η) := by
    simpa only [Function.comp_def,gtCtAxc2b_coordinates_inverse] using hphysical
  have hh := hpcont.comp_continuous continuous_subtype_val (fun p => p.property)
  exact hh.congr (fun p => (gtCtAxc2b_halfRow_integral hη g vertical hlambda hf p).symm)

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.795–806): the actual
M row preserves continuity. Its three-halves weight is the half-power row
applied to r*f, divided by r; the uniform row bound already proves boundedness. -/
theorem gtCtAxc2b_MRow_continuous {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    {f : QuadrantFields uEdge η} (hf : Continuous (fun p => f p)) :
    Continuous (fun p => geometricRow hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) f p) := by
  have hMM : m ≤ M := by
    have hh := g.slopes (uEdge,uEdge) (show (uEdge,uEdge) ∈ bncQuadrant uEdge η from
      ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩)
    exact hh.1.trans hh.2.1
  have hM : 0 ≤ M := g.lower_pos.le.trans hMM
  have hbR : ∀ p : bncPuncturedQuadrant uEdge η, |r p| ≤ 2*M*η := by
    intro p
    rw [abs_of_pos (bnc0904_radius_positive g p.property)]
    have hh := (bnc0904_radius_comparison g p.property.1).2
    have hg : p.val.2-p.val.1 ≤ 2*η := by linarith [p.property.1.1.1,p.property.1.2.2]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hg hM]
  let RF := boundedMultiplier (fun p : bncPuncturedQuadrant uEdge η => r p)
    (2*M*η) (by positivity) hbR f
  have hrcont : Continuous (fun p : bncPuncturedQuadrant uEdge η => r p) :=
    (g.regular.continuousOn.mono sdiff_subset).comp_continuous continuous_subtype_val
      (fun p => p.property)
  have hRF : Continuous (fun p => RF p) := by
    change Continuous (fun p : bncPuncturedQuadrant uEdge η => r p*f p)
    exact hrcont.mul hf
  have hc := (gtCtAxc2b_halfRow_continuous hη g true (show (0:ℝ)≤1 by norm_num) hRF).div
    hrcont (fun p => (bnc0904_radius_positive g p.property).ne')
  apply hc.congr
  intro p
  have hcf := bnc0904_characteristicMap_continuous_field true
    (gtCtAxc2b_representative_continuous hf) f
    (fun q => ((gtCtAxc2b_representative f).1 q).symm) p
  change geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤1 by norm_num) RF p / r p =
    geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) f p
  symm
  rw [gtCtAxc2b_halfRow_integral hη g true (show (0:ℝ)≤1 by norm_num) hRF p,
    bnc0904_geometricRow_integral hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) f p
      (bnc0904_geometricRow_integrable hη g true (show (0:ℝ)<3 by norm_num)
        (show (0:ℝ)≤1 by norm_num) f p hcf)]
  unfold axc2bHalfRow
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le (bnc0904_characteristicLength_nonneg true p.property.1)
  intro t ht
  let z := characteristicPoint uEdge true p t
  have hz : z ∈ bncPuncturedQuadrant uEdge η := bnc0904_characteristicPoint_punctured true p.property.1 ht
  have hrep : axc2bRepresentative RF z = r z*axc2bRepresentative f z := by
    rw [(gtCtAxc2b_representative RF).1 ⟨z,hz⟩,(gtCtAxc2b_representative f).1 ⟨z,hz⟩]
    rfl
  have hv : f (characteristicMap uEdge η true p t) = axc2bRepresentative f z := by
    change f (characteristicMap uEdge η true p t) =
      axc2bRepresentative f (characteristicPoint uEdge true p t)
    rw [← bnc0904_characteristicMap_coe true p ht]
    exact ((gtCtAxc2b_representative f).1 _).symm
  change characteristicKernel uEdge η r true p 3 1 t*f (characteristicMap uEdge η true p t) = _
  rw [hv]
  change _ = ((1*characteristicCoefficient uEdge η true r p t*axc2bRepresentative RF z /
    (2*sqrt (r z)))/sqrt (r p))/r p
  rw [hrep]
  dsimp only [characteristicKernel]
  rw [show (3/2:ℝ)-1=1/2 by norm_num,← sqrt_eq_rpow,
    (bnc0904_half_powers (bnc0904_radius_positive g p.property).le).2.1]
  have hrz := Real.sq_sqrt (bnc0904_radius_positive g hz).le
  have hsn := (sqrt_pos.mpr (bnc0904_radius_positive g hz)).ne'
  have hsnP := (sqrt_pos.mpr (bnc0904_radius_positive g p.property)).ne'
  have hneP := (bnc0904_radius_positive g p.property).ne'
  dsimp only [z] at hrz hsn ⊢
  field_simp [hsn,hsnP,hneP]
  rw [hrz]
  ring

end CriticalCollapse.Defs146
