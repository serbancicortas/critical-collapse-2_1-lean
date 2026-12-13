module

public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.RrChainC.SupplierDomain
public import CriticalCollapse.Section3.RegionI

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 RrChainA

/-- Source-domain check for STRIP2-DT (STRIP2-CLOSE §3.1): the
background source curve is the zero-epsilon NCData curve, exactly. -/
theorem strip2Dt_backgroundCurve (c Λ u : ℝ) :
    vCurveEps c Λ 0 u =
      -((4 : ℝ)^zC c*|Λ|^(1/c^2)*|u|^(1+alphaC c/c^2)) := by
  simp only [vCurveEps,cEps,zEps,alphaEps,sub_zero,one_mul,zC,alphaC,Real.rpow_eq_pow]
  ring

/-- Source-domain check for STRIP2-DT (STRIP2-CLOSE §3.1 versus
P63-65-RERUNS P4(ii)): for every negative Lambda the epsilon endpoint
lies strictly below the background matching curve under the reviewed
coefficient cutoff. No special value of Lambda is used. -/
theorem strip2Dt_supplierCurveOrder_general {c Λ eps : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|))) :
    epsilonSeam c Λ eps < vCurveEps c Λ 0 (uEps eps) := by
  have hce := rrP_parameterShifts hc0 hc1 heps.le heps1
  have hce0 : cEps c eps ≠ 0 := by
    apply sq_pos_iff.mp
    linarith [hce.2.2.2.1]
  have hc : cEps c 0 ≠ 0 := by
    simp only [cEps,sub_zero,one_mul]
    apply sq_pos_iff.mp
    linarith only [hc0]
  have hcmp := rrP_endpointCurveComparison hΛ hc0 hc1 heps heps1 hecut
  have hp : 0 < curveCoeffEps c Λ 0*|uEps eps|^(c^2+2) :=
    mul_pos (rrP_curveCoefficient_pos hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg heps).ne) _)
  dsimp only [epsilonSeam]
  rw [rrP_curveFormula hce0,rrP_curveFormula hc]
  simp only [cEps,sub_zero,one_mul]
  dsimp only [cEps] at hcmp
  linarith only [hcmp,hp]

/-- Source-domain check for STRIP2-DT: every point strictly below
the actual background curve is outside the closure of Region II. This
also identifies the precise open interval missing from the supplier. -/
theorem strip2Dt_belowCurveOutsideClosure {c Λ uIn u v : ℝ}
    (hv : v < vCurveEps c Λ 0 u) : (u,v) ∉ closure (regionII c Λ uIn) := by
  have hc : Continuous (fun x : ℝ => vCurveEps c Λ 0 x) := by
    have hp : Continuous (fun x : ℝ => |x|^(c^2+2)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by positivity))
    by_cases hc0 : c = 0
    · subst c
      norm_num [vCurveEps,cEps,alphaEps,zEps]
      fun_prop
    · convert hp.const_mul (-curveCoeffEps c Λ 0) using 1
      funext x
      rw [rrP_curveFormula (by simpa only [cEps,sub_zero,one_mul] using hc0)]
      simp only [cEps,sub_zero,one_mul]
      ring
  have hclosed : IsClosed {p : ℝ × ℝ | vCurveEps c Λ 0 p.1 ≤ p.2} :=
    isClosed_le (hc.comp continuous_fst) continuous_snd
  have hsubset : regionII c Λ uIn ⊆ {p : ℝ × ℝ | vCurveEps c Λ 0 p.1 ≤ p.2} := by
    intro p hp
    change vCurveEps c Λ 0 p.1 ≤ p.2
    rw [strip2Dt_backgroundCurve]
    exact hp.2.2.1
  intro hp
  exact (not_lt_of_ge (closure_minimal hsubset hclosed hp)) hv

/-- Source-domain check for STRIP2-DT: for every negative Lambda,
the outgoing cone contains a nonempty interval outside even the closure
of its proposed Region II template supplier. All points in that interval
belong to Region I when the source cone is above the centre. -/
theorem strip2Dt_supplierMissingInterval {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
    (huIn : uIn ≤ uEps eps) (hcentre : uEps eps ≤ epsilonSeam c Λ eps) :
    (Ico (epsilonSeam c Λ eps) (vCurveEps c Λ 0 (uEps eps))).Nonempty ∧
    ∀ v ∈ Ico (epsilonSeam c Λ eps) (vCurveEps c Λ 0 (uEps eps)),
      (uEps eps,v) ∈ regionI c Λ uIn ∧
      (uEps eps,v) ∉ closure (regionII c Λ uIn) := by
  have horder := strip2Dt_supplierCurveOrder_general hΛ hc0 hc1 heps heps1 hecut
  refine ⟨⟨epsilonSeam c Λ eps,le_rfl,horder⟩,?_⟩
  intro v hv
  refine ⟨⟨huIn,uEps_neg heps,hcentre.trans hv.1,?_⟩,
    strip2Dt_belowCurveOutsideClosure hv.2⟩
  rw [← strip2Dt_backgroundCurve]
  exact hv.2.le

end CriticalCollapse.RrChainC
