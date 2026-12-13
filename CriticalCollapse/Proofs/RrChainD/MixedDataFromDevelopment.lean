module

public import CriticalCollapse.Proofs.RrChainD.MixedChartContinuation
public import CriticalCollapse.Proofs.NonColl.WholeConeDevelopment

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Geom LocRi191 Gcc258 Elem

/-- STRIP2-G/J source construction (GT-CONT §2.9, DM1–DM3).
The actual same-data backward development supplies the corner in the
mixed-data predicate. Its relative openness supplies the corner width,
and the vertex derivative on the whole cone follows by restriction. -/
theorem strip2GJ_mixedData_fromDevelopment {Λ uIn t X c : ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} (hu : uIn < t) (ht : t < 0) (hX : t < X)
    (hXL : ContDiffOn ℝ 3 XL (Icc t X))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X))
    (hRay : ∀ v ∈ Icc t X, GtCore148.edgeRay (Icc t X) XL v = 0)
    (hPos : ∀ v ∈ Ioc t X, 0 < (XL v).1)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine (phiCenterLog c) (fun p => Real.exp (mixedDatum t (phiCenterLog c) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).2.2))
    (hCentre : HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar) :
    ∃ η > 0, MixedData 3 Λ uIn t X η (phiCenterLog c) XL d.lapse d.radius d.scalar := by
  have hp : (t,t) ∈ d.domain := d.contains (Or.inr ⟨rfl,le_rfl,hX.le⟩)
  obtain ⟨O,hO,heq⟩ := d.relativeOpen
  have hpO : (t,t) ∈ O := (heq ▸ hp).1
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hO (t,t) hpO
  let η := min (δ/2) (min (t-uIn) (X-t))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hu) (sub_pos.mpr hX))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηu : uIn ≤ t-η := by
    have hh : η ≤ t-uIn := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηX : t+η ≤ X := by
    have hh : η ≤ X-t := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let Q := kM (t-η) t (t+η)
  have hSub : Q ⊆ d.domain := by
    intro p hq
    change t-η ≤ p.1 ∧ p.1 ≤ t ∧ p.1 ≤ p.2 ∧ p.2 ≤ t+η at hq
    rw [heq]
    refine ⟨hball ?_, hηu.trans hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hηX⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> apply lt_of_le_of_lt _ hηδ <;> apply abs_le.mpr <;>
      constructor <;> linarith only [hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,hη.le]
  have hUD : UniqueDiffOn ℝ Q :=
    gtContU_uniqueDiff_kM (sub_lt_self _ hη) (lt_add_of_pos_right _ hη)
  have hSol := Model2.isDoubleNullSolution_mono d.solution hSub hUD
  have hQcentre := NonColl.nonCollapsingData_centerRestrict d.solution hCentre hSub hUD
  have trace (v : ℝ) (hv : v ∈ Icc t X) :
      d.lapse (t,v) = Real.exp (XL v).2.1 ∧
        d.radius (t,v) = (XL v).1 ∧ d.scalar (t,v) = (XL v).2.2 := by
    have hm : (t,v) ∈ dataM uIn t X := Or.inr ⟨rfl,hv⟩
    have h := And.intro (d.data.1 hm) (And.intro (d.data.2.1 hm) (d.data.2.2 hm))
    simpa only [mixedDatum,ite_true] using h
  have hMaps : MapsTo (fun v : ℝ => (t,v)) (Icc t (t+η)) Q :=
    fun v hv => ⟨sub_le_self _ hη.le,le_rfl,hv.1,hv.2⟩
  have hT : t ∈ Icc t (t+η) := ⟨le_rfl,le_add_of_nonneg_right hη.le⟩
  have hQC := hQcentre.2 (t,t) (hMaps hT) rfl
  have hVtx := trace t ⟨le_rfl,hX.le⟩
  have hJ : Icc t (t+η) ⊆ Icc t X := Icc_subset_Icc le_rfl hηX
  have hTraceDiff :=
    GammaCe.trace_hasDerivWithinAt hMaps
      (hSol.2.2.2.1.differentiableOn (by norm_num) (t,t) (hMaps hT))
  have hDeriv :
      derivWithin (fun v => (XL v).1) (Icc t X) t = 1/2 := by
    rw [← derivWithin_subset hJ (uniqueDiffOn_Icc (lt_add_of_pos_right _ hη) t hT)
      (hrXL.differentiableOn (by norm_num) t ⟨le_rfl,hX.le⟩)]
    exact ((hTraceDiff.congr (fun v hv => (trace v (hJ hv)).2.1.symm) hVtx.2.1.symm).derivWithin
      (uniqueDiffOn_Icc (lt_add_of_pos_right _ hη) t hT)).trans hQC.1
  have hLog : (XL t).2.1 = 0 := by
    have hh := congrArg Real.log (hVtx.1.symm.trans hQC.2.2.2.2.1)
    simpa only [Real.log_exp,Real.log_one] using hh
  refine ⟨η,hη,by norm_num,hu,hη,hηu,hηX,?_,hXL,hrXL,hRay,
    ⟨hVtx.2.1.symm.trans ((hQcentre.1 _ (hMaps hT)).2.mpr rfl),hDeriv,hLog⟩,
    hPos,hSol,?_,?_,?_⟩
  · unfold phiCenterLog
    exact contDiffOn_const.mul (contDiffOn_id.neg.log fun x hx => neg_ne_zero.mpr (hx.2.trans_lt ht).ne)
  · intro p hq hpc
    exact d.positive p (hSub hq) hpc
  · intro s hs
    have hq : (s,s) ∈ Q := ⟨hs.1,hs.2,le_rfl,hs.2.trans hT.2⟩
    have hh := hQcentre.2 (s,s) hq rfl
    exact ⟨(hQcentre.1 _ hq).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  · intro v hv
    obtain ⟨ho,hr,hp⟩ := trace v (hJ hv)
    exact Prod.ext hr (Prod.ext (by rw [ho,Real.log_exp]) hp)

end CriticalCollapse.RrChainD
