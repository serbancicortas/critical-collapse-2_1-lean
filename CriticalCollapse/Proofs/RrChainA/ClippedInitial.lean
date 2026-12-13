module

public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Geom NCData

/-- R63B-3, RR-63B-STEPS L161–165: the complete initial centre and
outgoing cone form a compact backward-past set in the mixed chart.
This is the known set for the mixed continuation argument. -/
theorem r63b3_mixedData_compactPast {uIn seam top : ℝ}
    (hIn : uIn ≤ seam) (hEnd : seam ≤ top) :
    IsCompact (dataM uIn seam top) ∧ IsBPast (kM uIn seam top) (dataM uIn seam top) := by
  have hc : {q : ℝ × ℝ | q.1 = q.2 ∧ uIn ≤ q.1 ∧ q.1 ≤ seam} =
      (fun t : ℝ => (t,t)) '' Icc uIn seam := by
    ext p
    constructor
    · rintro ⟨he,hu,hs⟩
      exact ⟨p.1,⟨hu,hs⟩,Prod.ext rfl he⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨rfl,ht.1,ht.2⟩
  refine ⟨?_,?_,?_⟩
  · unfold dataM
    rw [hc]
    exact ((isCompact_Icc (a := uIn) (b := seam)).image (by fun_prop)).union
      (isCompact_singleton.prod isCompact_Icc)
  · intro p hp
    rcases hp with ⟨he,hu,hs⟩ | ⟨he,hv⟩
    · exact ⟨hu,hs,he.le,he.ge.trans (hs.trans hEnd)⟩
    · have he' : p.1 = seam := he
      exact ⟨hIn.trans he'.ge,he'.le,he'.trans_le hv.1,hv.2⟩
  · intro p hp q hq hqp
    rcases hp with ⟨he,_,_⟩ | ⟨he,_⟩
    · have heq : q.1 = q.2 := le_antisymm hq.2.2.1 (hqp.2.trans (he.ge.trans hqp.1))
      exact Or.inl ⟨heq,hq.1,hq.2.1⟩
    · have heq : q.1 = seam := le_antisymm hq.2.1 ((show p.1 = seam from he).ge.trans hqp.1)
      exact Or.inr ⟨heq,heq.ge.trans hq.2.2.1,hq.2.2.2⟩

/-- R63B-3, RR-63B-STEPS L129,L161–165: the known centre/cone data
are included in the actual Region I test set under its source curve
smallness. In particular the cone interval has positive length. -/
theorem r63b3_mixedData_le_regionIEps {uIn seam c Λ eps : ℝ}
    (hIn : uIn ≤ seam) (hseam : seam < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    (hP1 : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1) :
    let top := vCurveEps c Λ eps seam
    seam < top ∧ dataM uIn seam top ⊆ regionIEps uIn seam c Λ eps := by
  intro top
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := by
    unfold K curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hd : 0 ≤ d := sq_nonneg _
  have hcurve (u : ℝ) (hu : u ∈ Icc uIn seam) : u < vCurveEps c Λ eps u := by
    have hu0 := hu.2.trans_lt hseam
    have habs : |u| ≤ |uIn| := by
      rw [abs_of_neg hu0,abs_of_neg (hIn.trans_lt hseam)]
      exact neg_le_neg hu.1
    have hsmall : K*|u|^(d+1) < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) hK.le).trans_lt hP1
    rw [rrP_curveFormula hc]
    change u < -(K*|u|^(d+2))
    rw [show d+2 = (d+1)+1 by ring,Real.rpow_add (abs_pos.mpr hu0.ne),Real.rpow_one,← mul_assoc]
    have h := mul_lt_mul_of_pos_right hsmall (abs_pos.mpr hu0.ne)
    rw [abs_of_neg hu0] at h ⊢
    linarith only [h]
  refine ⟨hcurve seam ⟨hIn,le_rfl⟩,?_⟩
  intro p hp
  rcases hp with ⟨he,hu,hs⟩ | ⟨he,hv⟩
  · exact ⟨hu,hs,he.le,he.ge.trans (hcurve p.1 ⟨hu,hs⟩).le⟩
  · have he' : p.1 = seam := he
    refine ⟨hIn.trans he'.ge,he'.le,he'.trans_le hv.1,?_⟩
    simpa [he',top] using hv.2

end CriticalCollapse.RrChainA
